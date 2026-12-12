import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Data.Json
import Lean.Replay

open Lean Elab Command

-- The kernel-trust probe that `.github/autoform_audit.py` writes. Its source is
-- autoform-bot's autoform_cli/probes/audit_probe.lean: the helper carries a
-- verbatim copy and appends one `run_cmd` line, which passes the build's modules,
-- the contract's table and the replay input to `autoformAuditStrict` or
-- `autoformAuditOpen`.
--
-- The header is the toolchain's Lean alone. The build is imported at run time,
-- into an environment of its own, so none of its declarations, instances,
-- macros, elaborators or initializers apply to this file.

/-- A name spelled as its components: strings, and numbers for numeric ones. -/
def autoformAuditNameOf (json : Json) : Except String Name := do
  let mut name := Name.anonymous
  for part in (← json.getArr?) do
    match part with
    | .str text => name := Name.str name text
    | _ => name := Name.num name (← part.getNat?)
  return name

/-- The root package's modules, each spelled as its components. -/
def autoformAuditReadModules (text : String) : Except String (List Name) := do
  (← (← _root_.Lean.Json.parse text).getArr?).toList.mapM autoformAuditNameOf

/-- Per `lean:` target: its name, its article, the article's state, and whether
a wanted placeholder may back that state. -/
def autoformAuditReadTargets (text : String) : Except String (Array (Name × String × String × Bool)) := do
  (← (← _root_.Lean.Json.parse text).getArr?).mapM fun entry => do
    let declName ← autoformAuditNameOf (← entry.getArrVal? 0)
    let article ← (← entry.getArrVal? 1).getStr?
    let state ← (← entry.getArrVal? 2).getStr?
    let mayBeWanted ← (← entry.getArrVal? 3).getBool?
    return (declName, article, state, mayBeWanted)

/-- Per article declaration: its name, its article, whether the article is an
open statement, the open statements the declaration may rest on, the article's
state, and whether a wanted placeholder may back that state. -/
def autoformOpenAuditReadArticles (text : String) :
    Except String (Array (Name × String × Bool × Array Name × String × Bool)) := do
  (← (← _root_.Lean.Json.parse text).getArr?).mapM fun entry => do
    let declName ← autoformAuditNameOf (← entry.getArrVal? 0)
    let article ← (← entry.getArrVal? 1).getStr?
    let isOpen ← (← entry.getArrVal? 2).getBool?
    let allowedOpen ← (← (← entry.getArrVal? 3).getArr?).mapM autoformAuditNameOf
    let state ← (← entry.getArrVal? 4).getStr?
    let mayBeWanted ← (← entry.getArrVal? 5).getBool?
    return (declName, article, isOpen, allowedOpen, state, mayBeWanted)

/-- The wrapper at the end of a Batteries wanted placeholder's type. Batteries
elaborates `theorem_wanted` and `proof_wanted` to a private `def` of type
`ProofWanted T`, `def_wanted` and `instance_wanted` to one of type `DefWanted T`,
and a `def_wanted` with a body to one of type `DerivedWanted T`. -/
partial def autoformAuditWantedHead : Expr → Option Name
  | .forallE _ _ body _ => autoformAuditWantedHead body
  | .mdata _ e => autoformAuditWantedHead e
  | e => match e.getAppFn.constName? with
    | some head => if head == `ProofWanted || head == `DefWanted || head == `DerivedWanted then some head else none
    | none => none

/-- The root package's wanted placeholders by the name an article writes, which
`env.find?` misses because Batteries declares each one `private`. -/
def autoformAuditWantedIndex (env : Environment) (isRoot : Name → Bool) : Std.HashMap Name (Array Name) := Id.run do
  let mut index : Std.HashMap Name (Array Name) := {}
  for (declName, info) in env.constants do
    if isRoot declName && isPrivateName declName && (autoformAuditWantedHead info.type).isSome then
      let user := privateToUserName declName
      index := index.insert user ((index.getD user #[]).push declName)
  return index

/-- What a target names: the declaration of that name, else the one root-package
wanted placeholder of that name. The error is how many placeholders share the
name: none, or several, which select none, as the lexical index does. -/
def autoformAuditResolve (env : Environment) (wanted : Std.HashMap Name (Array Name)) (declName : Name) :
    Except Nat (Name × ConstantInfo) :=
  match env.find? declName with
  | some info => .ok (declName, info)
  | none => match (wanted.getD declName #[]).toList with
    | [placeholder] => match env.find? placeholder with
      | some info => .ok (placeholder, info)
      | none => .error 0
    | found => .error found.length

/-- The types and constructors of one mutual inductive block refer to each
other. Nothing else in one module's view of a safe environment does, so the walk
treats a block as one node. Copies Lean merged can still close a cycle, which
`autoformAuditCycleMark` fails closed on. -/
def autoformAuditBlockOf (env : Environment) (declName : Name) : Name :=
  let induct := match env.find? declName with
    | some (.ctorInfo info) => info.induct
    | _ => declName
  match env.find? induct with
  | some (.inductInfo info) => info.all.head?.getD induct
  | _ => declName

/-- Every copy of each name that more than one imported module declares. Lean
keeps one, a theorem over an axiom and the later of two theorems, but a module
that imports only another copy rests on that one, so the walk reads them all. -/
def autoformAuditSharedCopies (env : Environment) : Std.HashMap Name (Array ConstantInfo) := Id.run do
  let data := env.header.moduleData
  -- Lean adds each name to the imported constants once, so the counts agree unless one repeats.
  if data.foldl (fun total module => total + module.constNames.size) 0 == env.constants.map₁.size then
    return {}
  let mut copies : Std.HashMap Name (Array ConstantInfo) := {}
  let mut moduleIdx := 0
  for module in data do
    for declName in module.constNames, info in module.constants do
      if let some first := env.getModuleIdxFor? declName then
        if first.toNat != moduleIdx then
          let earlier := copies.getD declName <| Option.toArray <| do
            let held ← data[first.toNat]?
            held.constants[(← held.constNames.idxOf? declName)]?
          copies := copies.insert declName (earlier.push info)
    moduleIdx := moduleIdx + 1
  return copies

/-- The root of the marks `autoformAuditCycleMark` makes. -/
def autoformAuditCycleRoot : Name := .mkSimple "autoform audit cycle"

/-- The walk's entry for `node` while it is in progress. Within one module's view
the walk meets no unfinished node but the one it is at, since a block is one node.
Every copy is read at once, though, so copies from different modules can close a
cycle no module has, and a node finished against an unfinished one could miss
axioms. A node that reads the mark keeps it, so it fails the audit, and the
cache lists the cycle's nodes under the mark for the error. -/
def autoformAuditCycleMark (node : Name) : Name := autoformAuditCycleRoot ++ node

/-- The modules that declare `declName`, in the order they load. -/
def autoformAuditDeclaringModules (env : Environment) (declName : Name) : Array Name := Id.run do
  let mut found : Array Name := #[]
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if data.constNames.contains declName then
      found := found.push moduleName
  return found

/-- The error for a declaration whose axioms hold the cycle mark `mark`: each
name of the cycle that several modules declare, with those modules. -/
def autoformAuditCycleError (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (cache : Std.HashMap Name (Array Name)) (subject : MessageData) (mark : Name) : MessageData :=
  let cycle := cache.getD mark #[]
  let shared := cycle.filter copies.contains
  let named := (if shared.isEmpty then cycle else shared).toList.map fun member =>
    m!"{member} in {MessageData.joinSep ((autoformAuditDeclaringModules env member).toList.map MessageData.ofName) " and "}"
  m!"{subject} rests on a cycle that only merged copies form, which no module has: {MessageData.joinSep named ", "}; rename one of those copies so the audit can run"

/-- The copies of `declName` the walk reads: those `autoformAuditSharedCopies`
lists, or the one Lean keeps. -/
def autoformAuditCopiesOf (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) (declName : Name) :
    Array ConstantInfo :=
  match copies.get? declName with
  | some found => found
  | none => (env.find? declName).toArray

/-- The constants a node refers to in every copy of its name, as `collectAxioms`
follows them, except that an open statement's proof is not entered: a dependent
rests on the statement, whatever its proof uses. -/
def autoformAuditEdges (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (openSet : Std.HashSet Name) (node : Name) : Array Name :=
  (autoformAuditCopiesOf env copies node).foldl (init := (#[] : Array Name)) fun used info => used ++ match info with
    | .inductInfo info =>
      info.all.foldl (init := (#[] : Array Name)) fun used induct =>
        match env.find? induct with
        | some (.inductInfo block) =>
          block.ctors.foldl (init := used ++ block.type.getUsedConstants) fun used ctor =>
            used ++ ((env.find? ctor).map (·.type.getUsedConstants)).getD #[]
        | _ => used
    | .thmInfo info =>
      if openSet.contains node then info.type.getUsedConstants
      else info.type.getUsedConstants ++ info.value.getUsedConstants
    | .defnInfo info => info.type.getUsedConstants ++ info.value.getUsedConstants
    | .opaqueInfo info => info.type.getUsedConstants ++ info.value.getUsedConstants
    | info => info.type.getUsedConstants

/-- The axioms a node depends on, sorted as `collectAxioms` sorts them. The
walk reads types and values itself instead of the axiom tables the oleans
store, keeps an explicit stack because dependency chains are deep and this
runs in the interpreter, and shares its cache across calls. A name with an
axiom among its copies counts as an axiom, and so does a name that no module
declares, so every check fails closed on it, as on a cycle mark. -/
def autoformAuditAxioms (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) (declName : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  let start := autoformAuditBlockOf env declName
  if let some known := (← get).get? start then
    return known
  modify (·.insert start #[autoformAuditCycleMark start])
  let mut stack : Array (Name × Array Name × Nat) := #[(start, autoformAuditEdges env copies {} start, 0)]
  let mut unfinished : Std.HashSet Name := ({} : Std.HashSet Name).insert start
  while !stack.isEmpty do
    let (node, edges, next) := stack.back!
    if h : next < edges.size then
      stack := stack.set! (stack.size - 1) (node, edges, next + 1)
      let target := autoformAuditBlockOf env edges[next]
      unless (← get).contains target do
        modify (·.insert target #[autoformAuditCycleMark target])
        unfinished := unfinished.insert target
        stack := stack.push (target, autoformAuditEdges env copies {} target, 0)
    else
      let infos := autoformAuditCopiesOf env copies node
      let mut axioms : Array Name :=
        if infos.isEmpty || infos.any (· matches .axiomInfo _) then #[node] else #[]
      for used in edges do
        let target := autoformAuditBlockOf env used
        if target == node then
          continue
        if unfinished.contains target then
          -- The nodes from `target` up to this one close the cycle.
          let cycle := (stack.toList.map (·.1)).dropWhile (· != target)
          modify fun cache => cache.insert (autoformAuditCycleMark target)
            (cycle.foldl (fun known member => if known.contains member then known else known.push member)
              (cache.getD (autoformAuditCycleMark target) #[]))
        for found in ((← get).get? target).getD #[] do
          unless axioms.contains found do
            axioms := axioms.push found
      modify (·.insert node (axioms.qsort Name.lt))
      unfinished := unfinished.erase node
      stack := stack.pop
  return ((← get).get? start).getD #[]

/-- For every computable recursive definition, `partial def` included, Lean adds
a partial copy `X._unsafe_rec` for the compiler to run. No safe declaration can
refer to one, and the kernel replay skips them, so the root scan skips them too.
A `lean:` target that names one is still refused. -/
def autoformAuditCompiledCopy (declName : Name) (info : ConstantInfo) : Bool :=
  info.isPartial && (Compiler.isUnsafeRecName? declName).isSome

/-- From Lean v4.36, every inductive type `T` that eliminates into `Type` gets an
unsafe `T.ctorIdx._impl`, which a safe `T.ctorIdx` names as its
`implemented_by`. Like `_unsafe_rec`, it exists for the compiler, and no safe
declaration can refer to one, so the root scan skips it. Only that pairing
counts: a constant with the name alone is refused as unsafe, and a `lean:`
target that names a real one is refused as well. -/
def autoformAuditCtorIdxImpl (env : Environment) (declName : Name) (info : ConstantInfo) : Bool :=
  match declName with
  | .str (.str typeName "ctorIdx") "_impl" =>
    let ctorIdx := Name.str typeName "ctorIdx"
    info.isUnsafe && Compiler.getImplementedBy? env ctorIdx == some declName &&
      (env.find? typeName).any (· matches .inductInfo _) &&
      (env.find? ctorIdx).any fun ctorIdxInfo => !ctorIdxInfo.isUnsafe && !ctorIdxInfo.isPartial
  | _ => false

/-- Whether a declaration is unsafe or partial, as the skeleton probe reads
safety: a `partial def` is a safe `opaque` whose compiled copy is partial, so
the audit refuses it under its own name. -/
def autoformAuditUnsafeOrPartial (env : Environment) (declName : Name) (info : ConstantInfo) : Bool :=
  info.isUnsafe || info.isPartial ||
    ((info matches .opaqueInfo _) && (env.find? (Compiler.mkUnsafeRecName declName)).any (·.isPartial))

/-- The open statements a node rests on. A constant outside the root package
contributes none: the audit requires those to be free of `sorry`. -/
partial def autoformOpenAuditOpenHits (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (isRoot : Name → Bool) (openSet : Std.HashSet Name) (node : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some known := (← get).get? node then
    return known
  -- In progress. Only recursion through unsafe or partial constants comes back here, and every root that
  -- reaches it fails the safety check or the kernel replay.
  modify (·.insert node #[])
  let mut hits : Array Name := if openSet.contains node then #[node] else #[]
  for used in autoformAuditEdges env copies openSet node do
    if used == ``sorryAx || !isRoot used then
      continue
    let target := autoformAuditBlockOf env used
    if target == node then
      continue
    for hit in (← autoformOpenAuditOpenHits env copies isRoot openSet target) do
      unless hits.contains hit do
        hits := hits.push hit
  hits := hits.qsort Name.lt
  modify (·.insert node hits)
  return hits

/-- Whether a node rests on a root declaration that failed the audit, through the
same edges as `autoformOpenAuditOpenHits`: a declaration whose `where` clause or
other auxiliary failed gets no status line. -/
partial def autoformOpenAuditReachesFailed (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (isRoot : Name → Bool) (openSet : Std.HashSet Name) (failed : Std.HashSet Name) (node : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some known := (← get).get? node then
    return known
  modify (·.insert node false)
  let mut broken := failed.contains node
  for used in autoformAuditEdges env copies openSet node do
    if broken then
      break
    if used == ``sorryAx || !isRoot used then
      continue
    let target := autoformAuditBlockOf env used
    if target == node then
      continue
    broken := failed.contains used || (← autoformOpenAuditReachesFailed env copies isRoot openSet failed target)
  modify (·.insert node broken)
  return broken

def autoformOpenAuditNameList (names : Array Name) : MessageData :=
  MessageData.joinSep (names.toList.map MessageData.ofName) ", "

/-- The declarations of the build that belong to the root package: those whose
first declaring module, in import order, is one of its modules, read from each
module's own list of the constants it declares. -/
def autoformAuditRootNames (env : Environment) (targetModules : List Name) : Std.HashSet Name := Id.run do
  let moduleNames := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut roots : Std.HashSet Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let isTarget := targetModules.contains moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    for declName in data.constNames do
      unless seen.contains declName do
        seen := seen.insert declName
        if isTarget then
          roots := roots.insert declName
  return roots

/-- Whether `moduleName` names one file below a search-path entry: it has a
component, and each is a non-empty string that is neither `.` nor `..` and
holds no path separator, no colon and no ASCII control character. -/
def autoformAuditPlainModuleName (moduleName : Name) : Bool :=
  !moduleName.isAnonymous && moduleName.components.all fun part =>
    match part with
    | .str .anonymous text =>
      !text.isEmpty && text != "." && text != ".." &&
        !text.any fun c => c.val < 0x20 || c.val == 0x7f || c == ':' || System.FilePath.pathSeparators.contains c
    | _ => false

/-- Whether Lean loads the modules whose first component is `root` from one of
`rootBuilds`: it looks them up in the first entry of `searchPath` that holds
that component. -/
def autoformAuditLoadsFromRootBuild (searchPath : List System.FilePath)
    (rootBuilds : Array System.FilePath) (root : String) : IO Bool := do
  for entry in searchPath do
    if (← (entry / root).isDir) || (← (entry / (root ++ ".olean")).pathExists) then
      return rootBuilds.contains (← IO.FS.realPath entry)
  return false

/-- The build: the root package's modules and what they import, loaded from the
search path in `AUTOFORM_AUDIT_LEAN_PATH` once nothing on it can stand in for the
toolchain's library or for a root module, once every module loaded from the root
package's build is a root module whose constant names match its constants, and
once no theorem of the build stands in for an axiom. -/
def autoformAuditImportBuild (targetModules : List Name) : CommandElabM Environment := do
  -- `lake env` puts the project's libraries ahead of the toolchain's, so a
  -- root module under `Lean` or `Init` could have replaced this header.
  if (← IO.getEnv "LEAN_PATH").isSome then
    throwError "LEAN_PATH is set, so this probe's imports may come from the project; run it with plain lean, not lake env: AUTOFORM_AUDIT_LEAN_PATH=\"$(lake env printenv LEAN_PATH)\" LEAN_ABORT_ON_PANIC=1 lean PROBE"
  let some projectPath ← IO.getEnv "AUTOFORM_AUDIT_LEAN_PATH"
    | throwError "AUTOFORM_AUDIT_LEAN_PATH is not set; run the probe as AUTOFORM_AUDIT_LEAN_PATH=\"$(lake env printenv LEAN_PATH)\" LEAN_ABORT_ON_PANIC=1 lean PROBE"
  -- The toolchain's library comes first, so `propext` and every other core
  -- name mean the toolchain's constants. A root module under one of its
  -- entries would be looked up there instead: it would fail to load, or the
  -- toolchain's module of the same name would load and go unaudited.
  let libDir ← getLibDir (← getBuildDir)
  let projectEntries := System.SearchPath.parse projectPath
  let mut seenRoots : Array String := #[]
  let mut rootBuilds : Array System.FilePath := #[]
  for moduleName in targetModules do
    let root := moduleName.getRoot.toString (escape := false)
    if (← (libDir / root).isDir) || (← (libDir / (root ++ ".olean")).pathExists) then
      throwError "root module {moduleName} shares its first component {root} with the toolchain's library; rename the module so the audit can run"
    if seenRoots.contains root then
      continue
    seenRoots := seenRoots.push root
    -- Lean loads a module from the first entry that holds its first component,
    -- and Lake lists dependency libraries first, so a dependency that ships a
    -- file under the same component would stand in for the root package's.
    let mut holders : Array System.FilePath := #[]
    for entry in projectEntries do
      if (← (entry / root).isDir) || (← (entry / (root ++ ".olean")).pathExists) then
        let real ← IO.FS.realPath entry
        unless holders.contains real do
          holders := holders.push real
    if holders.size > 1 then
      let listed := ", ".intercalate (holders.toList.map (·.toString))
      throwError "root module {moduleName} shares its first component {root} with another library on the search path ({listed}); rename the module so the audit can run"
    for holder in holders do
      unless rootBuilds.contains holder do
        rootBuilds := rootBuilds.push holder
  searchPathRef.set (libDir :: projectEntries)
  -- Without extensions no `initialize` block of the build runs. `Init` comes
  -- along even when the build never imports it, so a build that declares a
  -- core name of its own, such as `propext`, clashes with the toolchain's on
  -- import, is merged with it when it is an identical theorem or Prop-valued
  -- axiom, or is refused below, instead of passing the allowlist by name.
  let env ← importModules (#[({ module := `Init } : Import)] ++ targetModules.toArray.map ({ module := · }))
    {} (loadExts := false)
  -- Every loaded module must have a plain name, every module loaded from the
  -- root package's build, found as Lean's own lookup finds it, must be one the
  -- audit was given, and each root module's list of constant names must name
  -- its constants.
  let targets : Std.HashSet Name := targetModules.foldl (·.insert ·) {}
  let mut fromRootBuild : Std.HashMap String Bool := {}
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    unless autoformAuditPlainModuleName moduleName do
      throwError "the build imports {moduleName}, which is not a plain module name; rebuild from a clean checkout so the audit can run"
    let root := moduleName.getRoot.toString (escape := false)
    let loaded ← match fromRootBuild.get? root with
      | some known => pure known
      | none => autoformAuditLoadsFromRootBuild (libDir :: projectEntries) rootBuilds root
    fromRootBuild := fromRootBuild.insert root loaded
    if loaded && !targets.contains moduleName then
      throwError "{moduleName} loads from the root package's build, but the audit was not given that module; rebuild from a clean checkout so the audit can run"
    if targets.contains moduleName && data.constNames != data.constants.map (·.name) then
      throwError "the constant names of root module {moduleName} do not match its constants; rebuild from a clean checkout so the audit can run"
  -- Lean keeps one of two same-named theorems, for the equation lemmas several
  -- modules generate, and lets a theorem stand in for an axiom of the same
  -- type, for the theorems the module system exports as axioms. A theorem
  -- restating an axiom such as `Lean.trustCompiler`, whose type is `True`,
  -- would take it out of the audit.
  let moduleNames := env.header.moduleNames
  let mut replaced : Std.HashMap Name Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    for declName in data.constNames, info in data.constants do
      if info matches .axiomInfo _ then
        if let some (.thmInfo _) := env.find? declName then
          replaced := replaced.insert declName moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
  unless replaced.isEmpty do
    moduleIdx := 0
    for data in env.header.moduleData do
      for declName in data.constNames, info in data.constants do
        if let some axiomModule := replaced.get? declName then
          if info matches .thmInfo _ then
            throwError "{moduleNames[moduleIdx]!} declares a theorem {declName} in place of the axiom {axiomModule} declares; rename one of them so the audit can run"
      moduleIdx := moduleIdx + 1
    throwError "a theorem of the build stands in for an axiom; rename it so the audit can run"
  return env

/-- The axioms a declaration of the build depends on, through `cache`, which
every call of one audit shares. -/
def autoformAuditAxiomsOf (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (cache : IO.Ref (Std.HashMap Name (Array Name))) (declName : Name) : IO (Array Name) := do
  let (found, updated) := Id.run ((autoformAuditAxioms env copies declName).run (← cache.get))
  cache.set updated
  return found

/-- What a replay record holds for one root module: the digest of its `.olean`
files, the root modules its `.olean` imports, the other root modules that declare
a name its declarations refer to, and, for each such name that more than one
module declares, the module whose copy the build keeps. -/
structure AutoformAuditReplayEntry where
  digest : String
  imports : Array Name
  uses : Array Name
  pins : Array (Name × Name)
  deriving BEq

/-- What the helper passes for the kernel replay: a digest of everything outside
the root package that the build loads, each root module's digest, and, on a pull
request, the record of the last full replay on main. -/
structure AutoformAuditReplayInput where
  dependencies : String
  digests : Std.HashMap Name String
  record : Option (String × Std.HashMap Name AutoformAuditReplayEntry)
  /-- Why a record the helper passed could not be read; the replay is then full. -/
  unreadable : Option String := none

def autoformAuditReadReplayEntry (json : Json) : Except String AutoformAuditReplayEntry := do
  let digest ← (← json.getObjVal? "digest").getStr?
  let imports ← (← (← json.getObjVal? "imports").getArr?).mapM autoformAuditNameOf
  let uses ← (← (← json.getObjVal? "uses").getArr?).mapM autoformAuditNameOf
  let pins ← (← (← json.getObjVal? "pins").getArr?).mapM fun pin => do
    return (← autoformAuditNameOf (← pin.getArrVal? 0), ← autoformAuditNameOf (← pin.getArrVal? 1))
  return { digest, imports, uses, pins }

/-- The replay input, as the helper writes it. -/
def autoformAuditReadReplay (text : String) : Except String AutoformAuditReplayInput := do
  let json ← _root_.Lean.Json.parse text
  let dependencies ← (← json.getObjVal? "dependencies").getStr?
  let mut digests : Std.HashMap Name String := {}
  for entry in (← (← json.getObjVal? "digests").getArr?) do
    digests := digests.insert (← autoformAuditNameOf (← entry.getArrVal? 0)) (← (← entry.getArrVal? 1).getStr?)
  let recordJson ← json.getObjVal? "record"
  if recordJson matches .null then
    return { dependencies, digests, record := none }
  let record : Except String (String × Std.HashMap Name AutoformAuditReplayEntry) := do
    let mut modules : Std.HashMap Name AutoformAuditReplayEntry := {}
    for entry in (← (← recordJson.getObjVal? "modules").getArr?) do
      modules := modules.insert (← autoformAuditNameOf (← entry.getArrVal? 0))
        (← autoformAuditReadReplayEntry (← entry.getArrVal? 1))
    return ((← (← recordJson.getObjVal? "dependencies").getStr?), modules)
  match record with
  | .ok record => return { dependencies, digests, record := some record }
  | .error message => return { dependencies, digests, record := none, unreadable := some message }

/-- A name as the helper spells it: its components, strings and numbers. -/
def autoformAuditNameJson (name : Name) : Json :=
  Json.arr <| name.components.toArray.map fun part =>
    match part with
    | .num _ n => toJson n
    | _ => toJson (part.getString!)

/-- Names in one fixed order, so a record lists each set the same way every run. -/
def autoformAuditSortNames (names : Std.HashSet Name) : Array Name :=
  names.toArray.insertionSort fun a b => Name.cmp a b == .lt

/-- The module whose copy of each shared name the build keeps: the last module
that declares it, since Lean keeps the later of two theorems stated the same way
(and the build refuses a theorem in place of an axiom before this runs). -/
def autoformAuditKeptCopies (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) :
    Std.HashMap Name Name := Id.run do
  let moduleNames := env.header.moduleNames
  let mut kept : Std.HashMap Name Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    for declName in data.constNames do
      if copies.contains declName then
        kept := kept.insert declName moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
  return kept

/-- The root modules that declare each name, read from each module's own list of
the constants it declares. Lean's map from a name to its module also holds names
a module declares only for the compiler, so it does not answer this. -/
def autoformAuditRootDeclarers (env : Environment) (targetModules : List Name) :
    Std.HashMap Name (Array Name) := Id.run do
  let moduleNames := env.header.moduleNames
  let mut declarers : Std.HashMap Name (Array Name) := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let moduleName := moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    if targetModules.contains moduleName then
      for declName in data.constNames do
        declarers := declarers.insert declName ((declarers.getD declName #[]).push moduleName)
  return declarers

/-- Each root module's entry, read from the build. Its imports are those its
`.olean` header lists, which are the modules `importModules` loads for it, kept
when they belong to the root package; whatever else it imports, the dependency
digest covers. Its uses are the other root modules that declare a name its
declarations refer to, every one of them for a name several declare, since
crafted `.olean` bytes can refer to a name outside the module's imports. A module
that refers to a name the build does not hold gets no digest, so no record covers
it, and so does one holding a copy of a shared name other than the copy the build
keeps: a full replay checks only the kept copy, and the other becomes the one a
build keeps once the kept copy is gone. -/
def autoformAuditReplayEntries (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (targetModules : List Name) (declarers : Std.HashMap Name (Array Name)) (digests : Std.HashMap Name String) :
    Array (Name × AutoformAuditReplayEntry) := Id.run do
  let moduleNames := env.header.moduleNames
  let kept := autoformAuditKeptCopies env copies
  let mut entries : Array (Name × AutoformAuditReplayEntry) := #[]
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let moduleName := moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    unless targetModules.contains moduleName do
      continue
    let mut imports : Std.HashSet Name := {}
    for imported in data.imports do
      if targetModules.contains imported.module then
        imports := imports.insert imported.module
    let mut uses : Std.HashSet Name := {}
    let mut shared : Std.HashSet Name := {}
    let mut noDigest := false
    for info in data.constants do
      let isKept (held : ConstantInfo) : Bool := held.levelParams == info.levelParams &&
        held.type == info.type && held.value? (allowOpaque := true) == info.value? (allowOpaque := true)
      if copies.contains info.name && !(env.find? info.name).any isKept then
        noDigest := true
      for used in info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        unless env.contains used do
          noDigest := true
        if copies.contains used then
          shared := shared.insert used
        for holder in declarers.getD used #[] do
          if holder != moduleName then
            uses := uses.insert holder
    let pins := (autoformAuditSortNames shared).filterMap fun declName => (kept.get? declName).map (declName, ·)
    entries := entries.push (moduleName,
      { digest := if noDigest then "" else digests.getD moduleName "", imports := autoformAuditSortNames imports,
        uses := autoformAuditSortNames uses, pins })
  return entries

/-- For each name that more than one root module declares, the root modules that
declare it, which a record covers together or not at all. A full replay checks
only the copy the build keeps, so a covered module's copy cannot stand for an
uncovered one's: that one may be the copy kept, and unchecked. -/
def autoformAuditSharedGroups (declarers : Std.HashMap Name (Array Name)) : Array (Array Name) :=
  declarers.fold (fun found _ held => if held.size > 1 then found.push held else found) #[]

/-- The root modules a record from main covers: a module whose digest, root
imports, uses and pins are the record's, whose pinned root modules' digests are
the record's too, and whose root imports and uses it covers. Uses can point
either way in the import order, so modules leave the set until every one left
has its imports and uses in it, and every group from `autoformAuditSharedGroups`
is in it whole or not at all. -/
def autoformAuditCovered (input : AutoformAuditReplayInput) (entries : Array (Name × AutoformAuditReplayEntry))
    (groups : Array (Array Name)) : Std.HashSet Name := Id.run do
  let some (recordDependencies, record) := input.record | return {}
  if recordDependencies != input.dependencies then
    return {}
  let mut covered : Std.HashSet Name := {}
  for (moduleName, entry) in entries do
    let some recorded := record.get? moduleName | continue
    let pinsHold := entry.pins.all fun (_, kept) =>
      match input.digests.get? kept with
      | some digest => (record.get? kept).any (·.digest == digest)
      | none => true
    if !entry.digest.isEmpty && recorded == entry && pinsHold then
      covered := covered.insert moduleName
  for _ in [0:entries.size] do
    let mut changed := false
    for (moduleName, entry) in entries do
      if covered.contains moduleName && !(entry.imports.all covered.contains && entry.uses.all covered.contains) then
        covered := covered.erase moduleName
        changed := true
    for declarers in groups do
      if declarers.any (!covered.contains ·) && declarers.any covered.contains then
        covered := declarers.foldl (·.erase ·) covered
        changed := true
    unless changed do
      break
  return covered

/-- The record of this run, one line of JSON: what a later pull request reads
when main's audit job uploads it after a full replay. -/
def autoformAuditRecordJson (input : AutoformAuditReplayInput) (entries : Array (Name × AutoformAuditReplayEntry)) :
    String :=
  Json.compress <| Json.mkObj [
    ("format", toJson (1 : Nat)),
    ("dependencies", toJson input.dependencies),
    ("modules", Json.arr <| entries.map fun (moduleName, entry) => Json.arr #[autoformAuditNameJson moduleName,
      Json.mkObj [
        ("digest", toJson entry.digest),
        ("imports", Json.arr (entry.imports.map autoformAuditNameJson)),
        ("uses", Json.arr (entry.uses.map autoformAuditNameJson)),
        ("pins", Json.arr <| entry.pins.map fun (declName, kept) =>
          Json.arr #[autoformAuditNameJson declName, autoformAuditNameJson kept])]])]

-- `Lean.Environment.replay` is deprecated from v4.34 in favor of the kernel
-- environment's; it keeps one spelling for every supported toolchain.
set_option linter.deprecated false in
/-- Send every root constant through the kernel again, on top of a fresh import of
the other modules, throw `failure` if the kernel rejects one, and return this
run's record. The axiom walk trusts whatever the oleans hold, and a root
`run_cmd` can add a declaration with kernel checking off. Call this last:
replaying a constant that reaches `Lean.reduceBool` or `Lean.reduceNat` runs
compiled project code, and the axiom check refuses every such constant, since
both depend on `Lean.trustCompiler`. -/
def autoformAuditKernelReplay (env : Environment) (targetModules : List Name) (isRoot : Name → Bool)
    (copies : Std.HashMap Name (Array ConstantInfo)) (replay : AutoformAuditReplayInput)
    (failure : MessageData) : CommandElabM String := do
  let moduleNames := env.header.moduleNames
  let declarers := autoformAuditRootDeclarers env targetModules
  let entries := autoformAuditReplayEntries env copies targetModules declarers replay.digests
  let covered := autoformAuditCovered replay entries (autoformAuditSharedGroups declarers)
  -- A module a record covers loads with the others, unchecked; it imports only
  -- modules outside the root package and other covered modules.
  let baseImports := moduleNames.filterMap fun moduleName =>
    if targetModules.contains moduleName && !covered.contains moduleName then none
    else some ({ module := moduleName } : Import)
  -- What a covered module declares is in `base` already, and every other root
  -- module that declares it is covered too.
  let heldByCovered (declName : Name) : Bool := (declarers.getD declName #[]).any covered.contains
  let mut rootConstants : Std.HashMap Name ConstantInfo := {}
  for (declName, info) in env.constants do
    if isRoot declName && !heldByCovered declName then
      rootConstants := rootConstants.insert declName info
  let replayed ← (do
      let base ← importModules baseImports {} (loadExts := false)
      discard <| Lean.Environment.replay rootConstants base : IO Unit).toBaseIO
  if let .error error := replayed then
    logError m!"kernel replay of the root package failed: {error}"
    throwError failure
  let rootModules := entries.size
  if let some problem := replay.unreadable then
    logInfo m!"kernel replay: all {rootModules} root module(s) replayed, since main's record cannot be read: {problem}"
  else if replay.record.isNone then
    logInfo m!"kernel replay: all {rootModules} root module(s) replayed"
  else
    logInfo m!"kernel replay: {rootModules - covered.size} root module(s) replayed, {covered.size} covered by main's record of a full replay"
  return autoformAuditRecordJson replay entries

/-- The strict audit of the modules in `moduleJson`. Every root-package
declaration must be safe and depend on no axiom but `propext`,
`Classical.choice` and `Quot.sound`. Each target in `tableJson`, a `lean:` name
of the strict policy's assumption contract, must be a declaration of the build:
the root scan covers those in the root package, and any other gets the same
safety and axiom checks. A target that resolves to a wanted placeholder, or to a
public alias of one, passes as wanted only when its article's state is one a
placeholder may back. Last, the root package must pass the kernel replay. -/
def autoformAuditStrict (moduleJson tableJson replayJson : String) : CommandElabM Unit := do
  let targetModules ← match autoformAuditReadModules moduleJson with
    | .ok modules => pure modules
    | .error message => throwError "cannot read the module list: {message}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets ← match autoformAuditReadTargets tableJson with
    | .ok targets => pure targets
    | .error message => throwError "cannot read the target table: {message}"
  let replay ← match autoformAuditReadReplay replayJson with
    | .ok replay => pure replay
    | .error message => throwError "cannot read the replay input: {message}"
  let env ← autoformAuditImportBuild targetModules
  let copies := autoformAuditSharedCopies env
  let axiomCache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let axiomsOf := autoformAuditAxiomsOf env copies axiomCache
  let rootNames := autoformAuditRootNames env targetModules
  let isRoot := rootNames.contains
  let mut errors : Array MessageData := #[]
  let mut checked : Nat := 0
  let mut badSafety : Array Name := #[]
  let mut badAxioms : Array (Name × Name) := #[]
  for (declName, info) in env.constants do
    if isRoot declName && !autoformAuditCompiledCopy declName info &&
        !autoformAuditCtorIdxImpl env declName info then
      checked := checked + 1
      if autoformAuditUnsafeOrPartial env declName info then
        badSafety := badSafety.push declName
      for usedAxiom in (← axiomsOf declName) do
        unless allowed.contains usedAxiom do
          badAxioms := badAxioms.push (declName, usedAxiom)
  let wanted := autoformAuditWantedIndex env isRoot
  let mut wantedLines : Array MessageData := #[]
  for (declName, article, state, mayBeWanted) in targets do
    match autoformAuditResolve env wanted declName with
    | .error 0 =>
      errors := errors.push m!"{declName} [{article}] is not a declaration of the Lean build; fix the article's lean: name or build the module that declares it"
    | .error count =>
      errors := errors.push m!"{declName} [{article}] names a wanted placeholder in each of {count} modules; give them different names"
    | .ok (resolved, info) =>
      -- A wanted placeholder, or a public alias of one, defers its proof or construction.
      if let some head := autoformAuditWantedHead info.type then
        if !mayBeWanted then
          errors := errors.push m!"{declName} [{article}] is a wanted placeholder ({head}), which defers its proof or construction, so it cannot back an article recorded as {state}"
        else unless badSafety.contains resolved || badAxioms.any (·.1 == resolved) do
          wantedLines := wantedLines.push m!"wanted: {declName} [{article}]"
        continue
      -- No article states a compiled copy or a `ctorIdx._impl`, and the root scan skips them, so a
      -- target that names one, in or outside the root package, is refused here and checked no further.
      if autoformAuditCompiledCopy declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled copy of a recursive definition; name the definition itself"
        continue
      if autoformAuditCtorIdxImpl env declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled implementation of {declName.getPrefix}; name the definition itself"
        continue
      unless isRoot declName do
        if autoformAuditUnsafeOrPartial env declName info then
          errors := errors.push m!"{declName} [{article}] is outside the root package and is unsafe or partial"
        for usedAxiom in (← axiomsOf declName) do
          if autoformAuditCycleRoot.isPrefixOf usedAxiom then
            errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get)
              m!"{declName} [{article}] is outside the root package and" usedAxiom)
          else if (env.find? usedAxiom).isNone then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on {usedAxiom}, which no module of the build declares"
          else unless allowed.contains usedAxiom do
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on unexpected axiom {usedAxiom}"
  for line in wantedLines do
    logInfo line
  for declName in badSafety do
    logError m!"unsafe or partial declaration: {declName}"
  for (declName, usedAxiom) in badAxioms do
    if autoformAuditCycleRoot.isPrefixOf usedAxiom then
      logError (autoformAuditCycleError env copies (← axiomCache.get) m!"{declName}" usedAxiom)
    else if (env.find? usedAxiom).isNone then
      logError m!"{declName} depends on {usedAxiom}, which no module of the build declares"
    else
      logError m!"{declName} depends on unexpected axiom {usedAxiom}"
  for error in errors do
    logError error
  if checked == 0 then
    throwError "kernel-trust audit found no root-package declarations"
  unless badSafety.isEmpty && badAxioms.isEmpty && errors.isEmpty do
    logInfo m!"kernel replay of the root package skipped: it runs once every other check passes"
    throwError "root-package declarations failed the kernel-trust audit"
  let record ← autoformAuditKernelReplay env targetModules isRoot copies replay "root-package declarations failed the kernel-trust audit"
  -- The audit step keeps the record only from the line just before the success line.
  logInfo m!"replay record: {record}"
  logInfo m!"kernel trust clean ({checked} root-package declaration(s) audited)"

/-- The open-statement audit of the modules in `moduleJson`. The strict audit's
rules hold with one exception: a theorem that an open article in `articleJson`
names may keep `sorry` in its proof. Whatever reaches such a statement is
reported as conditional on it, and must belong to an article whose Markdown
dependencies reach it. -/
def autoformAuditOpen (moduleJson articleJson replayJson : String) : CommandElabM Unit := do
  let targetModules ← match autoformAuditReadModules moduleJson with
    | .ok modules => pure modules
    | .error message => throwError "cannot read the module list: {message}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let articles ← match autoformOpenAuditReadArticles articleJson with
    | .ok articles => pure articles
    | .error message => throwError "cannot read the article table: {message}"
  let replay ← match autoformAuditReadReplay replayJson with
    | .ok replay => pure replay
    | .error message => throwError "cannot read the replay input: {message}"
  let env ← autoformAuditImportBuild targetModules
  let copies := autoformAuditSharedCopies env
  let axiomCache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let axiomsOf := autoformAuditAxiomsOf env copies axiomCache
  let rootNames := autoformAuditRootNames env targetModules
  let isRoot := rootNames.contains
  let mut errors : Array MessageData := #[]
  let mut openSet : Std.HashSet Name := {}
  for (declName, _, isOpen, _) in articles do
    if isOpen && isRoot declName then
      if let some (.thmInfo _) := env.find? declName then
        openSet := openSet.insert declName
  let mut roots : Array Name := #[]
  for (declName, info) in env.constants do
    if isRoot declName && !autoformAuditCompiledCopy declName info &&
        !autoformAuditCtorIdxImpl env declName info then
      roots := roots.push declName
  roots := roots.qsort Name.lt
  let mut hitCache : Std.HashMap Name (Array Name) := {}
  -- Declarations with an error, and those resting on one, get no info line that
  -- reads as a clean result.
  let mut failed : Std.HashSet Name := {}
  let mut brokenCache : Std.HashMap Name Bool := {}
  for declName in roots do
    let some info := env.find? declName | continue
    let reported := errors.size
    if autoformAuditUnsafeOrPartial env declName info then
      errors := errors.push m!"unsafe or partial declaration: {declName}"
    let usedAxioms ← axiomsOf declName
    for usedAxiom in usedAxioms do
      if autoformAuditCycleRoot.isPrefixOf usedAxiom then
        errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get) m!"{declName}" usedAxiom)
      else if (env.find? usedAxiom).isNone then
        errors := errors.push m!"{declName} depends on {usedAxiom}, which no module of the build declares"
      else unless usedAxiom == ``sorryAx || allowed.contains usedAxiom do
        errors := errors.push m!"{declName} depends on unexpected axiom {usedAxiom}"
    let typeConstants := info.type.getUsedConstants
    -- Values are read by kind: `ConstantInfo.value?` hides theorem proofs by
    -- default, and a hidden proof would pass this check vacuously.
    let valueConstants := match info with
      | .thmInfo val => val.value.getUsedConstants
      | .defnInfo val => val.value.getUsedConstants
      | .opaqueInfo val => val.value.getUsedConstants
      | _ => #[]
    if typeConstants.contains ``sorryAx then
      errors := errors.push m!"{declName} has sorry in its statement; state the claim in full and keep sorry only in the proof"
    else if valueConstants.contains ``sorryAx && !openSet.contains declName then
      errors := errors.push m!"{declName} contains sorry but is not an open statement: only a theorem that an open article's lean: names may keep a sorry, written directly in its own proof, not in a helper, where clause or definition; Lean compiles a recursive proof into auxiliaries such as _f and _unary, so a recursive open statement's proof must be exactly sorry"
    let mut external : Array Name := #[]
    for used in typeConstants ++ valueConstants do
      if used == ``sorryAx || isRoot used || external.contains used then
        continue
      external := external.push used
      if (← axiomsOf used).contains ``sorryAx then
        errors := errors.push m!"{declName} uses {used}, which is outside the root package and depends on sorry"
    let (hits, cache) := Id.run ((autoformOpenAuditOpenHits env copies isRoot openSet
      (autoformAuditBlockOf env declName)).run hitCache)
    hitCache := cache
    if errors.size == reported && usedAxioms.contains ``sorryAx && hits.isEmpty then
      errors := errors.push m!"{declName} depends on sorry outside every declared open statement"
    if errors.size != reported then
      failed := failed.insert declName
  let mut openCount : Nat := 0
  let mut conditionalCount : Nat := 0
  let mut statusLines : Array MessageData := #[]
  let wanted := autoformAuditWantedIndex env isRoot
  for (declName, article, isOpen, allowedOpen, state, mayBeWanted) in articles do
    let reported := errors.size
    match autoformAuditResolve env wanted declName with
    | .error 0 =>
      errors := errors.push m!"{declName} [{article}] is not a declaration of the Lean build; fix the article's lean: name or build the module that declares it"
    | .error count =>
      errors := errors.push m!"{declName} [{article}] names a wanted placeholder in each of {count} modules; give them different names"
    | .ok (resolved, info) =>
      -- As in the strict probe, a wanted placeholder or a public alias of one gets the wanted rule.
      if let some head := autoformAuditWantedHead info.type then
        if !mayBeWanted then
          errors := errors.push m!"{declName} [{article}] is a wanted placeholder ({head}), which defers its proof or construction, so it cannot back an article recorded as {state}"
        else
          let (reachesFailed, cache) := Id.run ((autoformOpenAuditReachesFailed env copies isRoot openSet failed
            (autoformAuditBlockOf env resolved)).run brokenCache)
          brokenCache := cache
          unless failed.contains resolved || reachesFailed do
            statusLines := statusLines.push m!"wanted: {declName} [{article}]"
        continue
      -- As in the strict probe, a target that names a compiled copy or a `ctorIdx._impl` is refused
      -- and checked no further.
      if autoformAuditCompiledCopy declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled copy of a recursive definition; name the definition itself"
        continue
      if autoformAuditCtorIdxImpl env declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled implementation of {declName.getPrefix}; name the definition itself"
        continue
      if !isRoot declName then
        if autoformAuditUnsafeOrPartial env declName info then
          errors := errors.push m!"{declName} [{article}] is outside the root package and is unsafe or partial"
        for usedAxiom in (← axiomsOf declName) do
          if autoformAuditCycleRoot.isPrefixOf usedAxiom then
            errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get)
              m!"{declName} [{article}] is outside the root package and" usedAxiom)
          else if (env.find? usedAxiom).isNone then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on {usedAxiom}, which no module of the build declares"
          else if usedAxiom == ``sorryAx then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on sorry"
          else unless allowed.contains usedAxiom do
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on unexpected axiom {usedAxiom}"
        if errors.size == reported then
          statusLines := statusLines.push m!"sorry-free: {declName} [{article}]"
      else
        let block := autoformAuditBlockOf env declName
        let (hits, cache) := Id.run ((autoformOpenAuditOpenHits env copies isRoot openSet block).run hitCache)
        hitCache := cache
        let (reachesFailed, cache) := Id.run
          ((autoformOpenAuditReachesFailed env copies isRoot openSet failed block).run brokenCache)
        brokenCache := cache
        let broken := failed.contains declName || reachesFailed
        let undeclared := hits.filter (fun hit => !allowedOpen.contains hit)
        unless undeclared.isEmpty do
          errors := errors.push m!"{declName} [{article}] rests on open statement(s) {autoformOpenAuditNameList undeclared}, which its article's Markdown dependencies do not reach; add the dependency to the article or stop using them"
        if openSet.contains declName then
          unless isOpen do
            errors := errors.push m!"{declName} [{article}] is an open statement, but its article records it as proved"
          openCount := openCount + 1
          let ownSorry := match info with
            | .thmInfo val => val.value.getUsedConstants.contains ``sorryAx
            | _ => false
          if errors.size == reported && !broken then
            if ownSorry then
              statusLines := statusLines.push m!"open statement (proof is sorry): {declName} [{article}]"
            else if (← axiomsOf declName).contains ``sorryAx then
              statusLines := statusLines.push m!"open statement (proof depends on sorry elsewhere): {declName} [{article}]"
            else
              statusLines := statusLines.push m!"open statement (proof is sorry-free; restate it if retracted, then record proof: formalized): {declName} [{article}]"
        else if !hits.isEmpty then
          conditionalCount := conditionalCount + 1
          if errors.size == reported && !broken then
            statusLines := statusLines.push m!"conditional: {declName} [{article}] rests on open statement(s) {autoformOpenAuditNameList hits}"
        else unless (← axiomsOf declName).contains ``sorryAx do
          if errors.size == reported && !broken then
            statusLines := statusLines.push m!"sorry-free: {declName} [{article}]"
  if roots.isEmpty || !errors.isEmpty then
    for line in statusLines do
      logInfo line
    for error in errors do
      logError error
    if roots.isEmpty then
      throwError "open-statement audit found no root-package declarations"
    logInfo m!"kernel replay of the root package skipped: it runs once every other check passes"
    throwError "root-package declarations failed the open-statement audit"
  -- The replay names only the first declaration it rejects, so after a failure
  -- no article gets a line that reads as a clean result.
  let record ← autoformAuditKernelReplay env targetModules isRoot copies replay "root-package declarations failed the open-statement audit"
  for line in statusLines do
    logInfo line
  -- The audit step keeps the record only from the line just before the success line.
  logInfo m!"replay record: {record}"
  logInfo m!"kernel trust clean except declared open statements ({roots.size} root-package declaration(s) audited; {openCount} open statement(s), {conditionalCount} conditional declaration(s))"
