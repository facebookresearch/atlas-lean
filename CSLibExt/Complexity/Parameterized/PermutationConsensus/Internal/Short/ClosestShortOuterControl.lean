/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.ClosestOuterRowScan
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildrenWithContext
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortSetupCorrect
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortWire
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildOrder
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

@[expose] public section

/-! # The short outer classifier: canonical node input and shared workspaces -/

namespace Cslib.Complexity.ClosestShortOuter

open Cslib.Complexity.Internal
open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools
open PermutationConsensus.ClosestSearch (permWord length_permWord)
open PermutationConsensus.ClosestSearch.ShortLocalTrace
open ClosestOuterRowScan (Inner)

set_option autoImplicit false

/- The framed fields preceding the node's unary residual radius. -/
inductive Part | rows | radius | word
  deriving DecidableEq

instance : Fintype Part := Fintype.ofList [.rows, .radius, .word] (by intro k; cases k <;> decide)

/- The scan, cutoff, and child generator share the canonical row tapes. -/
inductive K (J : Type) | input | splitTmp | copyTmp | ctxRev
  | scan (k : ClosestOuterRowScan.K J) | setup (k : ClosestShortSetup.K)
  | child (k : ClosestShortChildrenWithContext.K)
  deriving DecidableEq, Fintype

/- No inner test is performed once the first failing row is available. -/
inductive Lab (A : Type) | parse (p : Part) (l : PairSplit.Lab)
  | scan (l : ClosestOuterRowScan.Lab A) | setup (l : ClosestShortSetup.Lab)
  | child (l : ClosestShortChildrenWithContext.Lab) | fuel | copyR | backR | copyD | backD
  | ctxRows | ctxRadius | ctxBack | clean (expands : Bool) | yes | skip | children
  deriving DecidableEq, Fintype

variable {J A : Type} [DecidableEq J] (P : ClosestOuterRowScan.Inner J A)

/- Local node input. -/
abbrev start : Lab A := .parse .rows .read
/- Final framed child output. -/
abbrev output : K J := .child ClosestShortChildrenWithContext.outputStack

abbrev rowKey : K J := .scan .rows
abbrev radiusKey : K J := .scan (.inner P.budget)
abbrev xKey : K J := .scan (.inner P.candidate)
abbrev yKey : K J := .scan (.inner P.tested)
abbrev allowanceKey : K J := .setup .allowance
abbrev maskKey : K J := .child (.gen .mask)
abbrev contextKey : K J := .child ClosestShortChildrenWithContext.contextStack

def parseKey : Part → K J
  | .rows => rowKey
  | .radius => radiusKey P
  | .word => xKey P

def parseExit : Part → Lab A
  | .rows => .parse .radius .read
  | .radius => .parse .word .read
  | .word => .scan .copy

def parseKeys (p : Part) : SplitKeys (K J) :=
  ⟨.input, parseKey P p, .splitTmp, by cases p <;> simp [parseKey], by simp,
    by cases p <;> simp [parseKey]⟩

def parseLabel (p : Part) : PairSplit.Lab → Lab A
  | .good => parseExit p
  | .bad => .clean false
  | l => .parse p l

def scanEmb : SEmb (fun _ : ClosestOuterRowScan.K J => Bool) (fun _ : K J => Bool) where
  e := K.scan
  inj _ _ h := K.scan.inj h
  ι _ := Equiv.refl Bool

def scanLabel : ClosestOuterRowScan.Lab A → Lab A
  | .all => .yes
  | .firstFail => .fuel
  | l => .scan l

def setupKey (k : ClosestShortSetup.K) : K J :=
  if k = .pos (.source .a) then xKey P
  else if k = .pos (.source .b) then yKey P
  else if k = .near .output then maskKey else .setup k

def setupEmb : SEmb (fun _ : ClosestShortSetup.K => Bool) (fun _ : K J => Bool) where
  e := setupKey P
  inj a b h := by
    by_cases ha : a = .pos (.source .a) <;> by_cases hb : b = .pos (.source .a) <;>
      by_cases ha' : a = .pos (.source .b) <;> by_cases hb' : b = .pos (.source .b) <;>
      by_cases ha'' : a = .near .output <;> by_cases hb'' : b = .near .output <;>
      simp_all [setupKey, P.xy, P.xy.symm]
  ι _ := Equiv.refl Bool

def setupLabel : ClosestShortSetup.Lab → Lab A
  | .done true => .ctxRows
  | .done false => .clean false
  | l => .setup l

def childKey (k : ClosestShortChildrenWithContext.K) : K J :=
  if k = .gen ClosestShortChildren.rowStack then xKey P
  else if k = .gen ClosestShortChildren.budgetStack then .input else .child k

def childEmb :
    SEmb (fun _ : ClosestShortChildrenWithContext.K => Bool) (fun _ : K J => Bool) where
  e := childKey P
  inj a b h := by
    by_cases ha : a = .gen ClosestShortChildren.rowStack <;>
      by_cases hb : b = .gen ClosestShortChildren.rowStack <;>
      by_cases ha' : a = .gen ClosestShortChildren.budgetStack <;>
      by_cases hb' : b = .gen ClosestShortChildren.budgetStack <;> simp_all [childKey]
  ι _ := Equiv.refl Bool

def childLabel : ClosestShortChildrenWithContext.Lab → Lab A
  | .pre .good => .clean true
  | l => .child l

variable [Fintype J] [DecidableEq A]

/- Explicit enumeration for full-scratch cleanup in a DFS local call. -/
noncomputable def cleanKeys (expands : Bool) : List (K J) :=
  (if expands then Finset.univ.erase output else Finset.univ).toList

/- Concrete classifier program. The remaining-budget stack is used in place by the generator. -/
noncomputable def prog : Lab A → TM2.Stmt (fun _ : K J => Bool) (Lab A) Bool
  | .parse p l => mapS (parseKeys P p).emb (parseLabel p) (PairSplit.prog l)
  | .scan l => mapS scanEmb scanLabel (ClosestOuterRowScan.prog P l)
  | .setup l => mapS (setupEmb P) setupLabel (ClosestShortSetup.prog l)
  | .child l => mapS (childEmb P) childLabel (ClosestShortChildrenWithContext.prog l)
  | .fuel => .peek .input (fun _ b => b.isSome) <| .branch id
      (.pop .input (fun _ _ => false) <| .push allowanceKey (fun _ => true) <|
        .goto fun _ => .copyR)
      (.goto fun _ => .clean false)
  | .copyR => moveB .input .copyTmp some id .copyR .backR
  | .backR => splitB .copyTmp .input allowanceKey some id id .backR .copyD
  | .copyD => moveB (radiusKey P) .copyTmp some id .copyD .backD
  | .backD => splitB .copyTmp (radiusKey P) allowanceKey some id id .backD
      (.setup ClosestShortSetup.start)
  | .ctxRows => emitFrame rowKey .ctxRev some id .ctxRows .ctxRadius
  | .ctxRadius => emitFrame (radiusKey P) .ctxRev some id .ctxRadius .ctxBack
  | .ctxBack => moveB .ctxRev contextKey some id .ctxBack
      (.child ClosestShortChildrenWithContext.start)
  | .clean b => cleanS (cleanKeys b) (.clean b) (if b then .children else .skip)
  | .yes | .skip | .children => .halt

private theorem embeds_parse (p : Part) :
    Embeds (parseKeys P p).emb (parseLabel p) PairSplit.prog (prog P) := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_scan :
    Embeds scanEmb scanLabel (ClosestOuterRowScan.prog P) (prog P) := by
  intro l
  cases l with
  | all | firstFail => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_setup :
    Embeds (setupEmb P) setupLabel ClosestShortSetup.prog (prog P) := by
  intro l
  cases l with
  | done => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_child :
    Embeds (childEmb P) childLabel ClosestShortChildrenWithContext.prog (prog P) := by
  intro l
  cases l with
  | gen => exact Or.inl rfl
  | pre l => cases l <;> first | exact Or.inr rfl | exact Or.inl rfl

/- Only these boundary stacks can be nonempty. -/
structure Data where
  input : List Bool := []
  rows : List Bool := []
  radius : List Bool := []
  x : List Bool := []
  y : List Bool := []
  allow : List Bool := []
  mask : List Bool := []
  ctx : List Bool := []
  rev : List Bool := []
  out : List Bool := []

omit [Fintype J] [DecidableEq A] in
/- Read only the populated fields from a boundary layout. -/
def st (s : Data) : K J → List Bool
  | .input => s.input
  | .scan .rows => s.rows
  | .scan (.inner k) =>
    if k = P.candidate then s.x else if k = P.tested then s.y
    else if k = P.budget then s.radius else []
  | .setup .allowance => s.allow
  | .child (.gen .mask) => s.mask
  | .child (.pre .context) => s.ctx
  | .child (.pre .output) => s.out
  | .ctxRev => s.rev
  | _ => []

def put (s : Data) (p : Part) (v : List Bool) : Data :=
  match p with
  | .rows => {s with rows := v}
  | .radius => {s with radius := v}
  | .word => {s with x := v}

omit [Fintype J] [DecidableEq A] in
private theorem st_put (s : Data) (p : Part) (v : List Bool) :
    update (st P s) (parseKey P p) v = st P (put s p v) := by
  funext k
  cases k with
  | scan k =>
    cases k with
    | inner j =>
      cases p <;> by_cases h : j = P.candidate <;> by_cases h' : j = P.tested <;>
        by_cases h'' : j = P.budget <;>
        simp_all [st, put, parseKey, P.xy, P.xd, P.yd, P.yd.symm, P.xd.symm]
    | _ => cases p <;> rfl
  | setup k => cases k <;> cases p <;> rfl
  | child k => cases k with
    | gen j => cases j <;> cases p <;> rfl
    | pre j => cases j <;> cases p <;> rfl
  | _ => cases p <;> rfl

omit [Fintype J] [DecidableEq A] in
private theorem st_input (s : Data) (x : List Bool) :
    update (st P s) .input x = st P {s with input := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen k => cases k <;> rfl | pre k => cases k <;> rfl
  | _ => rfl

private theorem parse_one (s : Data) (p : Part) (x r : List Bool) (v : Bool)
    (hs : s.input = delimit x ++ r) (he : st P s (parseKey P p) = []) :
    ∃ v', RunLe (prog P) (2 * x.length + 2) ⟨some (.parse p .read), v, st P s⟩
      ⟨some (parseExit p), v', st P (put {s with input := r} p x)⟩ := by
  obtain ⟨v', hr⟩ := split_run (parseKeys P p) (parseLabel p) (embeds_parse P p)
    x r (st P s) v hs rfl
  change RunLe (prog P) _ _ ⟨some (parseExit p), v',
    update (update (st P s) .input r) (parseKey P p) (x ++ st P s (parseKey P p))⟩ at hr
  rw [st_input, he, List.append_nil, st_put] at hr
  exact ⟨v', hr⟩

/- Boundary immediately after parsing the canonical inputs of a local outer call. -/
def parsed (rows x : List Bool) (d r : ℕ) : Data :=
  {rows := rows, x := x, radius := cnt true d, input := cnt true r}

/- The actual three frame splits for a canonical outer node. -/
theorem parse_run {n : ℕ} (rows : List (List ℕ)) (d : ℕ) (node : SearchNode n) :
    let w := bitEncode rows
    let x := bitEncode (permWord node.2)
    let wire := wireNode (outerContext rows d) node
    ∃ v, RunLe (prog P) (2 * (w.length + d + x.length) + 6)
      ⟨some start, false, st P {input := wire}⟩
      ⟨some (.scan .copy), v, st P (parsed w x d node.1)⟩ := by
  let w := bitEncode rows
  let x := bitEncode (permWord node.2)
  let t := cnt true node.1
  let r₀ := delimit x ++ t
  let r₁ := delimit (cnt true d) ++ r₀
  let s : Data := {input := wireNode (outerContext rows d) node}
  have hs : s.input = delimit w ++ r₁ := by simp [s, wireNode, outerContext, r₁, r₀, w, x, t,
    List.append_assoc]
  obtain ⟨v₁, h₁⟩ := parse_one P s .rows w r₁ false hs rfl
  obtain ⟨v₂, h₂⟩ := parse_one P (put {s with input := r₁} .rows w) .radius
    (cnt true d) r₀ v₁ rfl (by simp [st, parseKey, put, s, P.xd.symm, P.yd.symm])
  obtain ⟨v₃, h₃⟩ := parse_one P (parsed w [] d 0 |> fun z => {z with input := r₀})
    .word x t v₂ rfl (by simp [st, parseKey, parsed])
  refine ⟨v₃, ((h₁.trans h₂).trans h₃).mono ?_⟩
  simp only [List.length_replicate]
  change 2 * w.length + 2 + (2 * d + 2) + (2 * x.length + 2) ≤ 2 * (w.length + d + x.length) + 6
  omega

/- The canonical scan with the first failing row left on the physical `y` tape. -/
theorem scan_run (rows : List (List ℕ)) (x : List ℕ) (d r : ℕ) (v : Bool)
    (h : ∀ y ∈ rows, P.Domain x y d) :
    let w := bitEncode rows
    let X := bitEncode x
    let bad := ClosestOuterRowScan.firstFailing P x d rows
    RunLe (prog P) (7 * w.length + 3 + ClosestOuterRowScan.charge P x d rows)
      ⟨some (.scan .copy), v, st P (parsed w X d r)⟩
      ⟨some (if bad.isSome then .fuel else .yes), false,
        st P {parsed w X d r with y := (bad.map bitEncode).getD []}⟩ := by
  let w := bitEncode rows
  let X := bitEncode x
  let bad := ClosestOuterRowScan.firstFailing P x d rows
  have hr := ClosestOuterRowScan.run P x rows d v h
  have ha (y : List Bool) : Agree scanEmb (ClosestOuterRowScan.st P w [] X d y)
      (st P {parsed w X d r with y := y}) := by
    intro k
    cases k <;> simp [scanEmb, st, parsed, ClosestOuterRowScan.st, ClosestOuterRowScan.callStacks]
  have hf : Frame scanEmb (st P (parsed w X d r))
      (st P {parsed w X d r with y := (bad.map bitEncode).getD []}) := by
    intro k hk
    cases k with
    | scan j => exact (hk j rfl).elim
    | setup j => cases j <;> rfl
    | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
    | _ => rfl
  have ht := embed_to (M := prog P) (embeds_scan P) hr (ha []) (ha _) hf
  cases hb : bad.isSome <;> simpa [bad, w, X, parsed, hb, scanLabel] using ht

/- An upper bound on the length of every occupied stack in a phase-boundary layout. -/
def Data.mass (s : Data) : ℕ := s.input.length + s.rows.length + s.radius.length + s.x.length +
  s.y.length + s.allow.length + s.mask.length + s.ctx.length + s.rev.length + s.out.length

omit [Fintype J] [DecidableEq A] in
private theorem length_le_mass (s : Data) (k : K J) : (st P s k).length ≤ s.mass := by
  cases k with
  | scan j =>
    cases j with
    | inner j =>
      simp only [st, Data.mass]
      split_ifs <;> (try simp only [List.length_nil]) <;> omega
    | _ => simp only [st, Data.mass, List.length_nil]; omega
  | setup j => cases j <;> simp only [st, Data.mass, List.length_nil] <;> omega
  | child j => cases j with
    | gen j => cases j <;> simp only [st, Data.mass, List.length_nil] <;> omega
    | pre j => cases j <;> simp only [st, Data.mass, List.length_nil] <;> omega
  | _ => simp only [st, Data.mass, List.length_nil]; omega

omit [Fintype J] [DecidableEq A] in
/- The single input stack really is the whole initialized local layout. -/
theorem initial_eq (wire : List Bool) :
    st P {input := wire} = update (fun _ => []) .input wire := by
  funext k
  cases k with
  | scan j => cases j <;> simp [st]
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

/- Clear all private tapes, retaining only the final output on expansion. -/
theorem cleanup (s : Data) (b v : Bool) :
    RunLe (prog P) (s.mass + 1) ⟨some (.clean b), v, st P s⟩
      ⟨some (if b then .children else .skip), false,
        if b then update (fun _ => []) output s.out else fun _ => []⟩ := by
  have hnd : (cleanKeys (J := J) b).Nodup := Finset.nodup_toList _
  have hr := MetaMathlibExt.TM2Program.clean_run (M := prog P) (ks := cleanKeys b)
    (self := .clean b) (next := if b then .children else .skip) rfl hnd s.mass v
    (st P s) (fun k _ => length_le_mass P s k)
  have he : (fun k => if k ∈ cleanKeys b then [] else st P s k) =
      if b then update (fun _ => []) output s.out else fun _ => [] := by
    funext k
    cases b with
    | false => simp [cleanKeys]
    | true =>
      by_cases hk : k = output
      · subst k; simp [cleanKeys, st, output, ClosestShortChildrenWithContext.outputStack]
      · simp [cleanKeys, hk]
  exact he ▸ hr

omit [Fintype J] [DecidableEq A] in
private theorem st_allow (s : Data) (x : List Bool) :
    update (st P s) allowanceKey x = st P {s with allow := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

omit [Fintype J] [DecidableEq A] in
private theorem st_rev (s : Data) (x : List Bool) :
    update (st P s) .ctxRev x = st P {s with rev := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

omit [Fintype J] [DecidableEq A] in
private theorem st_mask (s : Data) (x : List Bool) :
    update (st P s) maskKey x = st P {s with mask := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

omit [Fintype J] [DecidableEq A] in
private theorem st_ctx (s : Data) (x : List Bool) :
    update (st P s) contextKey x = st P {s with ctx := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

omit [Fintype J] [DecidableEq A] in
private theorem st_out (s : Data) (x : List Bool) :
    update (st P s) output x = st P {s with out := x} := by
  funext k
  cases k with
  | scan j => cases j <;> rfl
  | setup j => cases j <;> rfl
  | child j => cases j with | gen j => cases j <;> rfl | pre j => cases j <;> rfl
  | _ => rfl

/- An exhausted residual budget skips straight to cleanup. -/
theorem fuel_zero (s : Data) (v : Bool) (h : s.input = []) :
    RunLe (prog P) 1 ⟨some .fuel, v, st P s⟩ ⟨some (.clean false), false, st P s⟩ := by
  apply (Run.single ?_).le le_rfl
  simp [h, prog, TM2.stepAux, st]

/- Consume one residual step, then produce the unary allowance `d + (r + 1)` without
consuming the caller's radius or the remaining child budget. -/
theorem fuel_run (w x y : List Bool) (d r : ℕ) (v : Bool) :
    let s := {parsed w x d (r + 1) with y := y}
    let t := {parsed w x d r with y := y, allow := cnt true (d + (r + 1))}
    RunLe (prog P) (2 * r + 2 * d + 5) ⟨some .fuel, v, st P s⟩
      ⟨some (.setup ClosestShortSetup.start), false, st P t⟩ := by
  let s := {parsed w x d (r + 1) with y := y}
  let s₁ := {parsed w x d r with y := y, allow := [true]}
  let s₂ := {parsed w x d r with y := y, allow := cnt true (r + 1)}
  let t := {parsed w x d r with y := y, allow := cnt true (d + (r + 1))}
  have first : RunLe (prog P) 1 ⟨some .fuel, v, st P s⟩ ⟨some .copyR, false, st P s₁⟩ := by
    apply (Run.single ?_).le le_rfl
    have he : update (update (st P s) .input (cnt true r)) allowanceKey [true] = st P s₁ := by
      rw [st_input, st_allow]
      rfl
    exact congrArg (fun S => (⟨some (Lab.copyR : Lab A), false, S⟩ : TM2.Cfg _ (Lab A) Bool)) he
  have h₁ := copy_run (M := prog P) (a := K.input) (b := allowanceKey) (t := K.copyTmp)
    (first := .copyR) (second := .backR) (next := .copyD) rfl rfl
    (by simp) (by simp) (by simp) (st P s₁) false rfl
  change RunLe (prog P) (2 * (cnt true r).length + 2) _
    ⟨some .copyD, false, update (st P s₁) allowanceKey (cnt true r ++ [true])⟩ at h₁
  rw [st_allow, List.length_replicate] at h₁
  have h₁' : RunLe (prog P) (2 * r + 2) ⟨some .copyR, false, st P s₁⟩
      ⟨some .copyD, false, st P s₂⟩ := by
    have ha : cnt true r ++ [true] = cnt true (r + 1) := by
      change cnt true r ++ cnt true 1 = _
      rw [List.replicate_append_replicate]
    simpa only [s₂, s₁, ha] using h₁
  have h₂ := copy_run (M := prog P) (a := radiusKey P) (b := allowanceKey) (t := K.copyTmp)
    (first := .copyD) (second := .backD) (next := .setup ClosestShortSetup.start) rfl rfl
    (by simp) (by simp) (by simp) (st P s₂) false rfl
  have hd : st P s₂ (radiusKey P) = cnt true d := by
    simp [st, s₂, parsed, P.xd.symm, P.yd.symm]
  rw [hd] at h₂
  change RunLe (prog P) (2 * (cnt true d).length + 2) _
    ⟨some (.setup ClosestShortSetup.start), false,
      update (st P s₂) allowanceKey (cnt true d ++ cnt true (r + 1))⟩ at h₂
  rw [st_allow, List.length_replicate, List.replicate_append_replicate] at h₂
  have h₂' : RunLe (prog P) (2 * d + 2) ⟨some .copyD, false, st P s₂⟩
      ⟨some (.setup ClosestShortSetup.start), false, st P t⟩ := h₂
  exact ((first.trans h₁').trans h₂').mono (by omega)

omit [Fintype J] [DecidableEq A] in
private theorem agree_setup (s : Data) (X Y : List Bool) (b : ℕ)
    (hx : s.x = X) (hy : s.y = Y) (hb : s.allow = cnt true b) :
    Agree (setupEmb P) (ClosestShortSetup.initial X Y b s.mask) (st P s) := by
  intro k
  cases k with
  | pos j => cases j with
    | source j => cases j <;> simp [setupEmb, setupKey, st, ClosestShortSetup.st,
        ClosestPositionMask.st, hx, hy, P.xy.symm]
    | scan j | bits j => cases j <;> rfl
    | _ => rfl
  | near j =>
    cases j <;> first | rfl | simp [setupEmb, setupKey, st, ClosestShortSetup.st,
        ClosestNeighborhoodMask.initial, ClosestNeighborhoodMask.st]
  | allowance => simp [setupEmb, setupKey, st, ClosestShortSetup.st, hb]
  | _ => rfl

/- The typed cutoff stage preserves its call inputs and stores the exact proved neighborhood. -/
theorem setup_run {n : ℕ} (x y : Equiv.Perm (Fin n)) (b : ℕ) (s : Data) (v : Bool)
    (hx : s.x = bitEncode (permWord x)) (hy : s.y = bitEncode (permWord y))
    (hb : s.allow = cnt true b) (hm : s.mask = []) :
    let ok := (disagreement x y).card ≤ 3 * b
    let L := (bitEncode (permWord x)).length + (bitEncode (permWord y)).length
    ∃ v', RunLe (prog P) (ClosestShortSetup.time L n b)
      ⟨some (.setup ClosestShortSetup.start), v, st P s⟩
      ⟨some (if ok then .ctxRows else .clean false), v',
        st P {s with mask := if ok then ClosestShortSetup.neighborhoodWord b x y else []}⟩ := by
  let ok := (disagreement x y).card ≤ 3 * b
  let m := if ok then ClosestShortSetup.neighborhoodWord b x y else []
  obtain ⟨v', hr⟩ := ClosestShortSetup.run_permWord x y b [] v
  simp only [List.append_nil] at hr
  have hin := agree_setup P s _ _ b hx hy hb
  rw [hm] at hin
  have hout := agree_setup P {s with mask := m} _ _ b hx hy hb
  have hf : Frame (setupEmb P) (st P s) (st P {s with mask := m}) := by
    intro k hk
    have hn : k ≠ maskKey := (hk (.near .output)).symm
    rw [← st_mask P s, update_of_ne hn]
  have ht := embed_to (M := prog P) (embeds_setup P) hr hin hout hf
  refine ⟨v', ?_⟩
  by_cases h : ok <;> simpa [m, ok, h, setupLabel] using ht

/- Context construction consumes the preserved rows and radius only after the scan is done. -/
def contexted (s : Data) : Data :=
  { s with rows := [], radius := [], rev := [], ctx := delimit s.rows ++ delimit s.radius }

/- Reconstruct the exact unchanged wire prefix once, before it is added to each child. -/
theorem context_run (s : Data) (v : Bool) (hr : s.rev = []) (hc : s.ctx = []) :
    ∃ v', RunLe (prog P) (3 * (s.rows.length + s.radius.length) + 5)
      ⟨some .ctxRows, v, st P s⟩
      ⟨some (.child ClosestShortChildrenWithContext.start), v', st P (contexted s)⟩ := by
  let a := (delimit s.rows).reverse
  let b := (delimit s.radius).reverse ++ a
  let s₁ := {s with rows := [], rev := a}
  let s₂ := {s with rows := [], radius := [], rev := b}
  have h₁ := StackFrames.emit_word (M := prog P) (a := rowKey) (b := K.ctxRev)
    (self := .ctxRows) (next := .ctxRadius) rfl (by simp) (st P s) v
  change RunLe (prog P) (s.rows.length + 1) _ ⟨some .ctxRadius, false,
    update (update (st P s) (parseKey P .rows) []) .ctxRev (a ++ s.rev)⟩ at h₁
  rw [st_put, st_rev, hr, List.append_nil] at h₁
  have h₁' : RunLe (prog P) (s.rows.length + 1) ⟨some .ctxRows, v, st P s⟩
      ⟨some .ctxRadius, false, st P s₁⟩ := h₁
  have h₂ := StackFrames.emit_word (M := prog P) (a := radiusKey P) (b := K.ctxRev)
    (self := .ctxRadius) (next := .ctxBack) rfl (by simp) (st P s₁) false
  have hrad : st P s₁ (radiusKey P) = s.radius := by
    simp [st, s₁, P.xd.symm, P.yd.symm]
  rw [hrad] at h₂
  change RunLe (prog P) (s.radius.length + 1) _ ⟨some .ctxBack, false,
    update (update (st P s₁) (parseKey P .radius) []) .ctxRev b⟩ at h₂
  rw [st_put, st_rev] at h₂
  have h₂' : RunLe (prog P) (s.radius.length + 1) ⟨some .ctxRadius, false, st P s₁⟩
      ⟨some .ctxBack, false, st P s₂⟩ := h₂
  obtain ⟨v', h₃⟩ := move_run (M := prog P) (a := K.ctxRev) (b := contextKey)
    (self := .ctxBack) (next := .child ClosestShortChildrenWithContext.start) rfl (by simp)
    (st P s₂) false
  change RunLe (prog P) (b.length + 1) _ ⟨some (.child ClosestShortChildrenWithContext.start),
    v', update (update (st P s₂) .ctxRev []) contextKey (b.reverse ++ s.ctx)⟩ at h₃
  rw [st_rev, st_ctx, hc, List.append_nil] at h₃
  have hb : b.reverse = delimit s.rows ++ delimit s.radius := by
    simp [b, a, List.reverse_append]
  rw [hb] at h₃
  refine ⟨v', ((h₁'.trans h₂').trans h₃).mono ?_⟩
  simp only [b, a, List.length_append, List.length_reverse, length_delimit]
  omega

omit [Fintype J] [DecidableEq A] in
private theorem agree_child (s : Data) (m W c : List Bool) (r : ℕ)
    (hi : s.input = cnt true r) (hx : s.x = W) (hm : s.mask = m) (hc : s.ctx = c) :
    Agree (childEmb P) (ClosestShortChildrenWithContext.initial m W c r s.out) (st P s) := by
  intro k
  cases k with
  | gen j => cases j with
    | move j => cases j with
      | source => simp [childEmb, childKey, st, hx, ClosestShortChildrenWithContext.st,
          ClosestShortChildren.st, ClosestShortMove.st]
      | slot j => cases j <;> rfl
      | _ => rfl
    | frame j => cases j with
      | budget => simp [childEmb, childKey, st, hi, ClosestShortChildrenWithContext.st,
          ClosestShortChildren.st, ClosestChildFrame.st]
      | _ => rfl
    | mask => simp [childEmb, childKey, st, hm, ClosestShortChildrenWithContext.st,
        ClosestShortChildren.st]
    | _ => rfl
  | pre j => cases j with
    | context => simp [childEmb, childKey, st, hc, ClosestShortChildrenWithContext.st,
        ClosestPrefixFrames.st]
    | output => simp [childEmb, childKey, st, ClosestShortChildrenWithContext.st,
        ClosestPrefixFrames.st]
    | _ => rfl

/- Generate and outer-frame all children using the preserved candidate, mask, context and fuel. -/
theorem generate_run (s : Data) (m : List Bool) (row : List ℕ) (c : List Bool) (r : ℕ) (v : Bool)
    (hl : m.length = row.length) (hi : s.input = cnt true r) (hx : s.x = bitEncode row)
    (hm : s.mask = m) (hc : s.ctx = c) (ho : s.out = []) :
    let out := DepthFirst.frames (ClosestShortChildrenWithContext.contextualChildren row m c r)
    ∃ v', RunLe (prog P) (ClosestShortChildrenWithContext.bound
      (bitEncode row).length m.length r c.length)
      ⟨some (.child ClosestShortChildrenWithContext.start), v, st P s⟩
      ⟨some (.clean true), v', st P {s with out := out}⟩ := by
  let out := DepthFirst.frames (ClosestShortChildrenWithContext.contextualChildren row m c r)
  obtain ⟨v', hr⟩ := ClosestShortChildrenWithContext.run m row c r [] v hl
  simp only [List.append_nil] at hr
  have h₁ := agree_child P s m (bitEncode row) c r hi hx hm hc
  rw [ho] at h₁
  have h₂ := agree_child P {s with out := out} m (bitEncode row) c r hi hx hm hc
  have hf : Frame (childEmb P) (st P s) (st P {s with out := out}) := by
    intro k hk
    have hn : k ≠ output := (hk ClosestShortChildrenWithContext.outputStack).symm
    rw [← st_out P s, update_of_ne hn]
  exact ⟨v', embed_to (M := prog P) (embeds_child P) hr h₁ h₂ hf⟩

/- The fixed context's encoded size. -/
def contextSize (R d : ℕ) : ℕ := 2 * R + 2 * d + 2

/- The entire child word has at most three frames per start, each of the displayed size. -/
def childCap (W R n d r : ℕ) : ℕ := 3 * n * (4 * W + 2 * r + 3 + 2 * contextSize R d)

/- The emitted word fits the per-start cap, with the context charged in every child frame. -/
theorem generated_length (m : List Bool) (row : List ℕ) (rows : List (List ℕ)) (d r : ℕ) :
    (DepthFirst.frames (ClosestShortChildrenWithContext.contextualChildren row m
      (outerContext rows d) r)).length ≤
        childCap (bitEncode row).length (bitEncode rows).length m.length d r := by
  let W := (bitEncode row).length
  let R := (bitEncode rows).length
  let xs := ClosestShortChildren.children row m r
  let c := outerContext rows d
  have hn : xs.length ≤ 3 * m.length := by
    simpa only [xs, ClosestShortChildren.children, List.length_map] using
      ClosestShortChildren.rowsFrom_length_le row 0 m
  have hbase : (DepthFirst.frames xs).length ≤ 3 * m.length * (4 * W + 2 * r + 3) :=
    ClosestShortChildren.framed_length_le row 0 m r
  have hc : c.length = contextSize R d := outerContext_length rows d
  change (DepthFirst.frames (xs.map (c ++ ·))).length ≤ _
  rw [ClosestPrefixFrames.prefixed_length, hc]
  calc
    _ ≤ 3 * m.length * (4 * W + 2 * r + 3) + 2 * contextSize R d * (3 * m.length) :=
      Nat.add_le_add hbase (Nat.mul_le_mul_left _ hn)
    _ = _ := by unfold childCap; dsimp only [W, R]; ring

/- Upper bound on all populated boundary tapes before cleanup. -/
def massCap (W R n d r : ℕ) : ℕ :=
  R + 2 * W + 2 * d + 2 * r + n + contextSize R d + childCap W R n d r + 2

/- The polynomial local overhead, separate from the exact charged inner visits. -/
def overhead (W R n d r : ℕ) : ℕ :=
  (2 * (R + d + W) + 6) + (7 * R + 3) + (2 * r + 2 * d + 5) +
    ClosestShortSetup.time (2 * W) n (d + r) + (3 * (R + d) + 5) +
    ClosestShortChildrenWithContext.bound W n r (contextSize R d) + (massCap W R n d r + 1)

/- A smaller residual allowance cannot increase the uniform polynomial overhead. -/
theorem overhead_mono (W R n d : ℕ) {r s : ℕ} (h : r ≤ s) :
    overhead W R n d r ≤ overhead W R n d s := by
  unfold overhead ClosestShortSetup.time ClosestShortChildrenWithContext.bound massCap childCap
    ClosestShortChildren.bound ClosestShortChildren.positionCost ClosestShortChildren.oneCost
  gcongr

/- The DFS interface exposes only the node input, the framed child output, and three exits. -/
noncomputable def component : DepthFirst.Component (K J) (Lab A) where
  prog := prog P
  input := .input
  output := output
  start := start
  yes := .yes
  skip := .skip
  children := .children
  yes_ne_skip := by simp
  yes_ne_children := by simp
  skip_ne_children := by simp
  halt_yes := rfl
  halt_skip := rfl
  halt_children := rfl
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

end Cslib.Complexity.ClosestShortOuter
