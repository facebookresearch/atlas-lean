/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyEnumWire
public import Mathlib.Tactic.DeriveFintype
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames

@[expose] public section

/-! # The lazy enumerator and its timed complete-leaf interface -/

namespace Cslib.Complexity.ClosestLazyEnum

open Cslib.Complexity.Internal
open Turing Function Computability MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools PermutationConsensus.ClosestSearch

set_option autoImplicit false

/- Immutable fields are processed in this exact wire order. -/
inductive Field | marker | unary | labels | leafCtx
  deriving DecidableEq

instance : Fintype Field :=
  Fintype.ofList [.marker, .unary, .labels, .leafCtx] (by intro k; cases k <;> decide)

/- The three degree/row inputs and opaque environment used by complete leaves. -/
inductive Port | marker | unary | leafCtx | slots
  deriving DecidableEq

instance : Fintype Port :=
  Fintype.ofList [.marker, .unary, .leafCtx, .slots] (by intro k; cases k <;> decide)

/- The exact raw contents of each complete-leaf port. -/
def portWord (k : ℕ) (ctx : List Bool) (row : List ℕ) : Port → List Bool
  | .marker => encodeNat k
  | .unary => cnt true k
  | .leafCtx => ctx
  | .slots => bitEncode row

/- A callable real finite-state subroutine for complete leaves. The port embedding is injective;
all other tapes are clear on both outcomes. Only inputs in `domain` need to be supported. -/
structure CompleteLeaf (J A : Type) [DecidableEq J] where
  /- The four physical input ports. -/
  port : Port ↪ J
  /- Entry control. -/
  start : A
  /- Distinct halted returns, one per result. -/
  exit : Bool ↪ A
  /- Initial local Boolean. -/
  initial : Bool
  /- The real transition program. -/
  prog : A → TM2.Stmt (fun _ : J => Bool) A Bool
  /- Exit labels are redirectable. -/
  halt_exit : ∀ b, prog (exit b) = .halt
  /- Scope of the leaf correctness theorem. -/
  domain : ℕ → List Bool → List ℕ → Prop
  /- Exact leaf classification. -/
  verdict : ℕ → List Bool → List ℕ → Bool
  /- Local time envelope. -/
  cost : ℕ → List Bool → List ℕ → ℕ
  /- Complete local layout, including empty scratch. -/
  layout : ℕ → List Bool → List ℕ → J → List Bool
  /- A populated port has precisely its declared word. -/
  at_port : ∀ k ctx row p, layout k ctx row (port p) = portWord k ctx row p
  /- There is no preexisting content outside the named input ports. -/
  off_port : ∀ k ctx row j, (∀ p, port p ≠ j) → layout k ctx row j = []
  /- On its domain the real machine returns the exact verdict and restores the layout. -/
  runs : ∀ k ctx row, domain k ctx row → ∃ v,
    RunLe prog (cost k ctx row) ⟨some start, initial, layout k ctx row⟩
      ⟨some (exit (verdict k ctx row)), v, layout k ctx row⟩

/- Parsed immutable fields, shared generator workspace, and the leaf's private tapes. -/
inductive K (J : Type) | field (f : Field) | row | pending | splitTmp | copyTmp | toFrame | rev
  | gen (g : AssignmentChildren.K) | leaf (j : J)
  deriving DecidableEq, Fintype

/- Parse the fields, dispatch on unary fuel, and clean the workspace before returning. -/
inductive Lab (A : Type) | parse (p : Option Field) (l : PairSplit.Lab) | dispatch
  | copy (f : Field) | back (f : Field) | emit (f : Field) | flush
  | gen (l : AssignmentChildren.Lab) | leaf (l : A) | clean (expands : Bool)
  | yes | skip | children
  deriving DecidableEq, Fintype

variable {J A : Type} [DecidableEq J] (P : CompleteLeaf J A)

/- First node parser label. -/
abbrev start : Lab A := .parse (some .marker) .read
/- Output to the host, containing outer frames. -/
abbrev output : K J := .gen AssignmentChildren.outputStack
/- The raw node input tape becomes the residual unary budget. -/
abbrev input : K J := .pending

def parseKey : Option Field → K J
  | none => .row
  | some f => .field f

def parseExit : Option Field → Lab A
  | some .marker => .parse (some .unary) .read
  | some .unary => .parse (some .labels) .read
  | some .labels => .parse (some .leafCtx) .read
  | some .leafCtx => .parse none .read
  | none => .dispatch

def parseKeys (p : Option Field) : SplitKeys (K J) :=
  ⟨input, parseKey p, .splitTmp, by cases p <;> simp [parseKey], by simp,
    by cases p <;> simp [parseKey]⟩

def parseLabel (p : Option Field) : PairSplit.Lab → Lab A
  | .good => parseExit p
  | .bad => .clean false
  | l => .parse p l

def afterEmit : Field → Lab A
  | .marker => .copy .unary
  | .unary => .copy .labels
  | .labels => .copy .leafCtx
  | .leafCtx => .flush

def genKey (k : AssignmentChildren.K) : K J :=
  if k = AssignmentChildren.rowStack then .row
  else if k = .marker then .field .marker
  else if k = .labels then .field .labels
  else if k = AssignmentChildren.budgetStack then input
  else .gen k

def genEmb : SEmb (fun _ : AssignmentChildren.K => Bool) (fun _ : K J => Bool) where
  e := genKey
  inj a b h := by
    by_cases a₁ : a = AssignmentChildren.rowStack <;>
      by_cases b₁ : b = AssignmentChildren.rowStack <;>
      by_cases a₂ : a = .marker <;> by_cases b₂ : b = .marker <;>
      by_cases a₃ : a = .labels <;> by_cases b₃ : b = .labels <;>
      by_cases a₄ : a = AssignmentChildren.budgetStack <;>
      by_cases b₄ : b = AssignmentChildren.budgetStack <;> simp_all [genKey]
  ι _ := Equiv.refl Bool

def genLabel : AssignmentChildren.Lab → Lab A
  | .done => .clean true
  | .bad => .clean false
  | l => .gen l

def portKey : Port → K J
  | .marker => .field .marker
  | .unary => .field .unary
  | .leafCtx => .field .leafCtx
  | .slots => .row

def leafKey (j : J) : K J :=
  if j = P.port .marker then .field .marker
  else if j = P.port .unary then .field .unary
  else if j = P.port .leafCtx then .field .leafCtx
  else if j = P.port .slots then .row else .leaf j

private theorem leafKey_port (p : Port) : leafKey P (P.port p) = portKey p := by
  cases p <;> simp [leafKey, portKey, P.port.injective.eq_iff]

def leafEmb : SEmb (fun _ : J => Bool) (fun _ : K J => Bool) where
  e := leafKey P
  inj a b h := by
    by_cases ha : ∃ p, P.port p = a
    · obtain ⟨p, rfl⟩ := ha
      rw [leafKey_port] at h
      by_cases hb : ∃ q, P.port q = b
      · obtain ⟨q, rfl⟩ := hb
        rw [leafKey_port] at h
        cases p <;> cases q <;> simp_all [portKey]
      · have hn (q : Port) : b ≠ P.port q := fun he => hb ⟨q, he.symm⟩
        cases p <;> simp [leafKey, portKey, hn] at h
    · have hn (q : Port) : a ≠ P.port q := fun he => ha ⟨q, he.symm⟩
      by_cases hb : ∃ q, P.port q = b
      · obtain ⟨q, rfl⟩ := hb
        rw [leafKey_port] at h
        cases q <;> simp [leafKey, portKey, hn] at h
      · have hm (q : Port) : b ≠ P.port q := fun he => hb ⟨q, he.symm⟩
        simpa [leafKey, hn, hm] using h
  ι _ := Equiv.refl Bool

variable [Fintype J] [DecidableEq A]

def leafLabel (l : A) : Lab A :=
  if l = P.exit true then .yes else if l = P.exit false then .clean false else .leaf l

omit [Fintype J] in
private theorem leafLabel_exit (b : Bool) :
    leafLabel P (P.exit b) = if b then .yes else .clean false := by
  cases b <;> simp [leafLabel, P.exit.injective.eq_iff]

/- The cleanup list contains every tape except the child output on expansion. -/
noncomputable def cleanKeys (expands : Bool) : List (K J) :=
  (if expands then Finset.univ.erase output else Finset.univ).toList

/- The concrete control never runs a leaf on positive fuel and never expands a zero-fuel node. -/
noncomputable def prog : Lab A → TM2.Stmt (fun _ : K J => Bool) (Lab A) Bool
  | .parse p l => mapS (parseKeys p).emb (parseLabel p) (PairSplit.prog l)
  | .dispatch => .peek input (fun _ o => o.isSome) <| .branch id
      (.pop input (fun _ _ => false) (.goto fun _ => .copy .marker))
      (.load (fun _ => P.initial) (.goto fun _ => leafLabel P P.start))
  | .copy f => moveB (.field f) .copyTmp some id (.copy f) (.back f)
  | .back f => splitB .copyTmp (.field f) .toFrame some id id (.back f) (.emit f)
  | .emit f => emitFrame .toFrame .rev some id (.emit f) (afterEmit f)
  | .flush => moveB .rev (.gen AssignmentChildren.contextStack) some id .flush
      (.gen AssignmentChildren.start)
  | .gen l => mapS genEmb genLabel (AssignmentChildren.prog l)
  | .leaf l => mapS (leafEmb P) (leafLabel P) (P.prog l)
  | .clean b => cleanS (cleanKeys b) (.clean b) (if b then .children else .skip)
  | .yes | .skip | .children => .halt

private theorem embeds_parse (p : Option Field) :
    Embeds (parseKeys p).emb (parseLabel p) PairSplit.prog (prog P) := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_gen : Embeds genEmb genLabel AssignmentChildren.prog (prog P) := by
  intro l
  cases l with
  | done | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_leaf : Embeds (leafEmb P) (leafLabel P) P.prog (prog P) := by
  intro l
  by_cases ht : l = P.exit true
  · exact Or.inr (ht ▸ P.halt_exit true)
  by_cases hf : l = P.exit false
  · exact Or.inr (hf ▸ P.halt_exit false)
  exact Or.inl (by simp [leafLabel, ht, hf, prog])

/- Local boundary data. Private component workspaces are empty at these boundaries. -/
structure Data where
  fields : Field → List Bool := fun _ => []
  row : List Bool := []
  pending : List Bool := []
  temp : List Bool := []
  rev : List Bool := []
  ctx : List Bool := []
  out : List Bool := []

/- Total physical layout at boundary labels. -/
def st (s : Data) : K J → List Bool
  | .field f => s.fields f
  | .row => s.row
  | .pending => s.pending
  | .toFrame => s.temp
  | .rev => s.rev
  | .gen j => if j = AssignmentChildren.contextStack then s.ctx
    else if j = AssignmentChildren.outputStack then s.out else []
  | _ => []

omit [Fintype J] [DecidableEq A] in
private theorem st_pending (s : Data) (x : List Bool) :
    update (st (J := J) s) input x = st {s with pending := x} := by
  funext k
  cases k <;> simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_field (s : Data) (f : Field) (x : List Bool) :
    update (st (J := J) s) (.field f) x = st {s with fields := update s.fields f x} := by
  funext k
  cases k with
  | field j => by_cases h : j = f <;> simp [st, h]
  | _ => simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_row (s : Data) (x : List Bool) :
    update (st (J := J) s) .row x = st {s with row := x} := by
  funext k
  cases k <;> simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_temp (s : Data) (x : List Bool) :
    update (st (J := J) s) .toFrame x = st {s with temp := x} := by
  funext k
  cases k <;> simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_rev (s : Data) (x : List Bool) :
    update (st (J := J) s) .rev x = st {s with rev := x} := by
  funext k
  cases k <;> simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_ctx (s : Data) (x : List Bool) :
    update (st (J := J) s) (.gen AssignmentChildren.contextStack) x = st {s with ctx := x} := by
  funext k
  cases k with
  | gen k => by_cases h : k = AssignmentChildren.contextStack <;> simp [st, h]
  | _ => simp [st]

omit [Fintype J] [DecidableEq A] in
private theorem st_out (s : Data) (x : List Bool) :
    update (st (J := J) s) output x = st {s with out := x} := by
  funext k
  cases k with
  | gen k =>
    by_cases h : k = AssignmentChildren.outputStack
    · subst k; rfl
    · simp [st, h]
  | _ => simp [st]

/- The unframed immutable fields in parser and reconstruction order. -/
def fieldWords (k : ℕ) (ctx : List Bool) : Field → List Bool
  | .marker => encodeNat k
  | .unary => cnt true k
  | .labels => bitEncode (List.range k)
  | .leafCtx => ctx

/- The exact decoded boundary of a canonical node. -/
def parsed (k fuel : ℕ) (ctx : List Bool) (row : List ℕ) : Data :=
  { fields := fieldWords k ctx, row := bitEncode row, pending := cnt true fuel }

def put (s : Data) (p : Option Field) (x : List Bool) : Data :=
  match p with
  | none => {s with row := x}
  | some f => {s with fields := update s.fields f x}

omit [Fintype J] [DecidableEq A] in
private theorem st_put (s : Data) (p : Option Field) (x : List Bool) :
    update (st (J := J) s) (parseKey p) x = st (put s p x) := by
  cases p with
  | none => exact st_row s x
  | some f => exact st_field s f x

private theorem parse_one (s : Data) (p : Option Field) (x r : List Bool) (v : Bool)
    (hs : s.pending = delimit x ++ r) (he : st (J := J) s (parseKey p) = []) :
    ∃ v', RunLe (prog P) (2 * x.length + 2) ⟨some (.parse p .read), v, st s⟩
      ⟨some (parseExit p), v', st (put {s with pending := r} p x)⟩ := by
  obtain ⟨v', hr⟩ := split_run (parseKeys p) (parseLabel p) (embeds_parse P p)
    x r (st s) v hs rfl
  change RunLe (prog P) _ _ ⟨some (parseExit p), v',
    update (update (st s) input r) (parseKey p) (x ++ st s (parseKey p))⟩ at hr
  rw [st_pending, he, List.append_nil, st_put] at hr
  exact ⟨v', hr⟩

/- The wire machine parses five complete frames without interpreting any Nat value or leaf data. -/
theorem parse_run {k : ℕ} (ctx : List Bool) (a : PatternNode k k) :
    ∃ v, RunLe (prog P) (2 * (wire ctx a).length + 10)
      ⟨some start, false, st {pending := wire ctx a}⟩
      ⟨some .dispatch, v, st (parsed k a.1 ctx (packedSlots a.2))⟩ := by
  let M := encodeNat k
  let U := cnt true k
  let V := bitEncode (List.range k)
  let W := bitEncode (packedSlots a.2)
  let r₀ := cnt true a.1
  let r₁ := delimit W ++ r₀
  let r₂ := delimit ctx ++ r₁
  let r₃ := delimit V ++ r₂
  let r₄ := delimit U ++ r₃
  let r₅ := delimit M ++ r₄
  have he : wire ctx a = r₅ := by
    simp [wire, context, r₅, r₄, r₃, r₂, r₁, r₀, M, U, V, W, List.append_assoc]
  let s : Data := {pending := r₅}
  let s₁ := put {s with pending := r₄} (some .marker) M
  let s₂ := put {s₁ with pending := r₃} (some .unary) U
  let s₃ := put {s₂ with pending := r₂} (some .labels) V
  let s₄ := put {s₃ with pending := r₁} (some .leafCtx) ctx
  obtain ⟨v₁, h₁⟩ := parse_one P s (some .marker) M r₄ false rfl rfl
  obtain ⟨v₂, h₂⟩ := parse_one P s₁ (some .unary) U r₃ v₁ rfl rfl
  obtain ⟨v₃, h₃⟩ := parse_one P s₂ (some .labels) V r₂ v₂ rfl rfl
  obtain ⟨v₄, h₄⟩ := parse_one P s₃ (some .leafCtx) ctx r₁ v₃ rfl rfl
  obtain ⟨v₅, h₅⟩ := parse_one P s₄ none W r₀ v₄ rfl rfl
  have hs : put {s₄ with pending := r₀} none W = parsed k a.1 ctx (packedSlots a.2) := by
    unfold put parsed
    change ({ fields := s₄.fields, row := W, pending := r₀ } : Data) = _
    congr 1
    funext f
    cases f <;> rfl
  rw [hs] at h₅
  rw [he]
  refine ⟨v₅, ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).mono ?_⟩
  simp only [r₅, r₄, r₃, r₂, r₁, List.length_append, length_delimit]
  omega

/- The finish phases can charge cleanup by the total boundary tape length. -/
def Data.mass (s : Data) : ℕ := s.pending.length + s.row.length + s.temp.length + s.rev.length +
  s.ctx.length + s.out.length + (s.fields .marker).length + (s.fields .unary).length +
  (s.fields .labels).length + (s.fields .leafCtx).length

omit [DecidableEq J] [Fintype J] in
private theorem stack_le (s : Data) (k : K J) : (st s k).length ≤ s.mass := by
  cases k with
  | field f => cases f <;> simp only [st, Data.mass] <;> omega
  | gen j =>
    simp only [st, Data.mass]
    split_ifs <;> (try simp only [List.length_nil]) <;> omega
  | _ => simp only [st, Data.mass, List.length_nil]; omega

/- Clean skip clears every tape. Expansion retains exactly the output word. -/
theorem cleanup (s : Data) (b v : Bool) :
    RunLe (prog P) (s.mass + 1) ⟨some (.clean b), v, st s⟩
      ⟨some (if b then .children else .skip), false,
        if b then update (fun _ => []) output s.out else fun _ => []⟩ := by
  have hnd : (cleanKeys (J := J) b).Nodup := Finset.nodup_toList _
  have hr := MetaMathlibExt.TM2Program.clean_run (M := prog P) (ks := cleanKeys b)
    (self := .clean b) (next := if b then .children else .skip) rfl hnd s.mass v
    (st s) (fun k _ => stack_le s k)
  have he : (fun k : K J => if k ∈ cleanKeys b then [] else st s k) =
      if b then update (fun _ => []) output s.out else fun _ => [] := by
    funext k
    cases b with
    | false => simp [cleanKeys]
    | true =>
      by_cases hk : k = output
      · subst k; simp [cleanKeys, st, output]
      · simp [cleanKeys, hk]
  exact he ▸ hr

omit [Fintype J] in
/- Boundary initialization has only the node's input tape populated. -/
theorem initial_eq (x : List Bool) :
    st (J := J) {pending := x} = update (fun _ => []) input x := by
  funext k
  cases k with
  | gen j => simp [st]
  | _ => rfl

/- Zero fuel calls the leaf exactly once. The imported leaf restores the precise layout. -/
theorem leaf_run (k : ℕ) (ctx : List Bool) (row : List ℕ) (v : Bool)
    (h : P.domain k ctx row) :
    ∃ v', RunLe (prog P) (1 + P.cost k ctx row)
      ⟨some .dispatch, v, st (parsed k 0 ctx row)⟩
      ⟨some (if P.verdict k ctx row then .yes else .clean false), v', st (parsed k 0 ctx row)⟩ := by
  let s := st (J := J) (parsed k 0 ctx row)
  have first : RunLe (prog P) 1 ⟨some .dispatch, v, s⟩
      ⟨some (leafLabel P P.start), P.initial, s⟩ := (Run.single rfl).le le_rfl
  obtain ⟨v', hr⟩ := P.runs k ctx row h
  have ha : Agree (leafEmb P) (P.layout k ctx row) s := by
    intro j
    change s (leafKey P j) = ((P.layout k ctx row) j).map id
    rw [List.map_id]
    by_cases hj : ∃ p, P.port p = j
    · obtain ⟨p, rfl⟩ := hj
      rw [P.at_port, leafKey_port]
      cases p <;> rfl
    · have hn (p : Port) : j ≠ P.port p := fun he => hj ⟨p, he.symm⟩
      rw [P.off_port _ _ _ _ (fun p => (hn p).symm)]
      simp [leafKey, hn, s, st]
  have hc := embed_to (M := prog P) (embeds_leaf P) hr ha ha (.refl _)
  rw [leafLabel_exit] at hc
  exact ⟨v', first.trans hc⟩

private theorem frame_field (s : Data) (f : Field) (v : Bool) (h : s.temp = []) :
    RunLe (prog P) (3 * (s.fields f).length + 3) ⟨some (.copy f), v, st s⟩
      ⟨some (afterEmit f), false, st {s with rev := (delimit (s.fields f)).reverse ++ s.rev}⟩ := by
  let x := s.fields f
  have h₁ := copy_run (M := prog P) (a := K.field f) (b := K.toFrame) (t := K.copyTmp)
    (first := .copy f) (second := .back f) (next := .emit f) rfl rfl
    (by simp) (by simp) (by simp) (st s) v rfl
  change RunLe (prog P) (2 * x.length + 2) _
    ⟨some (.emit f), false, update (st s) .toFrame (x ++ s.temp)⟩ at h₁
  rw [st_temp, h, List.append_nil] at h₁
  let t := {s with temp := x}
  have h₂ := StackFrames.emit_word (M := prog P) (a := K.toFrame) (b := K.rev)
    (self := .emit f) (next := afterEmit f) rfl (by simp) (st t) false
  change RunLe (prog P) (x.length + 1) _
    ⟨some (afterEmit f), false, update (update (st t) .toFrame []) .rev
      ((delimit x).reverse ++ s.rev)⟩ at h₂
  rw [st_temp, st_rev] at h₂
  have h₂' : RunLe (prog P) (x.length + 1) ⟨some (.emit f), false, st t⟩
      ⟨some (afterEmit f), false, st {s with rev := (delimit x).reverse ++ s.rev}⟩ := by
    cases s
    simp only at h h₂ ⊢
    rw [h]
    exact h₂
  exact (h₁.trans h₂').mono (by dsimp only [x]; omega)

/- Drop one fuel symbol and rebuild the immutable prefix while retaining the parsed fields. -/
theorem setup_expand (k f : ℕ) (c : List Bool) (row : List ℕ) (v : Bool) :
    ∃ v', RunLe (prog P) (4 * (context k c).length + 14)
      ⟨some .dispatch, v, st (parsed k (f + 1) c row)⟩
      ⟨some (.gen AssignmentChildren.start), v',
        st {parsed k f c row with ctx := context k c}⟩ := by
  let s := parsed k f c row
  let t₁ := {s with rev := (delimit (s.fields .marker)).reverse}
  let t₂ := {s with rev := (delimit (s.fields .unary)).reverse ++ t₁.rev}
  let t₃ := {s with rev := (delimit (s.fields .labels)).reverse ++ t₂.rev}
  let t₄ := {s with rev := (delimit (s.fields .leafCtx)).reverse ++ t₃.rev}
  have jump : RunLe (prog P) 1 ⟨some .dispatch, v, st (parsed k (f + 1) c row)⟩
      ⟨some (.copy .marker), false, st s⟩ := by
    apply (Run.single ?_).le le_rfl
    exact congrArg (fun w => (⟨some (.copy .marker), false, w⟩ : TM2.Cfg _ (Lab A) Bool))
      (st_pending (J := J) (parsed k (f + 1) c row) (cnt true f))
  have h₁ := frame_field P s .marker false rfl
  simp only [show s.rev = [] from rfl, List.append_nil] at h₁
  have h₂ := frame_field P t₁ .unary false rfl
  have h₃ := frame_field P t₂ .labels false rfl
  have h₄ := frame_field P t₃ .leafCtx false rfl
  obtain ⟨v', h₅⟩ := move_run (M := prog P) (a := K.rev)
    (b := K.gen AssignmentChildren.contextStack) (self := .flush)
    (next := .gen AssignmentChildren.start) rfl (by simp) (st t₄) false
  have hr : t₄.rev = (context k c).reverse := by
    simp [t₄, t₃, t₂, t₁, s, parsed, fieldWords, context, List.reverse_append, List.append_assoc]
  change RunLe (prog P) (t₄.rev.length + 1) _ ⟨some (.gen AssignmentChildren.start), v',
    update (update (st t₄) .rev []) (.gen AssignmentChildren.contextStack)
      (t₄.rev.reverse ++ [])⟩ at h₅
  rw [st_rev, st_ctx, hr, List.length_reverse, List.reverse_reverse, List.append_nil] at h₅
  refine ⟨v', ?_⟩
  have h := ((((jump.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅
  apply h.mono
  change 1 + (3 * (encodeNat k).length + 3) + (3 * (cnt true k).length + 3) +
    (3 * (bitEncode (List.range k)).length + 3) + (3 * c.length + 3) +
    ((context k c).length + 1) ≤ _
  simp only [context, List.length_append, length_delimit]
  omega

omit [DecidableEq J] [Fintype J] in
private theorem agree_gen (k f : ℕ) (c : List Bool) (row : List ℕ) (o : List Bool) :
    Agree genEmb (AssignmentChildren.initial
      ⟨bitEncode row, bitEncode (List.range k), bitEncode k, context k c, f⟩ o)
      (st (J := J) {parsed k f c row with ctx := context k c, out := o}) := by
  intro j
  cases j with
  | rep j => cases j <;> first | rfl | simp [genEmb, genKey, st, parsed, AssignmentChildren.st,
      CanonicalIndexedReplace.st]
  | frame j => cases j <;> first | rfl | simp [genEmb, genKey, st, parsed, AssignmentChildren.st,
      ClosestChildFrame.st]
  | pref j =>
    cases j <;> first | rfl | simp [genEmb, genKey, st, AssignmentChildren.st,
      ClosestPrefixFrames.st]
  | cmp j => cases j <;> rfl
  | labels => simp [genEmb, genKey, st, parsed, fieldWords, AssignmentChildren.st]
  | marker => simp [genEmb, genKey, st, parsed, fieldWords, AssignmentChildren.st]
  | _ => rfl

/- Exact generator input after local prefix preparation. -/
def generatorInput {k : ℕ} (c : List Bool) (p : Partial k k) (f : ℕ) : AssignmentChildren.Input :=
  ⟨bitEncode (packedSlots p), bitEncode (List.range k), bitEncode k, context k c, f⟩

/- A positive-fuel node's actual generator emits literally the ordered typed successors. -/
theorem generate {k : ℕ} (c : List Bool) (p : Partial k k) (f : ℕ) (v : Bool) :
    let s := {parsed k f c (packedSlots p) with ctx := context k c}
    let cs := (enumChoices p).map fun z => (f, update p z.1 (some z.2))
    let o := DepthFirst.frames (cs.map (wire c))
    ∃ v', RunLe (prog P) (AssignmentChildren.clock
      (AssignmentChildren.wireSize (generatorInput c p f)) k k)
      ⟨some (.gen AssignmentChildren.start), v, st s⟩
      ⟨some (.clean true), v', st {s with out := o}⟩ := by
  let s := {parsed k f c (packedSlots p) with ctx := context k c}
  let cs : List (PatternNode k k) := (enumChoices p).map fun z => (f, update p z.1 (some z.2))
  let o := DepthFirst.frames (cs.map (wire c))
  obtain ⟨v', hr⟩ := AssignmentChildren.run (packedSlots p) (List.range k) k f (context k c) [] v
  simp only [packedSlots_length, List.length_range, List.append_nil, children_eq] at hr
  have hf : Frame genEmb (st (J := J) s) (st {s with out := o}) := by
    intro j hj
    have hd : j ≠ output := (hj AssignmentChildren.outputStack).symm
    rw [← st_out, update_of_ne hd]
  exact ⟨v', embed_to (M := prog P) (embeds_gen P) hr
    (agree_gen k f c (packedSlots p) []) (agree_gen k f c (packedSlots p) o) hf⟩

/- A genuine finite DFS local component, independent of the input degree and context. -/
noncomputable def component : DepthFirst.Component (K J) (Lab A) where
  prog := prog P
  input := input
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

end Cslib.Complexity.ClosestLazyEnum
