/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.UnaryBoundCheck
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeDistance
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Exact cycle shape of a complete block pattern -/

namespace Cslib.Complexity.PermutationPatternShape

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Equiv Equiv.Perm Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)
open Cslib.Complexity.PolynomialEncoding
open PermutationSuccessorSeed

/- A permutation is transitive on the whole alphabet iff its move count is at least
`k-1`. The empty alphabet satisfies the condition vacuously. -/
theorem fullCycle_iff_threshold {k : ℕ} (p : Perm (Fin k)) :
    p.IsCycleOn Set.univ ↔ k ≤ 1 + moveCount p := by
  classical
  let Q := Quotient (SameCycle.setoid p)
  let inst : Fintype Q := Fintype.ofFinite Q
  have hCard : cycleQuotientCount p = Fintype.card Q := Nat.card_eq_fintype_card
  have hSub : p.IsCycleOn Set.univ ↔ Subsingleton Q := by
    constructor
    · intro h
      constructor
      intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro u v
      exact Quotient.sound (h.2 (Set.mem_univ u) (Set.mem_univ v))
    · intro h
      let inst : Subsingleton Q := h
      refine ⟨Set.bijOn_univ.mpr p.bijective, ?_⟩
      intro x _ y _
      exact Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid p) x)
        (Quotient.mk (SameCycle.setoid p) y))
  rw [hSub, ← Fintype.card_le_one_iff_subsingleton, ← hCard]
  have hLe := cycleQuotientCount_le_card p
  rw [Fintype.card_fin] at hLe
  change cycleQuotientCount p ≤ 1 ↔ k ≤ 1 + (Fintype.card (Fin k) - cycleQuotientCount p)
  rw [Fintype.card_fin]
  omega

/- Swap patterns have no extra shape condition; block patterns require a full cycle after
left multiplication by the standard finite rotation. -/
noncomputable def shapeCheck {k : ℕ} (block : Bool) (a : Perm (Fin k)) : Bool :=
  if block then decide (k ≤ 1 + moveCount (finRotate k * a)) else true

/- The block-mode Boolean is exactly the full-cycle property, including degree zero. -/
theorem shapeCheck_block {k : ℕ} (a : Perm (Fin k)) :
    shapeCheck true a = true ↔ (finRotate k * a).IsCycleOn Set.univ := by
  simp [shapeCheck, fullCycle_iff_threshold]

namespace Wiring

/- A homogeneous stack embedding defined by an injective renaming. -/
def base {A H : Type} (e : A → H) (h : Injective e) :
    SEmb (fun _ : A => Bool) (fun _ : H => Bool) :=
  ⟨e, h, fun _ => Equiv.refl Bool⟩

/- Redirect one logical stack to a fresh physical stack. -/
def rekey {A H : Type} [DecidableEq A]
    (E : SEmb (fun _ : A => Bool) (fun _ : H => Bool)) (a : A) (k : H)
    (fresh : ∀ j, E.e j ≠ k) : SEmb (fun _ : A => Bool) (fun _ : H => Bool) where
  e j := if j = a then k else E.e j
  inj x y h := by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · have he : k = E.e y := by simpa [hx, hy] using h
      exact (fresh y he.symm).elim
    · have he : E.e x = k := by simpa [hx, hy] using h
      exact (fresh x he).elim
    · exact E.inj (by simpa [hx, hy] using h)
  ι _ := Equiv.refl Bool

/- A fresh stack stays fresh after redirecting to another stack. -/
theorem apart {A H : Type} [DecidableEq A]
    {E : SEmb (fun _ : A => Bool) (fun _ : H => Bool)} {a : A} {k j : H}
    {h : ∀ t, E.e t ≠ k} (other : ∀ t, E.e t ≠ j) (hne : k ≠ j) :
    ∀ t, (rekey E a k h).e t ≠ j := by
  intro t
  by_cases ht : t = a <;> simp [rekey, ht, other, hne]

/- The all-blank comparator workspace is independent of its stack index. -/
theorem keep_blank (j : Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.K) :
    Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] j = [] := by
  cases j with
  | temp => rfl
  | word s | work s => cases s <;> rfl

end Wiring

open Wiring

/- Preserved input and the three shared intermediate words. -/
inductive Wire | row | degree | rotation | product | tally
  deriving DecidableEq

instance : Fintype Wire := Fintype.ofList [.row, .degree, .rotation, .product, .tally]
  (by intro j; cases j <;> decide)

/- Each embedded component has its own private stacks. -/
inductive K | wire (j : Wire) | rot (j : Rotation.K) | comp (j : PermutationTableCompose.K)
  | count (j : PermutationMoveCount.K) | cmp (j : UnaryBoundCheck.K)
  deriving DecidableEq, Fintype

/- Run the pipeline only when the degree is nonempty. -/
inductive Lab | start | rot (l : Rotation.Lab) | comp (l : PermutationTableCompose.Lab)
  | count (l : PermutationMoveCount.Lab) | bump | cmp (l : UnaryBoundCheck.Lab)
  | clean (answer : Bool) | done (answer : Bool) | bad
  deriving DecidableEq, Fintype

def rotEmb : SEmb (fun _ : Rotation.K => Bool) (fun _ : K => Bool) :=
  let e := base K.rot (fun _ _ => K.rot.inj)
  let a := rekey e Rotation.degree (.wire .degree) (by intro; simp [e, base])
  rekey a .output (.wire .rotation) (apart (by intro; simp [e, base]) (by decide))

def compEmb : SEmb (fun _ : PermutationTableCompose.K => Bool) (fun _ : K => Bool) :=
  let e := base K.comp (fun _ _ => K.comp.inj)
  let a := rekey e .degree (.wire .degree) (by intro; simp [e, base])
  let b := rekey a PermutationTableCompose.left (.wire .rotation)
    (apart (by intro; simp [e, base]) (by decide))
  let c := rekey b .right (.wire .row)
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))
  rekey c .output (.wire .product)
    (apart (apart (apart (by intro; simp [e, base]) (by decide)) (by decide)) (by decide))

def countEmb : SEmb (fun _ : PermutationMoveCount.K => Bool) (fun _ : K => Bool) :=
  let e := base K.count (fun _ _ => K.count.inj)
  let a := rekey e PermutationMoveCount.degree (.wire .degree) (by intro; simp [e, base])
  let b := rekey a (.orbit (.lookup .table)) (.wire .product)
    (apart (by intro; simp [e, base]) (by decide))
  rekey b .output (.wire .tally)
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))

def cmpEmb : SEmb (fun _ : UnaryBoundCheck.K => Bool) (fun _ : K => Bool) :=
  let e := base K.cmp (fun _ _ => K.cmp.inj)
  let a := rekey e .left (.wire .degree) (by intro; simp [e, base])
  rekey a .right (.wire .tally) (apart (by intro; simp [e, base]) (by decide))

def rotLabel : Rotation.Lab → Lab
  | .done => .comp .copy
  | l => .rot l

def compLabel : PermutationTableCompose.Lab → Lab
  | .done => .count .init
  | .bad => .bad
  | l => .comp l

def countLabel : PermutationMoveCount.Lab → Lab
  | .done => .bump
  | l => .count l

def cmpLabel : UnaryBoundCheck.Lab → Lab
  | .done b => .clean b
  | l => .cmp l

/- Generate the rotation, compose `R*a`, count moves, and compare `k ≤ 1+count`. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .start => .peek (.wire .degree) (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .rot (.identity .init)) (.goto fun _ => .done true)
  | .rot l => mapS rotEmb rotLabel (Rotation.prog l)
  | .comp l => mapS compEmb compLabel (PermutationTableCompose.prog l)
  | .count l => mapS countEmb countLabel (PermutationMoveCount.prog l)
  | .bump => .push (.wire .tally) (fun _ => true) (.goto fun _ => .cmp .copyL)
  | .cmp l => mapS cmpEmb cmpLabel (UnaryBoundCheck.prog l)
  | .clean b => cleanS [.wire .rotation, .wire .product, .wire .tally] (.clean b) (.done b)
  | .done _ | .bad => .halt

private theorem embRot : Embeds rotEmb rotLabel Rotation.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | identity | seed | reverse | restore => exact .inl rfl

private theorem embComp : Embeds compEmb compLabel PermutationTableCompose.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | fuel | fuelBack | cursor | clearKey | lookup | emit | flush =>
    exact .inl rfl

private theorem embCount : Embeds countEmb countLabel PermutationMoveCount.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | orbit | bump | inc | incBack | clearKey => exact .inl rfl

private theorem embCmp : Embeds cmpEmb cmpLabel UnaryBoundCheck.prog prog := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | copyL | backL | copyR | backR | compare | inspect | clean => exact .inl rfl

abbrev Bank := Wire → List Bool

def st (w : Bank) : K → List Bool
  | .wire j => w j
  | _ => []

def input (row degree : List Bool) : Bank
  | .row => row
  | .degree => degree
  | _ => []

/- The source and unary degree are preserved at either verdict label. -/
def boundary {k : ℕ} (a : Perm (Fin k)) : K → List Bool := st (input (table a) (unary k))

private theorem st_put (w : Bank) (j : Wire) (x : List Bool) :
    st (update w j x) = update (st w) (.wire j) x := by
  funext k
  cases k with
  | wire k => by_cases h : k = j <;> simp [st, h, update_of_ne]
  | rot | comp | count | cmp => simp [st]

private theorem rotAgree (w : Bank) (k : ℕ) (hd : w .degree = unary k) :
    Agree rotEmb (Rotation.boundary k (w .rotation)) (st w) := by
  intro j
  cases j with
  | temp | output => simp [rotEmb, rekey, base, st, Rotation.boundary, Rotation.st]
  | identity j => cases j <;> simp [rotEmb, rekey, base, st, Rotation.boundary,
      Rotation.st, PermutationIdentityTable.boundary, PermutationIdentityTable.st, hd]

private theorem rotRun (w : Bank) (n : ℕ) (v : Bool) (hd : w .degree = unary (n + 1)) :
    ∃ u, RunLe prog (Rotation.time (n + 1)) ⟨some (.rot (.identity .init)), v, st w⟩
      ⟨some (.comp .copy), u,
        st (update w .rotation (table (finRotate (n + 1)) ++ w .rotation))⟩ := by
  obtain ⟨u, h⟩ := Rotation.run_append n (w .rotation) v
  let T := update w .rotation (table (finRotate (n + 1)) ++ w .rotation)
  have ht : Agree rotEmb (Rotation.boundary (n + 1) (table (finRotate (n + 1)) ++ w .rotation))
      (st T) := by simpa [T] using rotAgree T (n + 1) (by simpa [T] using hd)
  have hf : Frame rotEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := rotEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to embRot h (rotAgree w (n + 1) hd) ht hf⟩

private theorem compAgree {k : ℕ} (p q : Perm (Fin k)) (w : Bank)
    (hd : w .degree = unary k) (hp : w .rotation = table p) (hq : w .row = table q) :
    Agree compEmb (PermutationTableCompose.boundary p q (w .product)) (st w) := by
  intro j
  cases j with
  | lookup j => cases j <;> simp [compEmb, rekey, base, st, hp,
      PermutationTableCompose.boundary, PermutationTableCompose.st, IndexedLookup.st]
  | right | degree | scan | temp | accumulator | output | cursor =>
    simp [compEmb, rekey, base, st, hd, hq, PermutationTableCompose.boundary,
      PermutationTableCompose.st]

private theorem compRun {k : ℕ} (p q : Perm (Fin k)) (w : Bank) (v : Bool)
    (hd : w .degree = unary k) (hp : w .rotation = table p) (hq : w .row = table q) :
    ∃ u, RunLe prog (PermutationTableCompose.time k (table p).length (table q).length)
      ⟨some (.comp .copy), v, st w⟩
      ⟨some (.count .init), u, st (update w .product (table (p * q) ++ w .product))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableCompose.run_append p q (w .product) v
  let T := update w .product (table (p * q) ++ w .product)
  have ht : Agree compEmb (PermutationTableCompose.boundary p q (table (p * q) ++ w .product))
      (st T) := by
    have h := compAgree p q T (by simp [T, hd]) (by simp [T, hp]) (by simp [T, hq])
    simpa [T] using h
  have hf : Frame compEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := compEmb) (st w) .output _
  exact ⟨u, ClosestValidityTools.embed_to embComp hr (compAgree p q w hd hp hq) ht hf⟩

private theorem countAgree {k : ℕ} (p : Perm (Fin k)) (w : Bank)
    (hd : w .degree = unary k) (hp : w .product = table p) :
    Agree countEmb (PermutationMoveCount.boundary p (w .tally)) (st w) := by
  intro j
  cases j with
  | clock | scratch => rfl
  | output => exact (List.map_id _).symm
  | orbit j => cases j with
    | degree => simpa [countEmb, rekey, base, st, PermutationMoveCount.boundary,
        PermutationMoveCount.layout, PermutationOrbitMinimum.layout] using hd
    | lookup t => cases t <;> simp [countEmb, rekey, base, st, hp,
        PermutationMoveCount.boundary, PermutationMoveCount.layout,
        PermutationOrbitMinimum.layout, IndexedLookup.st]
    | clock | temp | cursor => rfl
    | order t =>
      change [] = (Cslib.Complexity.DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t).map id
      rw [List.map_id, keep_blank]

private theorem countRun {k : ℕ} (p : Perm (Fin k)) (w : Bank) (v : Bool)
    (hd : w .degree = unary k) (hp : w .product = table p) :
    RunLe prog (PermutationMoveCount.time k (table p).length)
      ⟨some (.count .init), v, st w⟩
      ⟨some .bump, false, st (update w .tally (unary (moveCount p) ++ w .tally))⟩ := by
  let T := update w .tally (unary (moveCount p) ++ w .tally)
  have ht : Agree countEmb (PermutationMoveCount.boundary p (unary (moveCount p) ++ w .tally))
      (st T) := by
    have h := countAgree p T (by simp [T, hd]) (by simp [T, hp])
    simpa [T] using h
  have hf : Frame countEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := countEmb) (st w) .output _
  exact ClosestValidityTools.embed_to embCount (PermutationMoveCount.run_append p _ v)
    (countAgree p w hd hp) ht hf

private theorem cmpRun (w : Bank) (k c : ℕ) (hd : w .degree = unary k) (hc : w .tally = unary c) :
    RunLe prog (1 + UnaryBoundCheck.time k (c + 1)) ⟨some .bump, false, st w⟩
      ⟨some (.clean (decide (k ≤ c + 1))), false, st (update w .tally (unary (c + 1)))⟩ := by
  let T := st (update w .tally (unary (c + 1)))
  have h₁ : Run prog 1 ⟨some .bump, false, st w⟩ ⟨some (.cmp .copyL), false, T⟩ := by
    apply Run.single
    rw [show T = update (st w) (.wire .tally) (unary (c + 1)) from st_put ..]
    simp [prog, TM2.stepAux, st, hc, List.replicate_succ]
  have h : Agree cmpEmb (UnaryBoundCheck.boundary k (c + 1)) T := by
    intro j
    cases j <;> simp [T, cmpEmb, rekey, base, st, hd, UnaryBoundCheck.boundary, UnaryBoundCheck.st]
  exact (h₁.le le_rfl).trans
    (ClosestValidityTools.embed_to embCmp (UnaryBoundCheck.run k (c + 1) false)
      h h (fun _ _ => rfl))

private theorem cleanup (w : Bank) (B : ℕ) (b : Bool) (hr : (w .rotation).length ≤ B)
    (hp : (w .product).length ≤ B) (ht : (w .tally).length ≤ B) :
    RunLe prog (B + 1) ⟨some (.clean b), false, st w⟩
      ⟨some (.done b), false, st (input (w .row) (w .degree))⟩ := by
  have h := clean_run (M := prog) (self := .clean b) (next := .done b) rfl (by decide)
    B false (st w) (by
      intro j hj
      cases j with
      | wire t => cases t <;> simp_all [st]
      | rot | comp | count | cmp => simp_all)
  have he : (fun j => if j ∈ [K.wire .rotation, .wire .product, .wire .tally] then [] else st w j) =
      st (input (w .row) (w .degree)) := by
    funext j
    cases j with
    | wire t => cases t <;> rfl
    | rot | comp | count | cmp => rfl
  rwa [he] at h

/- Polynomial bound for the block-only shape checker. -/
def time (k bits : ℕ) : ℕ :=
  let B := k * (2 * k + 1)
  Rotation.time k + PermutationTableCompose.time k B bits + PermutationMoveCount.time k B +
    8 * k + B + 14

/- Exact block shape for any canonical table, with clean reusable stacks on exit. -/
theorem run {k : ℕ} (a : Perm (Fin k)) (v : Bool) :
    RunLe prog (time k (table a).length) ⟨some .start, v, boundary a⟩
      ⟨some (.done (shapeCheck true a)), false, boundary a⟩ := by
  cases k with
  | zero =>
    have h : shapeCheck true a = true := by simp [shapeCheck]
    rw [h]
    exact (Run.single rfl).le (by simp [time])
  | succ n =>
    let k := n + 1
    let B := k * (2 * k + 1)
    let r := finRotate k
    let p := r * a
    let c := moveCount p
    let S := input (table a) (unary k)
    let R := update S .rotation (table r)
    let P := update R .product (table p)
    let C := update P .tally (unary c)
    let T := update C .tally (unary (c + 1))
    have h₀ : Run prog 1 ⟨some .start, v, boundary a⟩
        ⟨some (.rot (.identity .init)), true, st S⟩ := Run.single rfl
    obtain ⟨z, h₁⟩ := rotRun S n true rfl
    simp only [show S .rotation = [] from rfl, List.append_nil] at h₁
    obtain ⟨w, h₂⟩ := compRun r a R z rfl rfl rfl
    simp only [show R .product = [] from rfl, List.append_nil] at h₂
    have h₃ := countRun p P w rfl rfl
    simp only [show P .tally = [] from rfl, List.append_nil] at h₃
    have h₄ := cmpRun C k c rfl rfl
    have hc : c ≤ k := by
      change moveCount p ≤ k
      rw [← executableMoveCount_eq]
      exact Nat.sub_le _ _
    have hRb : (table r).length ≤ B := table_length_le _
    have hPb : (table p).length ≤ B := table_length_le _
    have hT : (T .tally).length ≤ B := by
      rw [show (T .tally).length = c + 1 from List.length_replicate]
      have hk : k ≤ k * (2 * k) := Nat.le_mul_of_pos_right _ (by omega)
      have he : B = k * (2 * k) + k := by simp [B, Nat.mul_add]
      omega
    have h₅ := cleanup T B (decide (k ≤ c + 1)) hRb hPb hT
    have hb₂ : PermutationTableCompose.time k (table r).length (table a).length ≤
        PermutationTableCompose.time k B (table a).length := by
      simp only [PermutationTableCompose.time, PermutationTableCompose.roundTime]
      gcongr
    have hb₃ : PermutationMoveCount.time k (table p).length ≤ PermutationMoveCount.time k B := by
      unfold PermutationMoveCount.time PermutationMoveCount.roundTime
        PermutationOrbitMinimum.time PermutationOrbitMinimum.roundTime
      gcongr
    have hl : decide (k ≤ c + 1) = shapeCheck true a := by
      simp [shapeCheck, p, r, k, c, Nat.add_comm]
    rw [← hl]
    have h := (((((h₀.le le_rfl).trans h₁).trans h₂).trans h₃).trans h₄).trans h₅
    refine h.mono ?_
    change 1 + Rotation.time k + PermutationTableCompose.time k (table r).length (table a).length +
        PermutationMoveCount.time k (table p).length + (1 + UnaryBoundCheck.time k (c + 1)) +
        (B + 1) ≤ Rotation.time k + PermutationTableCompose.time k B (table a).length +
          PermutationMoveCount.time k B + 8 * k + B + 14
    unfold UnaryBoundCheck.time
    omega

/- The shape subroutine preserves the full caller layout when embedded. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    {k : ℕ} (a : Perm (Fin k)) (v : Bool) (S : J → List Bool) (hS : Agree E (boundary a) S) :
    RunLe M (time k (table a).length) ⟨some (φ .start), v, S⟩
      ⟨some (φ (.done (shapeCheck true a))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run a v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.PermutationPatternShape
