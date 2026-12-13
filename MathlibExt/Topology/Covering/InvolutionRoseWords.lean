/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.GroupTheory.FreeBasisCayleyTree
public import MathlibExt.GroupTheory.CayleyTreeFreeBasis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Word coordinates for the Cayley graph of $\mathbb Z*C_2$

The simple skeleton has one rail letter on each of two floors and one rung between them.
The companion module constructs the rose cover retaining both involution edges.
-/
public noncomputable section
open Function Set
namespace InvolutionRose
abbrev Word :=
  FreeGroup Bool

abbrev Factors :=
  Monoid.Coprod (Multiplicative ℤ) (Multiplicative (ZMod 2))

local notation "x" => (FreeGroup.of : Bool → Word)
abbrev rels : Set Word :=
  {x true ^ 2}

abbrev GroupWord :=
  PresentedGroup rels

def a : GroupWord :=
  PresentedGroup.of false

def b : GroupWord :=
  PresentedGroup.of true

@[expose]
def eval : Word →* GroupWord :=
  PresentedGroup.mk rels

lemma eval_of (i : Bool) : eval (x i) = if i then b else a := by cases i <;> rfl

lemma b_sq : b ^ 2 = 1 := by
  have e := PresentedGroup.one_of_mem (rels := rels) (Set.mem_singleton _)
  change eval (x true ^ 2) = 1 at e; rw [map_pow] at e; exact e

private lemma b_mul : b * b = 1 :=
  (pow_two b).symm.trans b_sq

lemma b_inv : b⁻¹ = b :=
  inv_eq_of_mul_eq_one_left b_mul

private def twoLift {H : Type*} [Group H] (v : H) (sq : v * v = 1) :
    Multiplicative (ZMod 2) →* H where
  toFun z := if z.toAdd = 0 then 1 else v
  map_one' := ite_eq_left rfl
  map_mul' g
    h := by
    change
      (if g.toAdd + h.toAdd = 0 then 1 else v) =
        (if g.toAdd = 0 then 1 else v) * (if h.toAdd = 0 then 1 else v)
    have d : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases d g.toAdd with hg | hg <;> rcases d h.toAdd with hh | hh <;> rw [hg, hh] <;>
      simp [show (1 : ZMod 2) + 1 = 0 by decide, sq]

private def aF : Factors :=
  Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ))

private def bF : Factors :=
  Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2))

private lemma bf_sq : bF ^ 2 = 1 := by
  unfold bF; rw [← map_pow]
  exact
    (congrArg _ (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)).trans
      (map_one _)

private def factors :=
  PresentedGroup.toGroup (rels := rels) (f := fun k : Bool ↦ if k then bF else aF)
    (by rintro r hr; rw [Set.mem_singleton_iff] at hr; subst r; simp [bf_sq])

private def presentation : Factors →* GroupWord :=
  Monoid.Coprod.lift (zpowersHom _ a) (twoLift b b_mul)

private lemma factors_a : factors a = aF :=
  PresentedGroup.toGroup.of ..

private lemma factors_b : factors b = bF :=
  PresentedGroup.toGroup.of ..

def factorEquiv : GroupWord ≃* Factors := by
  have l : presentation.comp factors = MonoidHom.id _ := by
    apply PresentedGroup.ext; intro i; cases i
    · change presentation (factors a) = a
      rw [factors_a, presentation, aF, Monoid.Coprod.lift_apply_inl, zpowersHom_apply]
      exact zpow_one _
    · change presentation (factors b) = b
      rw [factors_b, presentation, bF, Monoid.Coprod.lift_apply_inr]
      change (if (1 : ZMod 2) = 0 then (1 : GroupWord) else b) = b
      rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
  have r : factors.comp presentation = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext_mint; change factors (presentation aF) = aF
      rw [presentation, aF, Monoid.Coprod.lift_apply_inl, zpowersHom_apply]
      change factors (a ^ (1 : ℤ)) = _; rw [zpow_one, factors_a]; rfl
    · apply MonoidHom.ext; intro z
      rcases
        (show z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) from
          (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) z.toAdd) with
        rfl | rfl
      · simp
      · change factors (presentation bF) = bF
        rw [presentation, bF, Monoid.Coprod.lift_apply_inr,
          show twoLift b b_mul (Multiplicative.ofAdd 1) = b by
            change (if (1 : ZMod 2) = 0 then (1 : GroupWord) else b) = b
            rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)],
          factors_b]
        rfl
  exact
    { factors with
      invFun := presentation
      left_inv := DFunLike.congr_fun l
      right_inv := DFunLike.congr_fun r }

abbrev Floor :=
  Word × Bool

-- In floor coordinates the two generators act on the right. A return through the
-- involution changes floors again, without changing the free coordinate.
private def horizontal : Equiv.Perm Floor where
  toFun p := (p.1 * x p.2, p.2)
  invFun p := (p.1 * (x p.2)⁻¹, p.2)
  left_inv _ := Prod.ext (mul_inv_cancel_right ..) rfl
  right_inv _ := Prod.ext (inv_mul_cancel_right ..) rfl

private def vertical : Equiv.Perm Floor :=
  ⟨fun p ↦ (p.1, !p.2), fun p ↦ (p.1, !p.2), fun _ ↦ Prod.ext rfl (Bool.not_not _),
    fun _ ↦ Prod.ext rfl (Bool.not_not _)⟩

private lemma vertical_sq : vertical ^ 2 = 1 := by
  apply Equiv.ext; rintro ⟨w, i⟩
  cases i <;> rfl

private def moves :=
  PresentedGroup.toGroup (rels := rels) (f := fun i : Bool ↦
    MulOpposite.op (if i then vertical else horizontal))
    (by
      rintro r hr; rw [Set.mem_singleton_iff] at hr; subst r
      simp only [map_pow, FreeGroup.lift_apply_of, ite_true, ← MulOpposite.op_pow,
        vertical_sq, MulOpposite.op_one])

private def run (g : GroupWord) :=
  (moves g).unop

private lemma run_mul (g h : GroupWord) (p : Floor) : run (g * h) p = run h (run g p) :=
  by unfold run; rw [map_mul]; rfl

private lemma run_a (w : Word) (i : Bool) : run a (w, i) = (w * x i, i) := by
  have e : moves a = MulOpposite.op horizontal := PresentedGroup.toGroup.of ..
  exact congrArg (fun z ↦ (MulOpposite.unop z : Equiv.Perm Floor) (w, i)) e

private lemma run_b (w : Word) (i : Bool) : run b (w, i) = (w, !i) := by
  have e : moves b = MulOpposite.op vertical := PresentedGroup.toGroup.of ..
  exact congrArg (fun z ↦ (MulOpposite.unop z : Equiv.Perm Floor) (w, i)) e

def locate (g : GroupWord) : Floor :=
  run g (1, false)

def liftRail : Word →* Word :=
  FreeGroup.lift fun i : Bool ↦ if i then x true * x false * (x true)⁻¹ else x false

def rep (p : Floor) : Word :=
  liftRail p.1 * (if p.2 then x true else 1)

private def place (p : Floor) :=
  eval (rep p)

lemma locate_one : locate 1 = (1, false) := by
  change (moves 1).unop _ = _; rw [map_one]
  rfl

lemma locate_a (g : GroupWord) :
    locate (g * a) = ((locate g).1 * x (locate g).2, (locate g).2) :=
  (run_mul ..).trans (run_a ..)

lemma locate_b (g : GroupWord) : locate (g * b) = ((locate g).1, !(locate g).2) :=
  (run_mul ..).trans (run_b ..)

private lemma place_a (w : Word) (i : Bool) : place (w * x i, i) = place (w, i) * a := by
  cases i <;> simp [place, rep, liftRail, eval_of, mul_assoc]

private lemma place_b (w : Word) (i : Bool) : place (w, !i) = place (w, i) * b := by
  cases i <;> simp [place, rep, liftRail, eval_of, mul_assoc, b_mul]

private lemma place_locate (g : GroupWord) : place (locate g) = g := by
  let H : Subgroup GroupWord :=
    { carrier := {u | ∀ p : Floor, place (run u p) = place p * u},
      one_mem' := by
        intro p; change place ((moves 1).unop p) = _; rw [map_one, mul_one]
        rfl,
      mul_mem' := by intro u v hu hv p; rw [run_mul, hv, hu, mul_assoc],
      inv_mem' := by
        intro u hu p; have h := hu (run u⁻¹ p)
        rw [← run_mul, inv_mul_cancel] at h; change place ((moves 1).unop p) = _ at h
        rw [map_one] at h; exact eq_mul_inv_iff_mul_eq.mpr h.symm }
  have top : H = ⊤ := by
    apply top_unique; rw [← PresentedGroup.closure_range_of]
    apply (Subgroup.closure_le H).mpr; rintro _ ⟨i, rfl⟩; cases i
    · rintro ⟨w, i⟩; change place (run a (w, i)) = _; rw [run_a, place_a]; rfl
    · rintro ⟨w, i⟩; change place (run b (w, i)) = _; rw [run_b, place_b]; rfl
  exact
    ((show g ∈ H from top ▸ Subgroup.mem_top _) (1, false)).trans (by simp [place, rep])

private lemma run_rail (w v : Word) :
    run (eval (liftRail w)) (v, false) = (v * w, false) := by
  let P (w : Word) := ∀ v : Word, run (eval (liftRail w)) (v, false) = (v * w, false)
  suffices P w from this v
  induction w using FreeGroup.induction_on with
  | one =>
    intro v; rw [map_one, map_one]; change (moves 1).unop _ = _
    rw [map_one, mul_one]; rfl
  | of i =>
    intro v; cases i
    · simp only [liftRail, FreeGroup.lift_apply_of, Bool.false_eq_true, ite_false,
        eval_of]
      exact run_a ..
    · rw [liftRail, FreeGroup.lift_apply_of, ite_eq_left rfl, map_mul, map_mul, map_inv,
        eval_of, eval_of]
      change run (b * a * b⁻¹) _ = _; rw [b_inv, run_mul, run_mul, run_b, run_a, run_b]
      rfl
  | inv_of i ih =>
    intro v; have e := ih (v * (x i)⁻¹); rw [inv_mul_cancel_right] at e
    rw [← e, map_inv, map_inv, run, map_inv]
    exact (run (eval (liftRail (x i)))).symm_apply_apply _
  | mul u w hu hw => intro v; rw [map_mul, map_mul, run_mul, hu, hw, mul_assoc]

private lemma locate_place (p : Floor) : locate (place p) = p := by
  rcases p with ⟨w, i⟩; cases i
  · simpa [place, rep, locate] using run_rail w 1
  · change locate (eval (liftRail w * x true)) = _; rw [map_mul, eval_of]
    change locate (eval (liftRail w) * b) = _; rw [locate_b]
    change
      ((run (eval (liftRail w)) (1, false)).1, !(run (eval (liftRail w)) (1, false)).2) =
        _
    rw [run_rail, one_mul]; rfl

def floors : GroupWord ≃ Floor :=
  ⟨locate, place, place_locate, locate_place⟩

lemma floor_representative (p : Floor) : eval (rep p) = floors.symm p := by rfl

local notation "Loops" => FreeGroup Word
local notation "State" => FreeGroup Word × Floor
abbrev squareKernel :=
  Subgroup.normalClosure rels

private def squareGen (v : Word) : squareKernel :=
  ⟨liftRail v * x true ^ 2 * (liftRail v)⁻¹,
    Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) _⟩

private def insertLoops : Loops →* squareKernel :=
  FreeGroup.lift squareGen

private def railMove : Equiv.Perm State :=
  (Equiv.refl Loops).prodCongr horizontal

-- On the unreduced two-edge rung, only the step from the upper floor adds a loop letter.
private def rungMove : Equiv.Perm State where
  toFun p := (if p.2.2 then p.1 * FreeGroup.of p.2.1 else p.1, p.2.1, !p.2.2)
  invFun p := (if p.2.2 then p.1 else p.1 * (FreeGroup.of p.2.1)⁻¹, p.2.1, !p.2.2)
  left_inv := by rintro ⟨u, v, i⟩; cases i <;> simp
  right_inv := by rintro ⟨u, v, i⟩; cases i <;> simp

private def readMoves : Word →* (Equiv.Perm State)ᵐᵒᵖ :=
  FreeGroup.lift fun i : Bool ↦ MulOpposite.op (if i then rungMove else railMove)

private def follow (w : Word) :=
  (readMoves w).unop

private lemma follow_one (p : State) : follow 1 p = p := by
  unfold follow; rw [map_one]
  rfl

private lemma follow_mul (u v : Word) (p : State) :
    follow (u * v) p = follow v (follow u p) := by unfold follow; rw [map_mul]; rfl

private lemma follow_inv (w : Word) : follow w⁻¹ = (follow w).symm := by
  unfold follow
  rw [map_inv]; rfl

private lemma follow_a (p : State) : follow (x false) p = railMove p := by
  unfold follow readMoves; rw [FreeGroup.lift_apply_of]; rfl

private lemma follow_b (p : State) : follow (x true) p = rungMove p := by
  unfold follow readMoves; rw [FreeGroup.lift_apply_of]; rfl

private def unroll (p : State) :=
  (insertLoops p.1).val * rep p.2

private lemma unroll_a (p : State) : unroll (railMove p) = unroll p * x false := by
  rcases p with ⟨u, v, i⟩
  change
    (insertLoops u).val * rep (v * x i, i) = (insertLoops u).val * rep (v, i) * x false
  cases i <;> simp [rep, liftRail, mul_assoc]

private lemma unroll_b (p : State) : unroll (rungMove p) = unroll p * x true := by
  rcases p with ⟨u, v, i⟩; cases i
  · change (insertLoops u).val * rep (v, true) = _; simp [unroll, rep, mul_assoc]
  · change (insertLoops (u * FreeGroup.of v)).val * rep (v, false) = _
    rw [map_mul, Subgroup.coe_mul]
    change (insertLoops u).val * (FreeGroup.lift squareGen (FreeGroup.of v)).val * _ = _
    rw [FreeGroup.lift_apply_of]
    change
      _ * (liftRail v * x true ^ 2 * (liftRail v)⁻¹) * rep (v, false) =
        (insertLoops u).val * rep (v, true) * _
    simp only [rep, ite_true, Bool.false_eq_true, ite_false, mul_one, pow_two]; group

private lemma unroll_follow (w : Word) (p : State) :
    unroll (follow w p) = unroll p * w := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => rw [follow_one, mul_one]
  | of i =>
    cases i
    · exact (congrArg unroll (follow_a p)).trans (unroll_a _)
    · exact (congrArg unroll (follow_b p)).trans (unroll_b _)
  | inv_of i ih =>
    have h := ih (follow (x i)⁻¹ p)
    rw [follow_inv, Equiv.apply_symm_apply] at h; rw [follow_inv]
    exact eq_mul_inv_iff_mul_eq.mpr h.symm
  | mul u v hu hv => rw [follow_mul, hv, hu, mul_assoc]

private lemma choose_rail (w v : Word) (u : Loops) :
    follow (liftRail w) (u, v, false) = (u, v * w, false) := by
  induction w using FreeGroup.induction_on generalizing v u with
  | one => rw [map_one, follow_one, mul_one]
  | of i =>
    cases i
    · rw [liftRail, FreeGroup.lift_apply_of, ite_eq_right (by decide : false ≠ true),
        follow_a]
      rfl
    · rw [liftRail, FreeGroup.lift_apply_of, ite_eq_left rfl, follow_mul, follow_mul,
        follow_b, follow_a, follow_inv]
      change rungMove.symm (u, v * x true, true) = _; rfl
  | inv_of i ih =>
    rw [map_inv, follow_inv]
    apply (follow (liftRail (x i))).symm_apply_eq.mpr; rw [ih, inv_mul_cancel_right]
  | mul z w hz hw => rw [map_mul, follow_mul, hz, hw, mul_assoc]

private lemma follow_loop (w : Word) (u : Loops) :
    follow (squareGen w).val (u, 1, false) = (u * FreeGroup.of w, 1, false) := by
  change follow (liftRail w * x true ^ 2 * (liftRail w)⁻¹) _ = _
  rw [pow_two, follow_mul, follow_mul, choose_rail, one_mul, follow_mul, follow_b,
    follow_b, follow_inv]
  apply (follow (liftRail w)).symm_apply_eq.mpr; rw [choose_rail, one_mul]; rfl

private lemma follow_loops (v u : Loops) :
    follow (insertLoops v).val (u, 1, false) = (u * v, 1, false) := by
  induction v using FreeGroup.induction_on generalizing u with
  | one => rw [map_one, Subgroup.coe_one, follow_one, mul_one]
  | of i => rw [insertLoops, FreeGroup.lift_apply_of, follow_loop]
  | inv_of i ih =>
    rw [map_inv, Subgroup.coe_inv, follow_inv]
    apply (follow (insertLoops (FreeGroup.of i)).val).symm_apply_eq.mpr
    rw [ih, inv_mul_cancel_right]
  | mul z w hz hw => rw [map_mul, Subgroup.coe_mul, follow_mul, hz, hw, mul_assoc]

def squareBasis : Loops ≃* squareKernel := by
  apply MulEquiv.ofBijective insertLoops; constructor
  · intro u v eq
    have h := congrArg (fun g : squareKernel ↦ follow g.val (1, 1, false)) eq
    rw [follow_loops, follow_loops, one_mul, one_mul] at h; exact congrArg Prod.fst h
  · rintro ⟨w, hw⟩; let p := follow w (1, 1, false)
    have h : unroll p = w := (unroll_follow w _).trans (by simp [unroll, rep])
    have zero : eval w = 1 := PresentedGroup.mk_eq_one_iff.mpr hw
    have he := congrArg eval h; change eval ((insertLoops p.1).val * rep p.2) = _ at he
    rw [map_mul,
      show eval (insertLoops p.1).val = 1 from
        PresentedGroup.mk_eq_one_iff.mpr (insertLoops p.1).property,
      one_mul, zero] at he
    have key : p.2 = (1, false) := by
      rw [← locate_place p.2]
      change locate (eval (rep p.2)) = _; rw [he, locate_one]
    refine ⟨p.1, Subtype.ext ?_⟩
    simpa only [unroll, key, rep, map_one, Bool.false_eq_true, ite_false, mul_one] using
      h

/-- **The normal closure of the square of one free generator has a basis of conjugate squares.**

In the free group $F=\langle A,B\rangle$, let $L$ send the two letters $x_0,x_1$ of a free word
$w$ to $A$ and $BAB^{-1}$ respectively. For the explicit isomorphism from the free group on
these words to the normal closure of $B^2$ in $F$, the letter indexed by $w$ maps to
$L(w)B^2L(w)^{-1}$.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma square_letter (w : Word) :
    (squareBasis (FreeGroup.of w)).val = liftRail w * x true ^ 2 * (liftRail w)⁻¹ := by
  change ((FreeGroup.lift squareGen) (FreeGroup.of w)).val = _
  rw [FreeGroup.lift_apply_of]; rfl

private lemma locate_inj : Injective locate :=
  floors.injective

private lemma sameRung (g h : GroupWord) :
    (locate g).1 = (locate h).1 ↔ h = g ∨ h = g * b := by
  constructor
  · intro e; by_cases k : (locate g).2 = (locate h).2
    · exact .inl (locate_inj (Prod.ext e k)).symm
    · right; apply locate_inj; rw [locate_b]; refine Prod.ext (by exact e.symm) ?_
      cases v : (locate g).2 <;> cases u : (locate h).2 <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · rw [locate_b]

private lemma b_cases {g : GroupWord} : g ∈ Subgroup.zpowers b ↔ g = 1 ∨ g = b := by
  rw [Subgroup.mem_zpowers_iff]; constructor
  · rintro ⟨i, rfl⟩; have e : i = i % 2 + 2 * (i / 2) := (Int.emod_add_mul_ediv ..).symm
    have eq : b ^ i = b ^ (i % 2) := by
      calc
        b ^ i = b ^ (i % 2 + 2 * (i / 2)) := congrArg (b ^ ·) e
        _ = b ^ (i % 2) := by
          rw [zpow_add, zpow_mul,
            show b ^ (2 : ℤ) = 1 from (zpow_natCast b 2).trans b_sq, one_zpow, mul_one]
    rw [eq]; rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero b⟩
    · exact ⟨1, zpow_one b⟩

abbrev Pairs :=
  GroupWord ⧸ Subgroup.zpowers b

private lemma same_pair (g h : GroupWord) :
    QuotientGroup.leftRel (Subgroup.zpowers b) g h ↔ (locate g).1 = (locate h).1 := by
  rw [QuotientGroup.leftRel_apply, b_cases, sameRung]; constructor
  · rintro (e | e)
    · left; exact (inv_mul_eq_one.mp e).symm
    · right; rw [← e, mul_inv_cancel_left]
  · rintro (rfl | rfl)
    · exact .inl (inv_mul_cancel _)
    · exact .inr (inv_mul_cancel_left ..)

def pairs : Pairs ≃ Word :=
  (Quotient.congrRight (r' := Setoid.ker (fun g : GroupWord ↦ (locate g).1))
        same_pair).trans
    (Setoid.quotientKerEquivOfSurjective _
      (fun v ↦ ⟨place (v, false), congrArg Prod.fst (locate_place _)⟩))

lemma pairs_mk (g : GroupWord) : pairs (QuotientGroup.mk g) = (locate g).1 := by rfl

lemma pair_basis : Nonempty (FreeGroup Pairs ≃* squareKernel) :=
  ⟨(FreeGroup.freeGroupCongr pairs).trans squareBasis⟩

lemma b_ne_one : b ≠ 1 := by
  intro h; have e := locate_b 1
  rw [h, mul_one, locate_one] at e; exact Bool.false_ne_true (congrArg Prod.snd e)

private lemma no_a {g : GroupWord} : g * a ≠ g := by
  intro h
  have e := congrArg (fun z ↦ (locate z).1) h; rw [locate_a] at e
  exact FreeGroup.of_ne_one _ (mul_left_cancel (e.trans (mul_one _).symm))

private lemma no_b {g : GroupWord} : g * b ≠ g := fun e ↦
  b_ne_one (mul_left_cancel (e.trans (mul_one _).symm))

private lemma no_a2 (i : Bool) : x i * x i ≠ 1 := by
  intro e
  let count : Word →* Multiplicative ℤ :=
    FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)
  have h := congrArg count e; rw [map_mul, map_one] at h
  change (FreeGroup.lift _ (x i)) * (FreeGroup.lift _ (x i)) = 1 at h
  rw [FreeGroup.lift_apply_of] at h
  exact (by decide : (1 : ℤ) + 1 ≠ 0) (congrArg Multiplicative.toAdd h)

@[expose]
def letters (i : Bool) : GroupWord :=
  if i then b else a

abbrev skeleton :=
  SimpleGraph.mulCayley (Set.range letters)

private lemma adj_step (g : GroupWord) (i : Bool) : skeleton.Adj g (g * letters i) := by
  apply (SimpleGraph.mulCayley_adj' ..).mpr
  refine ⟨?_, letters i, mem_range_self _, .inl rfl⟩; cases i
  · exact Ne.symm no_a
  · exact Ne.symm no_b

private lemma skel_conn : skeleton.Connected := by
  have H : ∀ g : GroupWord, ∀ v : GroupWord, skeleton.Reachable v (v * g) := by
    intro g; obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels g
    change ∀ v : GroupWord, skeleton.Reachable v (v * eval w)
    induction w using FreeGroup.induction_on with
    | one => intro v; rw [map_one, mul_one]
    | of i => intro v; rw [eval_of]; exact (adj_step v i).reachable
    | inv_of i ih =>
      intro v; have h := ih (v * (eval (x i))⁻¹)
      rw [inv_mul_cancel_right] at h; rw [map_inv]; exact h.symm
    | mul w z hw hz => intro v; rw [map_mul, ← mul_assoc]; exact (hw _).trans (hz _)
  exact ⟨fun v w ↦ by simpa using H (v⁻¹ * w) v⟩

-- Keep the upward rung, omit its return. The resulting section of evaluation sends
-- each remaining edge to an edge of the ordinary free Cayley tree.
private def representative (g : GroupWord) :=
  rep (locate g)

private lemma eval_representative (g : GroupWord) : eval (representative g) = g :=
  place_locate g

private lemma rep_inj : Injective representative := fun _ _ e ↦
  (eval_representative _).symm.trans ((congrArg eval e).trans (eval_representative _))

private lemma rep_a (g : GroupWord) :
    representative (g * a) = representative g * x false := by
  rw [representative, locate_a]; unfold representative
  cases h : (locate g).2 <;> simp [rep, liftRail, mul_assoc, h]

private lemma rep_b (g : GroupWord) :
    representative (g * b) = representative g * x true ∨
      representative (g * b) * x true = representative g :=
  by unfold representative; rw [locate_b]; cases h : (locate g).2 <;> simp [rep, h]

private def treeMap :
    skeleton →g SimpleGraph.mulCayley (Set.range (FreeGroup.of : Bool → Word)) where
  toFun := representative
  map_rel' := by
    intro g h e; obtain ⟨ne, t, ⟨i, rfl⟩, step⟩ := (SimpleGraph.mulCayley_adj' ..).mp e
    have go (v : GroupWord) (j : Bool) :
      (SimpleGraph.mulCayley (range (FreeGroup.of : Bool → Word))).Adj (representative v)
        (representative (v * letters j)) := by
      apply (SimpleGraph.mulCayley_adj' ..).mpr
      refine ⟨fun eq ↦ (adj_step v j).ne (rep_inj eq), x j, mem_range_self _, ?_⟩
      cases j
      · exact .inl (rep_a _).symm
      · rcases rep_b v with eq | eq
        · exact .inl eq.symm
        · exact .inr eq.symm
    rcases step with h | h
    · rw [← h]; exact go ..
    · rw [h]; exact (go ..).symm

/-- **The simple Cayley graph of an infinite cyclic factor and an involution is a tree.**

Let $a$ generate the infinite cyclic factor of $\mathbb Z*C_2$ and let $b$ be the nonidentity
element of the order-two factor. The simple undirected Cayley graph on $a,b$ is connected and
acyclic. Here parallel edges are forgotten; the interval graph has two edges between $g$ and
$gb$.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
theorem skeleton_tree : skeleton.IsTree :=
  ⟨skel_conn,
    (FreeGroupBasis.ofFreeGroup Bool).isTree_mulCayley.isAcyclic.comap treeMap rep_inj⟩

lemma neighbors (g h : GroupWord) :
    skeleton.Adj g h ↔ h = g * a ∨ h = g * a⁻¹ ∨ h = g * b := by
  constructor
  · intro e; obtain ⟨_, _, ⟨j, rfl⟩, s⟩ := (SimpleGraph.mulCayley_adj' ..).mp e; cases j
    · change g * a = h ∨ g = h * a at s; rcases s with w | w
      · exact .inl w.symm
      · exact .inr (.inl (eq_mul_inv_iff_mul_eq.mpr w.symm))
    · change g * b = h ∨ g = h * b at s; right; right; rcases s with w | w
      · exact w.symm
      · rw [w, mul_assoc, b_mul, mul_one]
  · rintro (rfl | rfl | rfl)
    · exact adj_step g false
    · have e := (adj_step (g * a⁻¹) false).symm
      change skeleton.Adj (g * a⁻¹ * a) _ at e; rwa [inv_mul_cancel_right] at e
    · exact adj_step g true

private lemma a_ne_b : a ≠ b := by
  intro e; have h := locate_a 1
  rw [e, locate_b, locate_one] at h
  exact (by decide : true ≠ false) (congrArg Prod.snd h)

private lemma a_ne_inv : a ≠ a⁻¹ := by
  intro e; have eq : a * a = 1 := (congrArg (· * a) e).trans (inv_mul_cancel a)
  have h := locate_a a; have la := locate_a 1; rw [one_mul, locate_one] at la
  rw [eq, locate_one, la] at h
  exact no_a2 false (by simpa using (congrArg Prod.fst h).symm)

private lemma inv_ne_b : a⁻¹ ≠ b := fun e ↦
  a_ne_b ((inv_inv a).symm.trans ((congrArg Inv.inv e).trans b_inv))

def ports (g : GroupWord) : Fin 3 → skeleton.neighborSet g :=
  ![⟨g * a, (neighbors ..).mpr (.inl rfl)⟩,
    ⟨g * a⁻¹, (neighbors ..).mpr (.inr (.inl rfl))⟩,
    ⟨g * b, (neighbors ..).mpr (.inr (.inr rfl))⟩]

lemma trivalent (g : GroupWord) : Nat.card (skeleton.neighborSet g) = 3 := by
  have inj : Injective (ports g) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact False.elim (a_ne_b (mul_left_cancel (congrArg Subtype.val eq)))
      | exact False.elim (a_ne_inv (mul_left_cancel (congrArg Subtype.val eq)))
      | exact False.elim (inv_ne_b (mul_left_cancel (congrArg Subtype.val eq)))
      | exact False.elim (a_ne_b (mul_left_cancel (congrArg Subtype.val eq.symm)))
      | exact False.elim (a_ne_inv (mul_left_cancel (congrArg Subtype.val eq.symm)))
      | exact False.elim (inv_ne_b (mul_left_cancel (congrArg Subtype.val eq.symm)))
  have sur : Surjective (ports g) := by
    rintro ⟨h, hh⟩
    rcases (neighbors ..).mp hh with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj, sur⟩).symm).trans (Nat.card_fin _)

open Monoid.Coprod in
lemma factor_marking :
    factorEquiv a = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)) ∧
      factorEquiv b = Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2)) :=
  ⟨factors_a, factors_b⟩

private def exponent : GroupWord →* Multiplicative ℤ :=
  (Monoid.Coprod.fst : Factors →* Multiplicative ℤ).comp factorEquiv.toMonoidHom

private lemma exponent_a : exponent a = Multiplicative.ofAdd (1 : ℤ) := by
  rw [exponent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, factor_marking.1,
    Monoid.Coprod.fst_apply_inl]

lemma rail_embeds (g : GroupWord) : Injective (fun n : ℤ ↦ g * a ^ n) := by
  intro i j e
  have h := congrArg exponent (mul_left_cancel e)
  rw [map_zpow, map_zpow, exponent_a] at h; have eq := congrArg Multiplicative.toAdd h
  change i • (1 : ℤ) = j • (1 : ℤ) at eq; simpa using eq

instance infiniteGroup : Infinite GroupWord :=
  Infinite.of_injective _ (rail_embeds 1)

def Link (e : GroupWord × Bool) (g h : GroupWord) : Prop :=
  (e.1 = g ∧ e.1 * letters e.2 = h) ∨ (e.1 = h ∧ e.1 * letters e.2 = g)

lemma neighbors_link (g h : GroupWord) : skeleton.Adj g h ↔ ∃ e, Link e g h := by
  constructor
  · rintro h; obtain ⟨_, _, ⟨i, rfl⟩, eq | eq⟩ := (SimpleGraph.mulCayley_adj' ..).mp h
    · exact ⟨(_, i), .inl ⟨rfl, eq⟩⟩
    · exact ⟨(_, i), .inr ⟨rfl, eq.symm⟩⟩
  · rintro ⟨⟨v, i⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adj_step ..
    · exact (adj_step ..).symm

private lemma invert_b_a : b * a ≠ 1 := fun eq ↦
  a_ne_b ((eq_inv_of_mul_eq_one_right eq).trans b_inv)

lemma doubled (e : GroupWord × Bool) (g : GroupWord) :
    Link e g (g * b) ↔ e = (g, true) ∨ e = (g * b, true) := by
  rcases e with ⟨h, i⟩; cases i
  · change ((h = g ∧ h * a = g * b) ∨ (h = g * b ∧ h * a = g)) ↔ _; constructor
    · rintro (⟨rfl, eq⟩ | ⟨rfl, eq⟩)
      · exact (a_ne_b (mul_left_cancel eq)).elim
      · rw [mul_assoc] at eq
        exact (invert_b_a (mul_left_cancel (eq.trans (mul_one _).symm))).elim
    · simp
  · change ((h = g ∧ h * b = g * b) ∨ (h = g * b ∧ h * b = g)) ↔ _
    simp only [Prod.mk.injEq, and_true]; constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, by rw [mul_assoc, b_mul, mul_one]⟩

lemma single (e : GroupWord × Bool) (g : GroupWord) :
    Link e g (g * a) ↔ e = (g, false) := by
  rcases e with ⟨h, i⟩; cases i
  · change ((h = g ∧ h * a = g * a) ∨ (h = g * a ∧ h * a = g)) ↔ _; constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, eq⟩)
      · rfl
      · rw [mul_assoc] at eq; have h := mul_left_cancel (eq.trans (mul_one _).symm)
        exact (a_ne_inv (eq_inv_of_mul_eq_one_left h)).elim
    · rintro ⟨⟩; exact .inl ⟨rfl, rfl⟩
  · change ((h = g ∧ h * b = g * a) ∨ (h = g * a ∧ h * b = g)) ↔ _; constructor
    · rintro (⟨rfl, eq⟩ | ⟨rfl, eq⟩)
      · exact (a_ne_b (mul_left_cancel eq).symm).elim
      · rw [mul_assoc] at eq
        exact
          (a_ne_b
              ((eq_inv_of_mul_eq_one_left
                    (mul_left_cancel (eq.trans (mul_one _).symm))).trans
                b_inv)).elim
    · simp

lemma pair_at (w : Word) : pairs (QuotientGroup.mk (eval (liftRail w))) = w := by
  rw [pairs_mk]; have h := locate_place (w, false)
  change locate (eval (liftRail w * 1)) = (w, false) at h; rw [mul_one] at h
  exact congrArg Prod.fst h

/-- **Two word layers describe the horizontal lines and involution steps of a Cayley graph.**

For $G=\mathbb Z*C_2=\langle a,b\mid b^2=1\rangle$, write a vertex as $(w,i)$ with $w$ in the
free group on $x_0,x_1$ and $i\in\{0,1\}$. The positive $a$-edge goes from $(w,i)$ to
$(wx_i,i)$. The positive $b$-edge goes from $(w,i)$ to $(w,1-i)$.

Source: Derived here for the Cayley graph posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.3,
Exercise 30, printed p. 82; the generator-edge convention is on p. 77. -/
lemma floor_steps (g : GroupWord) :
    floors (g * a) = ((floors g).1 * FreeGroup.of (floors g).2, (floors g).2) ∧
      floors (g * b) = ((floors g).1, !(floors g).2) :=
  ⟨locate_a g, locate_b g⟩

lemma group_bigon (g : GroupWord) : g * b * b = g ∧ g * b ≠ g :=
  ⟨by rw [mul_assoc, b_mul, mul_one], no_b⟩

lemma pair_eq (g h : GroupWord) :
    (QuotientGroup.mk g : Pairs) = QuotientGroup.mk h ↔ h = g ∨ h = g * b := by
  rw [← pairs.injective.eq_iff, pairs_mk, pairs_mk, sameRung]

lemma directed_shadow :
    (SimpleGraph.fromRel (MetaMathlibExt.directedCayleyGraph (range letters)).Adj).IsTree := by
  rw [MetaMathlibExt.fromRel_directedCayleyGraph_adj_eq_mulCayley]
  exact skeleton_tree

lemma countably_many_pairs : Countable Pairs ∧ Infinite Pairs := by
  refine ⟨pairs.countable_iff.mpr ?_, pairs.infinite_iff.mpr ?_⟩
  · exact Function.Injective.countable (FreeGroup.toWord_injective (α := Bool))
  · exact Infinite.of_surjective eval (PresentedGroup.mk_surjective rels)

end InvolutionRose
