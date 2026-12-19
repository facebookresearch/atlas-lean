/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocallyConstant.Basic
public import MathlibExt.Topology.Covering.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-! # Meridian winding and cyclic root covers of a complex affine arrangement

The winding coordinates remember the individual defining equations, even when all their zero
hyperplanes pass through the same point. Integer weights combine these coordinates into a cyclic
cover; their common divisor with the root degree determines its components. The typical ambient
space is a finite complex coordinate space, but only its complex normed vector space structure
is used. The cyclic cover below is unbranched: the hyperplanes themselves have been removed.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.1, Theorem 1.7, pp. 29–30 (positive winding generator), and §1.3,
  Proposition 1.33, pp. 61–62, and pp. 68–70 (lifting and monodromy). These supply background,
  not the arrangement calculations.
-/

public section

noncomputable section

open Complex Function Set Topology Metric Finset
open scoped unitInterval

namespace ArrangementRoots

variable {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure Arrangement (ι V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  form : ι → V →ᴬ[ℂ] ℂ
  onto : ∀ i, Surjective (form i)
  distinct : Injective (fun i ↦ (form i) ⁻¹' ({0} : Set ℂ))

namespace Arrangement

variable (A : Arrangement ι V)

def ofEquations (f : ι → V →ᴬ[ℂ] ℂ) (nonconst : ∀ i, ∃ p q, f i p ≠ f i q)
    (sep : Injective fun i ↦ (f i) ⁻¹' ({0} : Set ℂ)) : Arrangement ι V where
  form := f
  distinct := sep
  onto i t := by
    obtain ⟨p, q, h⟩ := nonconst i
    refine ⟨AffineMap.lineMap p q ((t - f i p) / (f i q - f i p)), ?_⟩
    rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]; field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring

section Geometry

variable [Finite ι]

abbrev Complement :=
  { x : V // ∀ i, A.form i x ≠ 0 }

private abbrev lerp (p q : V) (t : ℂ) :=
  AffineMap.lineMap p q t

omit [Finite ι] in
private lemma on_line (i : ι) (p q : V) (t : ℂ) :
    A.form i (lerp p q t) = t * (A.form i q - A.form i p) + A.form i p := by
  rw [lerp, ContinuousAffineMap.apply_lineMap]; simp [AffineMap.lineMap_apply_module]; ring

omit [Finite ι] in
private lemma bad_finite (s : Finset ι) (p q : V)
    (h : ∀ i ∈ s, A.form i p ≠ 0 ∨ A.form i q ≠ 0) :
    {t : ℂ | ∃ i ∈ s, A.form i (lerp p q t) = 0}.Finite := by
  let pole (i : ι) := -A.form i p / (A.form i q - A.form i p)
  apply (s.finite_toSet.image pole).subset
  rintro t ⟨i, hi, e⟩; refine ⟨i, hi, ?_⟩; rw [on_line] at e
  have hn : A.form i q - A.form i p ≠ 0 := by
    intro z; rw [z, mul_zero, zero_add] at e
    rcases h i hi with hp | hq
    · exact hp e
    · exact hq ((sub_eq_zero.mp z).trans e)
  exact (div_eq_iff hn).mpr (by linear_combination -e)

omit [Finite ι] in
private lemma avoid (D : Set V) (hd : D.Nonempty)
    (line : ∀ p ∈ D, ∀ q ∈ D, ∀ t, lerp p q t ∈ D) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ q ∈ D, A.form i q ≠ 0) : ∃ p ∈ D, ∀ i ∈ s, A.form i p ≠ 0 := by
  classical
    induction s using Finset.induction with
  | empty => obtain ⟨p, hp⟩ := hd; exact ⟨p, hp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨p, hp, ap⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    obtain ⟨q, hq, aq⟩ := h j (mem_insert_self ..)
    have hf :=
      A.bad_finite (insert j s) p q
        (fun i hi ↦ by
          rcases mem_insert.mp hi with rfl | hs
          · exact Or.inr aq
          · exact Or.inl (ap _ hs))
    obtain ⟨t, ht⟩ := hf.exists_notMem
    exact ⟨lerp p q t, line _ hp _ hq _, fun i hi eq ↦ ht ⟨i, hi, eq⟩⟩

private lemma complement_nonempty : Nonempty A.Complement := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨p, _, h⟩ :=
    A.avoid univ ⟨0, trivial⟩ (fun _ _ _ _ _ ↦ trivial) univ
      (fun i _ ↦ by obtain ⟨q, hq⟩ := A.onto i 1; exact ⟨q, trivial, hq ▸ one_ne_zero⟩)
  exact ⟨⟨p, fun i ↦ h i (mem_univ _)⟩⟩

private lemma base_joined (p q : A.Complement) : Joined p q := by
  classical
  let _ := Fintype.ofFinite ι
  let bad := {t : ℂ | ∃ i ∈ (univ : Finset ι), A.form i (lerp p.val q.val t) = 0}
  have hf : bad.Finite := A.bad_finite _ _ _ fun i _ ↦ Or.inl (p.property i)
  have h0 : (0 : ℂ) ∈ badᶜ := by rintro ⟨i, _, hi⟩; simp [lerp, p.property] at hi
  have h1 : (1 : ℂ) ∈ badᶜ := by rintro ⟨i, _, hi⟩; simp [lerp, q.property] at hi
  have pc :=
    Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) hf.countable
  let path := pc.joinedIn 0 h0 1 h1
  let c := path.somePath
  refine
    ⟨⟨⟨fun t ↦ ⟨lerp p.val q.val (c t), fun i e ↦ path.somePath_mem t ⟨i, mem_univ _, e⟩⟩,
          ?_⟩,
        ?_, ?_⟩⟩
  · apply Continuous.subtype_mk; simp only [lerp, AffineMap.lineMap_apply_module]; fun_prop
  · apply Subtype.ext; simp [c, lerp]
  · apply Subtype.ext; simp [c, lerp]

omit [Finite ι] in
private lemma witness (i j : ι) (ne : i ≠ j) : ∃ p, A.form i p = 0 ∧ A.form j p ≠ 0 := by
  by_contra! hn
  obtain ⟨a, ha⟩ := A.onto i 0; obtain ⟨b, hb⟩ := A.onto i 1
  let v := b - a
  have vi : (A.form i).contLinear v = 1 := by
    have e := (A.form i).map_vadd a v
    change A.form i (v + a) = _ + A.form i a at e; simpa [v, ha, hb] using e.symm
  have formula (p : V) : A.form j p = A.form i p * (A.form j).contLinear v := by
    let q := (-(A.form i p)) • v + p
    have ev (k : ι) : A.form k q = -A.form i p * (A.form k).contLinear v + A.form k p := by
      simpa [q, smul_eq_mul] using (A.form k).map_vadd p ((-(A.form i p)) • v)
    have hq : A.form i q = 0 := by rw [ev, vi]; ring
    have e := hn q hq; rw [ev] at e; linear_combination e
  have nz : (A.form j).contLinear v ≠ 0 := by
    obtain ⟨p, hp⟩ := A.onto j 1; intro h
    have e := formula p; rw [hp, h, mul_zero] at e; exact one_ne_zero e
  apply ne; apply A.distinct; ext p; change A.form i p = 0 ↔ A.form j p = 0
  rw [formula]; simp only [mul_eq_zero, nz, or_false]

private lemma clean_point (i : ι) : ∃ p, A.form i p = 0 ∧ ∀ j, j ≠ i → A.form j p ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let D := (A.form i) ⁻¹' ({0} : Set ℂ)
  obtain ⟨a, ha⟩ := A.onto i 0
  have line (p : V) (hp : p ∈ D) (q : V) (hq : q ∈ D) (t : ℂ) : lerp p q t ∈ D := by
    change A.form i p = 0 at hp; change A.form i q = 0 at hq
    change A.form i _ = 0; rw [on_line, hp, hq]; ring
  obtain ⟨p, hp, e⟩ :=
    A.avoid D ⟨a, ha⟩ line (univ.erase i)
      (fun j hj ↦ A.witness i j (Ne.symm (mem_erase.mp hj).1))
  exact ⟨p, hp, fun j hj ↦ e j (mem_erase.mpr ⟨hj, mem_univ _⟩)⟩

/-! ## Simultaneous logarithms and translations by periods -/

private abbrev τ : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

private lemma τ_ne : τ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

private lemma period_exp (n : ℤ) : exp (n * τ) = 1 := by
  exact Complex.exp_int_mul_two_pi_mul_I n

abbrev Logs :=
  Function.Pullback (fun x : A.Complement ↦ fun i ↦ A.form i x.val)
    (fun l : ι → ℂ ↦ fun i ↦ exp (l i))

omit [Finite ι] in
private lemma log_spec (z : A.Logs) (i : ι) : exp (z.val.2 i) = A.form i z.val.1.val :=
  (congrFun z.property i).symm

private abbrev down (z : A.Logs) :=
  z.val.1

private abbrev logs (z : A.Logs) :=
  z.val.2

private def initial (x : A.Complement) : A.Logs :=
  ⟨(x, fun i ↦ log (A.form i x.val)), funext fun i ↦ (exp_log (x.property i)).symm⟩

private def shift (k : ι → ℤ) (z : A.Logs) : A.Logs :=
  ⟨(A.down z, fun i ↦ k i * τ + A.logs z i), funext fun i ↦ by
    change A.form i z.val.1.val = exp (_ + _)
    rw [exp_add, period_exp, one_mul, A.log_spec]⟩

omit [Finite ι] in
private lemma shift_cont (k : ι → ℤ) : Continuous (A.shift k) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
  apply continuous_pi; intro i
  exact
    continuous_const.add
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

omit [Finite ι] in
private lemma shift_add (k l : ι → ℤ) (z : A.Logs) :
    A.shift (k + l) z = A.shift k (A.shift l z) := by
  refine Subtype.ext (Prod.ext ?_ ?_); · rfl
  funext i; change (((k i + l i : ℤ) : ℂ) * τ + _) = _
  push_cast; change _ = k i * τ + (l i * τ + _); ring

omit [Finite ι] in
private lemma shift_zero (z : A.Logs) : A.shift 0 z = z := by
  refine Subtype.ext (Prod.ext ?_ ?_); · rfl
  funext i; change ((0 : ℤ) : ℂ) * τ + _ = _; simp

omit [Finite ι] in
private lemma same_fiber (z w : A.Logs) (h : A.down z = A.down w) : ∃ k, A.shift k z = w := by
  classical
  have e (i : ι) : exp (A.logs w i) = exp (A.logs z i) :=
    (A.log_spec w i).trans
      ((congrArg (fun x : A.Complement ↦ A.form i x.val) h.symm).trans (A.log_spec z i).symm)
  have ex (i : ι) : ∃ m : ℤ, A.logs w i = m * τ + A.logs z i := by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (e i)
    exact ⟨m, by unfold τ; linear_combination hm⟩
  choose k hk using ex; exact ⟨k, Subtype.ext (Prod.ext h (funext fun i ↦ (hk i).symm))⟩

private def turn (r : ℝ) (t : unitInterval) : ℂ :=
  r * exp ((t : ℝ) * τ)

private lemma turn_zero (r : ℝ) : turn r 0 = r := by simp [turn]

private lemma turn_one (r : ℝ) : turn r 1 = r := by simp [turn, τ]

private lemma norm_turn {r : ℝ} (hr : 0 < r) (t : unitInterval) : ‖turn r t‖ = r := by
  simp [turn, Complex.norm_exp, τ, mul_assoc, abs_of_pos hr]

/-! ## Transverse circles and independent period changes -/

private lemma circle_data [DecidableEq ι] (i : ι) :
    ∃ p q : V, A.form i p = 0 ∧ A.form i q = 1 ∧ (∀ j, j ≠ i → A.form j p ≠ 0) ∧
      ∃ r : ℝ, 0 < r ∧ (∀ z : ℂ, ‖z‖ ≤ r → ∀ j, j ≠ i → A.form j (lerp p q z) ≠ 0) ∧
      ∃ L : C(unitInterval, A.Logs), (∀ t, (A.down (L t)).val = lerp p q (turn r t)) ∧
        A.down (L 1) = A.down (L 0) ∧
        ∀ j, A.logs (L 1) j - A.logs (L 0) j = if j = i then τ else 0 := by
  classical
  obtain ⟨p, hp, clean⟩ := A.clean_point i; obtain ⟨q, hq⟩ := A.onto i 1
  let f (j : ι) (z : ℂ) := A.form j (lerp p q z)
  have cf (j : ι) : Continuous (f j) := by
    have c : Continuous (fun z : ℂ ↦ lerp p q z) := by
      simp only [lerp, AffineMap.lineMap_apply_module]; fun_prop
    exact (A.form j).continuous.comp c
  have fi (z : ℂ) : f i z = z := by simp [f, A.on_line, hp, hq]
  let g (j : ι) (z : ℂ) := f j z / A.form j p
  have cg (j : ι) : Continuous (g j) := (cf j).div_const _
  have lo : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : ι, j ≠ i → g j z ∈ slitPlane := by
    apply Filter.eventually_all.mpr; intro j; by_cases e : j = i
    · exact Filter.Eventually.of_forall fun _ h ↦ (h e).elim
    · have h0 : g j 0 ∈ slitPlane := by simp [g, f, lerp, clean j e]
      exact
        ((cg j).continuousAt (x := 0)).eventually (isOpen_slitPlane.mem_nhds h0) |>.mono
          fun _ h _ ↦ h
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp lo
  let r := ε / 2; have hr : 0 < r := half_pos hε
  have disk (z : ℂ) (hz : ‖z‖ ≤ r) (j : ι) (hj : j ≠ i) : f j z ≠ 0 := by
    have hz' : z ∈ ball 0 ε := by
      rw [mem_ball, dist_zero_right]; exact hz.trans_lt (half_lt_self hε)
    have h := slitPlane_ne_zero (he hz' j hj)
    intro e; exact h (by simp [g, e])
  have ct : Continuous (turn r) := by unfold turn; fun_prop
  have slit (t : unitInterval) (j : ι) (h : j ≠ i) : g j (turn r t) ∈ slitPlane := by
    apply he _ j h; rw [mem_ball, dist_zero_right, norm_turn hr]; exact half_lt_self hε
  have nf (t : unitInterval) (j : ι) : f j (turn r t) ≠ 0 := by
    by_cases e : j = i
    · subst j; rw [fi, turn]; exact mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
    · intro h; have hn := slitPlane_ne_zero (slit t j e); exact hn (by simp [g, h])
  let x : C(unitInterval, A.Complement) :=
    ⟨fun t ↦ ⟨lerp p q (turn r t), nf t⟩, by
      apply Continuous.subtype_mk
      simp only [lerp, AffineMap.lineMap_apply_module]; fun_prop⟩
  let l (t : unitInterval) (j : ι) :=
    if j = i then log (r : ℂ) + (t : ℝ) * τ else log (A.form j p) + log (g j (turn r t))
  have cl : Continuous l := by
    apply continuous_pi; intro j; by_cases e : j = i
    · simp only [l, ite_eq_left e]; fun_prop
    · simp only [l, ite_eq_right e]; apply continuous_const.add
      apply continuous_iff_continuousAt.mpr
      intro t; have hl := (continuousAt_clog (slit t j e)).comp (cg j).continuousAt
      exact hl.comp ct.continuousAt
  have el (t : unitInterval) (j : ι) : exp (l t j) = A.form j (x t).val := by
    change _ = f j (turn r t); by_cases e : j = i
    · subst j; rw [fi]
      simp [l, turn, exp_add, exp_log (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne')]
    · simp only [l, ite_eq_right e, exp_add, exp_log (clean j e),
        exp_log (slitPlane_ne_zero (slit t j e))]
      dsimp only [g]; field_simp [clean j e]
  let L : C(unitInterval, A.Logs) :=
    ⟨fun t ↦ ⟨(x t, l t), funext fun i ↦ (el t i).symm⟩, (x.continuous.prodMk cl).subtype_mk _⟩
  refine ⟨p, q, hp, hq, clean, r, hr, disk, L, fun _ ↦ rfl, Subtype.ext ?_, ?_⟩
  · change lerp p q (turn r 1) = lerp p q (turn r 0); rw [turn_one, turn_zero]
  · intro j; change l 1 j - l 0 j = _; by_cases e : j = i <;> simp [l, e, turn_zero, turn_one]

private abbrev NZ :=
  { z : ℂ // z ≠ 0 }

private abbrev ex (t : ℂ) : NZ :=
  ⟨exp t, exp_ne_zero t⟩

private def coord (i : ι) : C(A.Complement, NZ) :=
  ⟨fun x ↦ ⟨A.form i x.val, x.property i⟩,
    ((A.form i).continuous.comp continuous_subtype_val).subtype_mk _⟩

private lemma reach (z : A.Logs) (y : A.Complement) :
    ∃ w : A.Logs, A.down w = y ∧ Joined z w := by
  let c := (A.base_joined (A.down z) y).somePath
  let d (i : ι) := (A.coord i).comp c.toContinuousMap
  have ini (i : ι) : d i 0 = ex (A.logs z i) :=
    Subtype.ext (by change A.form i (c 0).val = _; rw [c.source]; exact (A.log_spec z i).symm)
  let L (i : ι) := Complex.isCoveringMap_exp.liftPath (d i) (A.logs z i) (ini i)
  have hl (t : unitInterval) (i : ι) : exp (L i t) = A.form i (c t).val :=
    congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftPath_lifts (d i) _ (ini i)) t)
  let Z : C(unitInterval, A.Logs) :=
    ⟨fun t ↦ ⟨(c t, fun i ↦ L i t), funext fun i ↦ (hl t i).symm⟩,
      (c.continuous.prodMk (continuous_pi fun i ↦ (L i).continuous)).subtype_mk _⟩
  refine ⟨Z 1, c.target, ⟨⟨Z, Subtype.ext (Prod.ext c.source ?_), rfl⟩⟩⟩
  exact funext fun i ↦ Complex.isCoveringMap_exp.liftPath_zero (d i) _ (ini i)

omit [Finite ι] in
private lemma shift_comm (k l : ι → ℤ) (z : A.Logs) :
    A.shift k (A.shift l z) = A.shift l (A.shift k z) := by
  rw [← shift_add, add_comm, shift_add]

private lemma basis_join [DecidableEq ι] (i : ι) (x : A.Logs) :
    Joined x (A.shift (Pi.single i 1) x) := by
  obtain ⟨_, _, _, _, _, _, _, _, L, _, e, he⟩ := A.circle_data i
  have h : L 1 = A.shift (Pi.single i 1) (L 0) := by
    refine Subtype.ext (Prod.ext e (funext fun j ↦ ?_))
    change A.logs (L 1) j = _ * τ + A.logs (L 0) j
    have hj := he j; by_cases hj' : j = i <;> simp [hj'] at hj ⊢ <;> linear_combination hj
  have c : Joined (L 0) (A.shift (Pi.single i 1) (L 0)) := ⟨⟨L, rfl, h⟩⟩
  obtain ⟨w, hw, path⟩ := A.reach (L 0) (A.down x)
  obtain ⟨k, hk⟩ := A.same_fiber w x hw
  have d := path.symm.trans (c.trans (path.map (A.shift_cont (Pi.single i 1))))
  rw [← hk, A.shift_comm (Pi.single i 1) k]; exact d.map (A.shift_cont k)

private lemma all_join (x : A.Logs) (k : ι → ℤ) : Joined x (A.shift k x) := by
  classical
  let _ := Fintype.ofFinite ι
  let S : AddSubgroup (ι → ℤ) :=
    { carrier := {k | Joined x (A.shift k x)}
      zero_mem' := by change Joined x (A.shift 0 x); rw [shift_zero]
      add_mem' := by
        intro a b ha hb; change Joined x (A.shift (a + b) x); rw [shift_add]
        exact ha.trans (hb.map (A.shift_cont a))
      neg_mem' := by
        intro a ha; change Joined x (A.shift (-a) x)
        have q := (show Joined x (A.shift a x) from ha).symm.map (A.shift_cont (-a))
        simpa only [← shift_add, neg_add_cancel, shift_zero] using q }
  change k ∈ S; rw [← Finset.univ_sum_single k]; apply S.sum_mem; intro i _
  have h : Pi.single i 1 ∈ S := A.basis_join i x
  convert S.zsmul_mem h (k i) using 1
  ext j; by_cases e : j = i <;> simp [e]

instance log_pathConnected : PathConnectedSpace A.Logs := by
  obtain ⟨x⟩ := A.complement_nonempty
  refine ⟨⟨A.initial x⟩, fun z w ↦ ?_⟩
  obtain ⟨z', hz, c⟩ := A.reach z (A.down w); obtain ⟨k, hk⟩ := A.same_fiber z' w hz
  exact hk ▸ c.trans (A.all_join z' k)

/-! ## Integer winding of the affine coordinates -/

private abbrev baseLog (z : NZ) : ex ⁻¹' { z } :=
  ⟨log z.val, Subtype.ext (exp_log z.property)⟩

private def windingIso (z : NZ) : FundamentalGroup NZ z ≃* Multiplicative ℤ :=
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (baseLog z)).trans
    (MulOpposite.opMulEquiv.symm.trans (AddSubgroup.zmultiplesEquivInt τ_ne).toMultiplicative)

private def scalarWind {X : Type*} [TopologicalSpace X] (f : C(X, NZ)) (x : X) :
    FundamentalGroup X x →* Multiplicative ℤ :=
  (windingIso (f x)).toMonoidHom.comp (FundamentalGroup.map f x)

private lemma calibrated {X : Type*} [TopologicalSpace X] (f : C(X, NZ)) {x : X}
    (c : Path x x) (l : C(unitInterval, ℂ)) (el : ∀ t, exp (l t) = (f (c t)).val) (k : ℤ)
    (hk : l 1 = k * τ + l 0) : (scalarWind f x (.of (.mk c))).toAdd = k := by
  let e : ex ⁻¹' {f x} :=
    ⟨l 0, Subtype.ext ((el 0).trans (congrArg (fun y ↦ (f y).val) c.source))⟩
  let p := c.map f.continuous
  let g : AddSubgroup.zmultiples τ := ⟨k • τ, AddSubgroup.zsmul_mem_zmultiples _ _⟩
  have lift : ex ∘ l = p := funext fun t ↦ Subtype.ext (el t)
  have endpoint : l 1 = Multiplicative.ofAdd g • e.val := by
    change l 1 = k • τ + l 0
    simpa only [zsmul_eq_mul] using hk
  have h :=
    Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_mk_eq (e := e)
      lift rfl endpoint
  change
    (AddSubgroup.zmultiplesEquivInt τ_ne)
        ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (baseLog (f x))
            (.of (.mk p))).unop.toAdd) =
      _
  rw [Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv_eq (baseLog (f x)) e]
  change
    (AddSubgroup.zmultiplesEquivInt τ_ne)
        ((Complex.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e
            (.of (.mk p))).unop.toAdd) =
      _
  rw [h]; exact AddSubgroup.zmultiplesEquivInt_apply_zsmul τ_ne k

private lemma monodromy_log {X : Type*} [TopologicalSpace X] (f : C(X, NZ)) {x : X}
    (c : Path x x) (l : C(unitInterval, ℂ)) (h : ∀ t, exp (l t) = (f (c t)).val) :
    l 1 - l 0 = ((scalarWind f x (.of (.mk c))).toAdd : ℂ) * τ := by
  have eq : exp (l 1) = exp (l 0) := by rw [h, h, c.source, c.target]
  obtain ⟨k, e⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  rw [calibrated f c l h k (by unfold τ; linear_combination e)]
  unfold τ; linear_combination e

def winding (x : A.Complement) : FundamentalGroup A.Complement x →* (ι → Multiplicative ℤ) :=
  MonoidHom.pi fun i ↦ scalarWind (A.coord i) x

omit [Finite ι] in
lemma winding_log {x : A.Complement} (c : Path x x) (i : ι) (l : C(unitInterval, ℂ))
    (h : ∀ t, exp (l t) = A.form i (c t).val) :
    l 1 - l 0 = ((A.winding x (.of (.mk c)) i).toAdd : ℂ) * (2 * Real.pi * Complex.I) :=
  monodromy_log (A.coord i) c l h

omit [Finite ι] in
private lemma wind_of_logPath (z : A.Logs) (k : ι → ℤ) (c : Path z (A.shift k z)) :
    ∃ g : FundamentalGroup A.Complement (A.down z), ∀ i, (A.winding _ g i).toAdd = k i := by
  let f : C(A.Logs, A.Complement) := ⟨A.down, continuous_fst.comp continuous_subtype_val⟩
  let p : Path (A.down z) (A.down z) := c.map f.continuous
  refine ⟨.of (.mk p), fun i ↦ ?_⟩
  let l : C(unitInterval, ℂ) :=
    ⟨fun t ↦ A.logs (c t) i,
      (continuous_apply i).comp
        (continuous_snd.comp (continuous_subtype_val.comp c.continuous))⟩
  apply calibrated (A.coord i) p l (fun t ↦ A.log_spec (c t) i)
  change A.logs (c 1) i = _ + A.logs (c 0) i; rw [c.source, c.target]; rfl

/-- **Loops in an arrangement complement realize all integer meridian windings.**

Take finitely many nonconstant continuous complex affine forms on a complex normed vector space
with distinct zero hyperplanes, and remove those hyperplanes. At every basepoint in the
complement, the homomorphism sending a loop class to the windings of the individual defining
affine forms maps onto the full integer lattice indexed by the hyperplanes. Linear independence
of the forms and general position of their zero sets are not required. Surjectivity does not
assert that the winding vector determines the loop class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive circle generator), as
background. The simultaneous winding image is derived here. -/
theorem winding_surjective (x : A.Complement) : Surjective (A.winding x) := by
  intro k; let z := A.initial x; let a (i : ι) := (k i).toAdd
  obtain ⟨g, hg⟩ := A.wind_of_logPath z a (A.all_join z a).somePath
  exact ⟨g, funext fun i ↦ Multiplicative.toAdd.injective (hg i)⟩

/-- **A small transverse meridian winds once about exactly one affine hyperplane.**

Let a finite family of distinct complex affine hyperplanes be given by nonconstant continuous
affine forms on a complex normed vector space. On each hyperplane one can choose a point $p$
lying on no other one, and a transverse complex coordinate $z$ normalized so that the chosen
defining form equals $z$. Some closed coordinate disk around zero misses all the other
hyperplanes. Its counterclockwise boundary has winding $+1$ under the chosen form and zero
under every other form.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive circle generator), as
background. The transverse meridians are constructed here. -/
theorem positive_meridian [DecidableEq ι] (i : ι) :
    ∃ p q : V, A.form i p = 0 ∧ A.form i q = 1 ∧ (∀ j, j ≠ i → A.form j p ≠ 0) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ z : ℂ, ‖z‖ ≤ r → ∀ j, j ≠ i → A.form j (AffineMap.lineMap p q z) ≠ 0) ∧
        ∃ x : A.Complement, ∃ c : Path x x,
          (∀ t, (c t).val = AffineMap.lineMap p q
            ((r : ℂ) * exp ((t : ℝ) * (2 * Real.pi * Complex.I)))) ∧
          ∀ j, (A.winding x (.of (.mk c)) j).toAdd = if j = i then 1 else 0 := by
  obtain ⟨p, q, hp, hq, hclean, r, hr, disk, L, trace, hbase, hlog⟩ := A.circle_data i
  let c : Path (A.down (L 0)) (A.down (L 0)) :=
    ⟨⟨fun t ↦ A.down (L t), continuous_fst.comp (continuous_subtype_val.comp L.continuous)⟩,
      rfl, hbase⟩
  refine ⟨p, q, hp, hq, hclean, r, hr, disk, _, c, trace, fun j ↦ ?_⟩
  let l : C(unitInterval, ℂ) :=
    ⟨fun t ↦ A.logs (L t) j,
      (continuous_apply j).comp
        (continuous_snd.comp (continuous_subtype_val.comp L.continuous))⟩
  apply calibrated (A.coord j) c l (fun t ↦ A.log_spec (L t) j)
  have h := hlog j; change A.logs (L 1) j = _ * τ + A.logs (L 0) j
  split_ifs with e <;> simp [e] at h ⊢ <;> linear_combination h

end Geometry

variable [Fintype ι]

/-! ## Integral weights and their common divisor with the degree -/

@[expose] def divisor (d : ℕ) (a : ι → ℤ) : ℕ :=
  d.gcd ((univ.gcd a).natAbs)

lemma dvd_divisor (d t : ℕ) (a : ι → ℤ) : t ∣ divisor d a ↔ t ∣ d ∧ ∀ i, (t : ℤ) ∣ a i := by
  simp [divisor, Nat.dvd_gcd_iff, ← Int.natCast_dvd, Finset.dvd_gcd_iff]

private lemma div_data (d : ℕ) (a : ι → ℤ) : divisor d a ∣ d ∧ ∀ i, (divisor d a : ℤ) ∣ a i :=
  (dvd_divisor ..).mp (dvd_refl _)

private lemma gpos (d : ℕ) [NeZero d] (a : ι → ℤ) : 0 < divisor d a :=
  Nat.pos_of_dvd_of_pos (div_data d a).1 (Nat.pos_of_ne_zero (NeZero.ne d))

private abbrev reduced (d : ℕ) (a : ι → ℤ) (i : ι) :=
  a i / (divisor d a : ℤ)

private abbrev sheets (d : ℕ) (a : ι → ℤ) :=
  d / divisor d a

private lemma sheets_g (d : ℕ) (a : ι → ℤ) : sheets d a * divisor d a = d :=
  Nat.div_mul_cancel (div_data d a).1

private lemma red_g (d : ℕ) (a : ι → ℤ) (i : ι) : reduced d a i * divisor d a = a i :=
  Int.ediv_mul_cancel ((div_data d a).2 i)

private lemma spos (d : ℕ) [NeZero d] (a : ι → ℤ) : 0 < sheets d a :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) (div_data d a).1) (gpos d a)

private lemma bezout (d : ℕ) (a : ι → ℤ) :
    ∃ k : ℤ, ∃ v : ι → ℤ, (divisor d a : ℤ) = d * k + ∑ i, a i * v i := by
  let h := univ.gcd a
  obtain ⟨v, hv⟩ := Finset.gcd_eq_sum_mul univ a
  have e := Int.gcd_eq_gcd_ab (d : ℤ) h
  refine ⟨Int.gcdA d h, fun i ↦ v i * Int.gcdB d h, ?_⟩
  change (((d : ℤ).gcd h : ℕ) : ℤ) = _; rw [e]; congr 1
  change (univ.gcd a) * _ = _; rw [hv, Finset.sum_mul]; apply Finset.sum_congr rfl
  intro i _; ring

private lemma primitive (d : ℕ) [NeZero d] (a : ι → ℤ) :
    ∃ k : ℤ, ∃ v : ι → ℤ, 1 = (sheets d a : ℤ) * k + ∑ i, reduced d a i * v i := by
  obtain ⟨k, v, h⟩ := bezout d a; refine ⟨k, v, ?_⟩
  apply mul_right_cancel₀ (show (divisor d a : ℤ) ≠ 0 by exact_mod_cast (gpos d a).ne')
  rw [one_mul, add_mul, Finset.sum_mul]; apply h.trans; congr 1
  · rw [mul_right_comm, ← Nat.cast_mul, sheets_g]
  · apply Finset.sum_congr rfl; intro i _; rw [mul_right_comm, red_g]

/-! ## Weighted equations and labels of their roots -/

private def unitCoord (i : ι) : C(A.Complement, ℂˣ) :=
  ⟨(unitsHomeomorphNeZero (G₀ := ℂ)).symm ∘ A.coord i,
    unitsHomeomorphNeZero.symm.continuous.comp (A.coord i).continuous⟩

def product (a : ι → ℤ) : C(A.Complement, ℂˣ) :=
  ⟨fun x ↦ ∏ i, A.unitCoord i x ^ a i,
    continuous_finsetProd _ fun i _ ↦ (A.unitCoord i).continuous.zpow _⟩

lemma product_value (a : ι → ℤ) (x : A.Complement) :
    (A.product a x : ℂ) = ∏ i, A.form i x.val ^ a i := by
  change ((∏ i, A.unitCoord i x ^ a i : ℂˣ) : ℂ) = _; rw [Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val]; apply Finset.prod_congr rfl
  intro i _
  exact
    congrArg (fun z : ℂ ↦ z ^ a i)
      (congrArg Subtype.val (unitsHomeomorphNeZero.apply_symm_apply (A.coord i x)))

private lemma prod_power (a : ι → ℤ) (g : ℕ) (x : A.Complement) :
    A.product a x ^ g = A.product (fun i ↦ a i * (g : ℤ)) x := by
  change (∏ i, _ : ℂˣ) ^ g = ∏ i, _; rw [← Finset.prod_pow]; apply Finset.prod_congr rfl
  intro i _; rw [zpow_mul, zpow_natCast]

private lemma reduced_product (d : ℕ) (a : ι → ℤ) (x : A.Complement) :
    A.product (reduced d a) x ^ divisor d a = A.product a x := by
  rw [A.prod_power]
  simp only [red_g]

abbrev Root (d : ℕ) (a : ι → ℤ) :=
  Function.Pullback (A.product a) (fun y : ℂˣ ↦ y ^ d)

private def chartGraph {X : Type*} [TopologicalSpace X] (f : C(X, ℂˣ)) :
    { z : X × ℂˣ // f z.1 = z.2 } ≃ₜ X where
  toFun z := z.val.1
  invFun x := ⟨(x, f x), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk f.continuous).subtype_mk _

private lemma pull_cover {X : Type*} [TopologicalSpace X] (f : C(X, ℂˣ)) (d : ℕ) [NeZero d] :
    IsCoveringMap (Function.Pullback.fst (f := f) (g := fun y : ℂˣ ↦ y ^ d)) :=
  (((Homeomorph.refl X).isCoveringMap.prodMap
            (Complex.isQuotientCoveringMap_npow d).isCoveringMap).restrictPreimage
        {z | f z.1 = z.2}).homeomorph_comp
    (chartGraph f)

theorem root_covering (d : ℕ) [NeZero d] (a : ι → ℤ) :
    IsCoveringMap (Function.Pullback.fst : A.Root d a → A.Complement) :=
  pull_cover (A.product a) d

private lemma rootTag_mem {d : ℕ} {a : ι → ℤ} (z : A.Root d a) :
    z.snd ^ sheets d a / A.product (reduced d a) z.fst ∈ rootsOfUnity (divisor d a) ℂ := by
  change (_ / _) ^ divisor d a = (1 : ℂˣ); rw [div_pow, ← pow_mul, sheets_g, reduced_product]
  exact div_eq_one.mpr z.property.symm

def tag {d : ℕ} {a : ι → ℤ} (z : A.Root d a) : rootsOfUnity (divisor d a) ℂ :=
  ⟨z.snd ^ sheets d a / A.product (reduced d a) z.fst, A.rootTag_mem z⟩

lemma tag_value {d : ℕ} {a : ι → ℤ} (z : A.Root d a) :
    (A.tag z).val =
      z.snd ^ (d / divisor d a) / A.product (fun i ↦ a i / (divisor d a : ℤ)) z.fst :=
  by rfl

private lemma tag_cont (d : ℕ) (a : ι → ℤ) : Continuous (A.tag (d := d) (a := a)) := by
  apply Continuous.subtype_mk
  exact
    ((continuous_snd.comp continuous_subtype_val).pow _).div'
      ((A.product _).continuous.comp (continuous_fst.comp continuous_subtype_val))

private lemma tag_discrete (d : ℕ) [NeZero d] (a : ι → ℤ) :
    DiscreteTopology (rootsOfUnity (divisor d a) ℂ) := by
  let _ : NeZero (divisor d a) := ⟨(gpos d a).ne'⟩
  infer_instance

lemma tag_locallyConstant (d : ℕ) [NeZero d] (a : ι → ℤ) :
    IsLocallyConstant (A.tag (d := d) (a := a)) := by
  let _ := tag_discrete d a
  exact (IsLocallyConstant.iff_continuous _).mpr (A.tag_cont d a)

private abbrev eu (z : ℂ) : ℂˣ :=
  Units.mk0 (exp z) (exp_ne_zero z)

private lemma eu_add (z w : ℂ) : eu (z + w) = eu z * eu w :=
  Units.ext (exp_add ..)

private lemma eu_log (y : ℂˣ) : eu (log y) = y :=
  Units.ext (exp_log y.ne_zero)

private lemma eu_zmul (z : ℂ) (n : ℤ) : eu (n * z) = eu z ^ n := by
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]; exact Complex.exp_int_mul ..

private lemma eu_nmul (z : ℂ) (n : ℕ) : eu (n * z) = eu z ^ n := by
  apply Units.ext
  exact Complex.exp_nat_mul ..

private def dot (a : ι → ℤ) (z : A.Logs) : ℂ :=
  ∑ i, (a i : ℂ) * A.logs z i

private lemma dot_cont (a : ι → ℤ) : Continuous (A.dot a) := by
  apply continuous_finsetSum
  intro i _
  exact
    continuous_const.mul
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))

private lemma eu_dot (a : ι → ℤ) (z : A.Logs) : eu (A.dot a z) = A.product a (A.down z) := by
  apply Units.ext; rw [A.product_value]; change exp (∑ i, _) = _; rw [Complex.exp_sum]
  apply Finset.prod_congr rfl; intro i _; rw [Complex.exp_int_mul, A.log_spec]

private lemma dot_shift (a k : ι → ℤ) (z : A.Logs) :
    A.dot a (A.shift k z) = A.dot a z + ((∑ i, a i * k i : ℤ) : ℂ) * τ := by
  unfold dot; push_cast; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; change (a i : ℂ) * (k i * τ + A.logs z i) = _; ring

private def scaled (a : ι → ℤ) (t : ℂˣ) : C(A.Complement, ℂˣ) :=
  ⟨fun x ↦ t * A.product a x, continuous_const.mul (A.product a).continuous⟩

private abbrev Model (d : ℕ) (a : ι → ℤ) (t : ℂˣ) :=
  Function.Pullback (A.scaled a t) (fun y : ℂˣ ↦ y ^ d)

private def imageLog (a : ι → ℤ) (t : ℂˣ) (z : A.Logs) : ℂ :=
  log t + A.dot a z

private def rootFromLogs (d : ℕ) [NeZero d] (a : ι → ℤ) (t : ℂˣ) : C(A.Logs, A.Model d a t) where
  toFun
    z :=
    ⟨(A.down z, eu (A.imageLog a t z / d)),
      by
      change t * A.product a _ = eu (_ / _) ^ d
      rw [← eu_nmul,
        show (d : ℂ) * (A.imageLog a t z / d) = A.imageLog a t z by
          field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d],
        imageLog, eu_add, eu_log, eu_dot]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Units.continuous_iff.mpr
    constructor
    · exact Complex.continuous_exp.comp ((continuous_const.add (A.dot_cont a)).div_const _)
    · have h : Continuous (fun z : A.Logs ↦ exp (A.imageLog a t z / d)) :=
        Complex.continuous_exp.comp ((continuous_const.add (A.dot_cont a)).div_const _)
      exact h.inv₀ fun _ ↦ exp_ne_zero _

private lemma image_surj (d : ℕ) [NeZero d] (a : ι → ℤ) (t : ℂˣ)
    (primitive : ∃ k : ℤ, ∃ v : ι → ℤ, 1 = (d : ℤ) * k + ∑ i, a i * v i) :
    Surjective (A.rootFromLogs d a t) := by
  obtain ⟨k, v, hk⟩ := primitive; intro y; let z := A.initial y.fst; let L := log y.snd.val
  have eq : eu ((d : ℂ) * L) = eu (A.imageLog a t z) := by
    rw [eu_nmul, imageLog, eu_add, eu_dot, eu_log t, show eu L = y.snd from eu_log _]
    exact y.property.symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Units.val eq)
  let f (i : ι) := m * v i
  refine ⟨A.shift f z, Subtype.ext (Prod.ext ?_ ?_)⟩; · rfl
  change eu (A.imageLog a t (A.shift f z) / d) = y.snd
  have es : (∑ i, a i * f i) = m * (∑ i, a i * v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; dsimp [f]; ring
  have em : ((d : ℂ) * L) = A.imageLog a t z + m * τ := hm
  have eb : (1 : ℂ) = (d : ℂ) * k + ((∑ i, a i * v i : ℤ) : ℂ) := by exact_mod_cast hk
  have h : A.imageLog a t (A.shift f z) / d = L - ((m * k : ℤ) : ℂ) * τ := by
    apply (div_eq_iff (show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)).mpr
    rw [imageLog, dot_shift, es, Int.cast_mul, Int.cast_mul]; unfold imageLog at em
    linear_combination -em - (m : ℂ) * τ * eb
  rw [h]; apply Units.ext; change exp (L - ((m * k : ℤ) : ℂ) * τ) = _
  rw [exp_sub, period_exp, div_one]; exact exp_log y.snd.ne_zero

lemma tag_eq_iff {d : ℕ} {a : ι → ℤ} (z : A.Root d a) (η : rootsOfUnity (divisor d a) ℂ) :
    A.tag z = η ↔
      z.snd ^ (d / divisor d a) = η.val * A.product (fun i ↦ a i / (divisor d a : ℤ)) z.fst :=
  by rw [← Subtype.coe_inj, tag_value]; exact div_eq_iff_eq_mul

/-! ## Identifying the components with reduced power covers -/

private def sectorModel {d : ℕ} {a : ι → ℤ} (η : rootsOfUnity (divisor d a) ℂ) :
    { z : A.Root d a // A.tag z = η } ≃ₜ A.Model (sheets d a) (reduced d a) η.val where
  toFun z := ⟨z.val.val, ((A.tag_eq_iff z.val η).mp z.property).symm⟩
  invFun
    z := by
    have eq : η.val * A.product (reduced d a) z.fst = z.snd ^ sheets d a := z.property
    have r : A.product a z.fst = z.snd ^ d := by
      have h := congrArg (fun v : ℂˣ ↦ v ^ (divisor d a)) eq
      change (_ * _) ^ _ = (_ ^ _) ^ _ at h
      rw [mul_pow, show η.val ^ (divisor d a) = 1 from η.property, one_mul, reduced_product, ←
        pow_mul, sheets_g] at h
      exact h
    exact ⟨⟨z.val, r⟩, (A.tag_eq_iff _ η).mpr eq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma tag_pathConnected (d : ℕ) [NeZero d] (a : ι → ℤ) (η : rootsOfUnity (divisor d a) ℂ) :
    PathConnectedSpace { z : A.Root d a // A.tag z = η } := by
  let _ : NeZero (sheets d a) := ⟨(spos d a).ne'⟩
  have h := A.image_surj (sheets d a) (reduced d a) η.val (primitive d a)
  have : PathConnectedSpace (A.Model (sheets d a) (reduced d a) η.val) :=
    h.pathConnectedSpace (A.rootFromLogs _ _ _).continuous
  exact (A.sectorModel η).symm.surjective.pathConnectedSpace (A.sectorModel η).symm.continuous

/-- **Two arrangement roots are joined precisely when their reduced root labels agree.**

Let $M$ be the complement of the distinct zero hyperplanes of finitely many nonconstant
continuous complex affine forms $\ell_i$ on a complex normed vector space. For the equation
$y^d=\prod_i\ell_i(x)^{a_i}$ over $M$, let $d>0$ and let $g$ be the gcd of $d$ and the integer
weights. To a point $(x,y)$ of the root space assign the $g$th root of unity
$y^{d/g}/\prod_i\ell_i(x)^{a_i/g}$. Two points, even over different basepoints, can be joined by
a continuous path of roots if and only if these actual root-of-unity labels agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, and pp. 68–70 (covering lifts
and monodromy), as background. The reduced label and the component criterion are derived here. -/
lemma tag_joined_iff {d : ℕ} [NeZero d] {a : ι → ℤ} (z w : A.Root d a) :
    Joined z w ↔ A.tag z = A.tag w := by
  constructor
  · rintro ⟨c⟩
    have h :=
      ((A.tag_locallyConstant d a).comp_continuous c.continuous).apply_eq_of_preconnectedSpace
        0 1
    change A.tag (c 0) = A.tag (c 1) at h; simpa using h
  · intro h; have := A.tag_pathConnected d a (A.tag w)
    exact
      (PathConnectedSpace.joined (⟨z, h⟩ : { y : A.Root d a // A.tag y = A.tag w })
            ⟨w, rfl⟩).map
        continuous_subtype_val

def components (d : ℕ) [NeZero d] (a : ι → ℤ) :
    ZerothHomotopy (A.Root d a) ≃ rootsOfUnity (divisor d a) ℂ := by
  let f :=
    ZerothHomotopy.lift (A.tag (d := d) (a := a)) fun {_ _} c ↦ (A.tag_joined_iff _ _).mp ⟨c⟩
  apply Equiv.ofBijective f; constructor
  · rintro ⟨z⟩ ⟨w⟩ h; exact Quotient.sound ((A.tag_joined_iff z w).mpr h)
  · intro η; have H := A.tag_pathConnected d a η; obtain ⟨z⟩ := H.nonempty
    exact ⟨ZerothHomotopy.mk z.val, z.property⟩

lemma components_mk {d : ℕ} [NeZero d] {a : ι → ℤ} (z : A.Root d a) :
    A.components d a (ZerothHomotopy.mk z) = A.tag z := by rfl

/-- **The number of arrangement root components is the gcd of the degree and weights.**

Take finitely many nonconstant continuous complex affine forms $\ell_i$ on a complex normed
vector space, with distinct zero hyperplanes. Over their complement the space of roots
$y^d=\prod_i\ell_i(x)^{a_i}$ has exactly $\gcd(d,a_1,\ldots,a_r)$ path components, for $d>0$.
The weights are integers and may be negative or zero. If there are no hyperplanes, the product
is one and there are $d$ path components.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, and pp. 68–70 (covering lifts
and monodromy), as background. The component count is derived here. -/
theorem component_count (d : ℕ) [NeZero d] (a : ι → ℤ) :
    Nat.card (ZerothHomotopy (A.Root d a)) = divisor d a := by
  let _ : NeZero (divisor d a) := ⟨(gpos d a).ne'⟩
  exact (Nat.card_congr (A.components d a)).trans (Complex.card_rootsOfUnity _)

def projection {d : ℕ} {a : ι → ℤ} (η : rootsOfUnity (divisor d a) ℂ) :
    { z : A.Root d a // A.tag z = η } → A.Complement := fun z ↦ z.val.fst

lemma sector_covering {d : ℕ} [NeZero d] {a : ι → ℤ} (η : rootsOfUnity (divisor d a) ℂ) :
    IsCoveringMap (A.projection η) := by
  let _ : NeZero (sheets d a) := ⟨(spos d a).ne'⟩
  exact
    (pull_cover (A.scaled (reduced d a) η.val) (sheets d a)).comp_homeomorph (A.sectorModel η)

private def pullFiber {X : Type*} (f : X → ℂˣ) (d : ℕ) (x : X) :
    (Function.Pullback.fst (f := f) (g := fun y : ℂˣ ↦ y ^ d) ⁻¹' { x }) ≃
      ((fun y : ℂˣ ↦ y ^ d) ⁻¹' {f x}) where
  toFun z := ⟨z.val.snd, z.val.property.symm.trans (congrArg f z.property)⟩
  invFun z := ⟨⟨(x, z.val), z.property.symm⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl

private lemma degree {X : Type*} (f : X → ℂˣ) (d : ℕ) [NeZero d] (x : X) :
    Nat.card (Function.Pullback.fst (f := f) (g := fun y : ℂˣ ↦ y ^ d) ⁻¹' { x }) = d := by
  let h := Complex.isQuotientCoveringMap_npow d; obtain ⟨w, hw⟩ := h.surjective (f x)
  let e := (pullFiber f d x).trans (h.fiberEquivGroup (x := f x) ⟨w, hw⟩)
  exact
    (Nat.card_congr e).trans
      (by rw [← rootsOfUnity_eq_ker]; exact Complex.card_rootsOfUnity _)

/-- **Each path component of an arrangement root cover has the same sheet number.**

Take the cover $y^d=\prod_i\ell_i(x)^{a_i}$ on the complement of the distinct zero hyperplanes
of finitely many nonconstant continuous complex affine forms on a complex normed vector space.
Put $g=\gcd(d,a_1,\ldots,a_r)$, where $d>0$ and the weights $a_i$ are integers. In each
component labeled by a $g$th root of unity and above every specified point of the complement,
there are exactly $d/g$ roots. This is the degree of that component, not the number of roots in
the whole fibre.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, and pp. 68–70 (covering lifts
and monodromy), as background. The degree of each labeled component is derived here. -/
lemma sector_degree {d : ℕ} [NeZero d] {a : ι → ℤ} (η : rootsOfUnity (divisor d a) ℂ)
    (x : A.Complement) : Nat.card (A.projection η ⁻¹' { x }) = d / divisor d a := by
  let _ : NeZero (sheets d a) := ⟨(spos d a).ne'⟩
  let e := (A.sectorModel η).toEquiv.subtypeEquivOfSubtype (p := fun q ↦ q.fst = x)
  exact (Nat.card_congr e).trans (degree (A.scaled (reduced d a) η.val) _ x)

/-! ## Continuous roots on the complement -/

private lemma global_implies {d : ℕ} [NeZero d] {a : ι → ℤ} (f : C(A.Complement, ℂˣ))
    (hf : ∀ x, f x ^ d = A.product a x) : divisor d a = d := by
  let ratio (z : A.Root d a) : rootsOfUnity d ℂ :=
    ⟨z.snd / f z.fst, by
      change (_ / _) ^ d = 1; rw [div_pow, hf]
      exact div_eq_one.mpr z.property.symm⟩
  have cr : Continuous ratio :=
    (continuous_snd.comp continuous_subtype_val |>.div'
          (f.continuous.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk
      _
  have lc := (IsLocallyConstant.iff_continuous ratio).mpr cr
  obtain ⟨x⟩ := A.complement_nonempty
  let lift (t : rootsOfUnity d ℂ) : A.Root d a :=
    ⟨(x, t.val * f x), by
      change A.product a x = (_ * _) ^ d
      rw [mul_pow, show t.val ^ d = 1 from t.property, one_mul, hf]⟩
  have inj : Injective (fun t ↦ A.tag (lift t)) := by
    intro t s e; obtain ⟨p⟩ := (A.tag_joined_iff (lift t) (lift s)).mpr e
    have h := (lc.comp_continuous p.continuous).apply_eq_of_preconnectedSpace 0 1
    change ratio (p 0) = ratio (p 1) at h; rw [p.source, p.target] at h
    have eq := congrArg Subtype.val h; change t.val * f x / f x = s.val * f x / f x at eq
    exact Subtype.ext (by simpa using eq)
  let _ : NeZero (divisor d a) := ⟨(gpos d a).ne'⟩
  have le := Nat.card_le_card_of_injective _ inj
  rw [Complex.card_rootsOfUnity, Complex.card_rootsOfUnity] at le
  exact Nat.le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) (div_data d a).1) le

/-- **A weighted arrangement product has a global continuous root exactly at divisible weights.**

Let the ambient space be a complex normed vector space. Let $d>0$ and let
$P=\prod_i\ell_i^{a_i}$ on the complement of finitely many distinct complex affine
hyperplanes, using one nonconstant continuous complex affine equation per hyperplane. The
product has a global continuous $d$th root if and only if $d$ divides every integer exponent
$a_i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, and pp. 68–70 (covering lifts
and monodromy), as background. The integer-weight criterion for a root is derived here. -/
theorem global_root_iff (d : ℕ) [NeZero d] (a : ι → ℤ) :
    (∃ f : C(A.Complement, ℂˣ), ∀ x, f x ^ d = A.product a x) ↔ ∀ i, (d : ℤ) ∣ a i := by
  constructor
  · rintro ⟨f, h⟩; have H := (div_data d a).2; rwa [A.global_implies f h] at H
  · intro h; refine ⟨A.product (fun i ↦ a i / d), fun x ↦ ?_⟩
    rw [prod_power]
    exact congrArg (fun b ↦ A.product b x) (funext fun i ↦ Int.ediv_mul_cancel (h i))

/-! ## Reading the winding of a weighted product along a loop -/

private def NZproduct (a : ι → ℤ) : C(A.Complement, NZ) :=
  ⟨unitsHomeomorphNeZero ∘ A.product a,
    unitsHomeomorphNeZero.continuous.comp (A.product a).continuous⟩

private def liftedLog {X : Type*} [TopologicalSpace X] (f : C(X, NZ))
    (c : C(unitInterval, X)) : C(unitInterval, ℂ) :=
  Complex.isCoveringMap_exp.liftPath (f.comp c) (log (f (c 0)).val)
    (Subtype.ext (exp_log (f (c 0)).property).symm)

private lemma liftedLog_exp {X : Type*} [TopologicalSpace X] (f : C(X, NZ))
    (c : C(unitInterval, X)) (t : unitInterval) : exp (liftedLog f c t) = (f (c t)).val :=
  congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts (f.comp c) _ _) t)

@[expose] def totalWinding (a : ι → ℤ) {x : A.Complement}
    (γ : FundamentalGroup A.Complement x) : ℤ :=
  ∑ i, a i * (A.winding x γ i).toAdd

/-- **The winding of a weighted arrangement product is the sum of the weighted windings.**

Let the ambient space be a complex normed vector space. Let $P=\prod_i \ell_i^{a_i}$ on the
complement of the distinct zero hyperplanes of finitely many nonconstant continuous complex
affine forms, with integer exponents $a_i$ of either sign. On any continuous loop, if $w_i$ is
the winding of the $i$th form, the final minus initial value of any continuous logarithm of
$P$ along that loop is $2\pi i\sum_i a_iw_i$. Winding is positive on a counterclockwise turn.
No differentiability of the loop is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30 (positive circle generator), as
background. The weighted arrangement formula is derived here. -/
theorem weighted_log (a : ι → ℤ) {x : A.Complement} (c : Path x x) (l : C(unitInterval, ℂ))
    (h : ∀ t, exp (l t) = (A.product a (c t) : ℂ)) :
    l 1 - l 0 = (A.totalWinding a (.of (.mk c)) : ℂ) * (2 * Real.pi * Complex.I) := by
  let L (i : ι) := liftedLog (A.coord i) c.toContinuousMap
  let D : C(unitInterval, ℂ) :=
    ⟨fun t ↦ ∑ i, (a i : ℂ) * L i t,
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (L i).continuous⟩
  have hd (t : unitInterval) : exp (D t) = (A.product a (c t) : ℂ) := by
    rw [A.product_value]; change exp (∑ i, _) = _; rw [Complex.exp_sum]
    apply Finset.prod_congr rfl; intro i _; rw [Complex.exp_int_mul]
    exact congrArg (· ^ a i) (liftedLog_exp (A.coord i) c.toContinuousMap t)
  have e : l 1 - l 0 = D 1 - D 0 :=
    (monodromy_log (A.NZproduct a) c l h).trans (monodromy_log (A.NZproduct a) c D hd).symm
  rw [e]; change (∑ i, (a i : ℂ) * L i 1) - (∑ i, (a i : ℂ) * L i 0) = _
  unfold totalWinding; push_cast; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [← mul_sub, A.winding_log c i (L i) (liftedLog_exp (A.coord i) c.toContinuousMap)]; ring

/-- **Root transport around an arrangement loop reads the weighted winding modulo the degree.**

Let the ambient space be a complex normed vector space. For a positive integer $d$, take the
roots $y^d=P(x)$ of the nonzero weighted product $P=\prod_i\ell_i^{a_i}$ on the complement of
the distinct zero hyperplanes of finitely many nonconstant continuous complex affine forms,
with integer weights $a_i$. Along any continuous loop with individual form windings $w_i$, a
continued root ends at its initial value multiplied by $\exp(2\pi i\sum_i a_iw_i/d)$. This
holds for every initial root, not only for one numbering of the sheets.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, Proposition 1.33, pp. 61–62, and pp. 68–70 (covering lifts
and monodromy), as background. The weighted root-transport formula is derived here. -/
lemma root_transport {d : ℕ} [NeZero d] (a : ι → ℤ) {x : A.Complement} (c : Path x x)
    (y : C(unitInterval, ℂˣ)) (hy : ∀ t, y t ^ d = A.product a (c t)) :
    (y 1 : ℂ) / (y 0 : ℂ) =
      exp ((A.totalWinding a (.of (.mk c)) : ℂ) * (2 * Real.pi * Complex.I) / d) := by
  let nz : C(ℂˣ, NZ) := ⟨unitsHomeomorphNeZero, unitsHomeomorphNeZero.continuous⟩
  let Y := liftedLog nz y
  have he (t : unitInterval) : exp (Y t) = (y t : ℂ) := liftedLog_exp nz y t
  let D : C(unitInterval, ℂ) := ⟨fun t ↦ (d : ℂ) * Y t, continuous_const.mul Y.continuous⟩
  have h (t : unitInterval) : exp (D t) = (A.product a (c t) : ℂ) := by
    change exp ((d : ℂ) * Y t) = _
    rw [Complex.exp_nat_mul, he, ← Units.val_pow_eq_pow_val, hy]
  have eq := A.weighted_log a c D h
  change (d : ℂ) * Y 1 - d * Y 0 = _ at eq
  rw [← he, ← he, ← exp_sub]; congr 1
  apply (eq_div_iff (show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)).mpr
  linear_combination eq

end Arrangement
end ArrangementRoots
