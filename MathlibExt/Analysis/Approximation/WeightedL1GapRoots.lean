/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted integral minimizers on unions of intervals

A gap includes both of its endpoints. Moving a root across such a gap preserves the sign of
the polynomial almost everywhere on the integration set, and hence preserves optimality.
-/

public noncomputable section
namespace Polynomial.WeightedApproximation
open Set MeasureTheory Filter Finset
open scoped Topology

private def sg (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0
private lemma sg_self (u : ℝ) : sg u * u = |u| := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · simp [sg, h, h.not_gt, abs_of_neg h]
  · simp [sg]
  · simp [sg, h, abs_of_pos h]
private lemma sg_le (u v : ℝ) : sg u * v ≤ |v| := by
  dsimp [sg]; split_ifs <;> simp [le_abs_self, neg_le_abs]
private lemma ae_nz {K : Set ℝ} {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᵐ x ∂volume.restrict K, p.eval x ≠ 0 := by
  classical
  filter_upwards [p.roots.toFinset.finite_toSet.countable.ae_notMem (volume.restrict K)] with x hx
  exact fun e ↦ hx (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))

private abbrev J (K : Set ℝ) (w : ℝ → ℝ) (p : ℝ[X]) := ∫ x in K, |p.eval x| / w x
private abbrev dual (K : Set ℝ) (w : ℝ → ℝ) (p q : ℝ[X]) := ∫ x in K, sg (p.eval x) * q.eval x / w x
private abbrev Opt (K : Set ℝ) (w : ℝ → ℝ) (n : ℕ) (p : ℝ[X]) :=
  ∀ q : ℝ[X], q.IsMonicOfDegree n → J K w p ≤ J K w q
private abbrev Moments (K : Set ℝ) (w : ℝ → ℝ) (n : ℕ) (p : ℝ[X]) :=
  ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) → dual K w p q = 0

private structure Weight (K : Set ℝ) (w : ℝ → ℝ) : Prop where
  compact : IsCompact K
  continuous : ContinuousOn w K
  pos : ∀ x ∈ K, 0 < w x

private lemma int_abs {K w} (W : Weight K w) (p : ℝ[X]) :
    IntegrableOn (fun x ↦ |p.eval x| / w x) K :=
  (p.differentiable.continuous.abs.continuousOn.div W.continuous
    (fun x hx ↦ (W.pos x hx).ne')).integrableOn_compact W.compact

private lemma int_dual {K w} (W : Weight K w) (p q : ℝ[X]) :
    IntegrableOn (fun x ↦ sg (p.eval x) * q.eval x / w x) K := by
  have c := (q.differentiable.continuous.continuousOn.div W.continuous
    (fun x hx ↦ (W.pos x hx).ne')).integrableOn_compact (μ := volume) W.compact
  have m : Measurable fun x ↦ sg (p.eval x) := by
    have pm := p.differentiable.continuous.measurable
    exact measurable_const.ite (measurableSet_lt measurable_const pm)
      (measurable_const.ite (measurableSet_lt pm measurable_const) measurable_const)
  apply (int_abs W q).mono' ((m.aestronglyMeasurable.mul c.1).congr (Eventually.of_forall
    (fun x ↦ (mul_div_assoc ..).symm)))
  filter_upwards [ae_restrict_mem W.compact.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (W.pos x hx), abs_mul]
  apply div_le_div_of_nonneg_right _ (W.pos x hx).le
  exact mul_le_of_le_one_left (abs_nonneg _) (by dsimp [sg]; split_ifs <;> norm_num)

private lemma dual_sub {K w} (W : Weight K w) (p q r : ℝ[X]) :
    dual K w p (q - r) = dual K w p q - dual K w p r := by
  unfold dual; simp only [eval_sub, mul_sub, sub_div]
  exact integral_sub (int_dual W p q) (int_dual W p r)
private lemma dual_self (K w) (p : ℝ[X]) : dual K w p p = J K w p := by simp [dual, J, sg_self]
private lemma dual_le {K w} (W : Weight K w) (p q : ℝ[X]) : dual K w p q ≤ J K w q := by
  apply integral_mono_ae (int_dual W p q) (int_abs W q)
  filter_upwards [ae_restrict_mem W.compact.measurableSet] with x hx
  exact div_le_div_of_nonneg_right (sg_le ..) (W.pos _ hx).le

private lemma variation {K w} (W : Weight K w) (p q : ℝ[X]) (pn : p ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ J K w (p + t • q)) (dual K w p q) 0 := by
  let F (t x : ℝ) := |p.eval x + t * q.eval x| / w x
  let V (t x : ℝ) := t⁻¹ * (F t x - F 0 x)
  have fi (t : ℝ) : IntegrableOn (F t) K := by
    simpa [F, eval_smul, smul_eq_mul] using int_abs W (p + t • q)
  have bd (t : ℝ) : ∀ᵐ x ∂volume.restrict K, ‖V t x‖ ≤ |q.eval x| / w x := by
    filter_upwards [ae_restrict_mem W.compact.measurableSet] with x hx
    by_cases ht : t = 0
    · simp [V, ht, div_nonneg (abs_nonneg _) (W.pos _ hx).le]
    · have sub : abs (|p.eval x + t * q.eval x| - |p.eval x|) ≤ |t * q.eval x| := by
        simpa using abs_abs_sub_abs_le_abs_sub (p.eval x + t * q.eval x) (p.eval x)
      simp only [V, F, zero_mul, add_zero, Real.norm_eq_abs, ← sub_div, abs_mul, abs_div, abs_inv,
        abs_of_pos (W.pos _ hx)]; rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (W.pos _ hx).le
      have h := mul_le_mul_of_nonneg_left sub (inv_nonneg.mpr (abs_nonneg t))
      simpa [abs_mul, ← mul_assoc, ht] using h
  have lim : ∀ᵐ x ∂volume.restrict K, Tendsto (fun t ↦ V t x) (𝓝[≠] 0)
      (𝓝 (sg (p.eval x) * q.eval x / w x)) := by
    filter_upwards [ae_nz (K := K) pn] with x hx
    have lin : HasDerivAt (fun t : ℝ ↦ p.eval x + t * q.eval x) (q.eval x) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (q.eval x)).const_add (p.eval x)
    have outer := (hasDerivAt_abs (x := p.eval x + 0 * q.eval x) (by simpa using hx))
    have e := (outer.comp 0 lin).div_const (w x)
    rcases hx.lt_or_gt with h|h
    · simpa [Function.comp_def, V, F, sg, h, h.not_gt, smul_eq_mul] using e.tendsto_slope_zero
    · simpa [Function.comp_def, V, F, sg, h, smul_eq_mul] using e.tendsto_slope_zero
  have dct := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
    (F := V) (fun x ↦ |q.eval x|/w x)
    (Eventually.of_forall (fun t ↦ (((fi t).sub (fi 0)).const_mul t⁻¹).1))
    (Eventually.of_forall bd) (int_abs W q) lim
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  convert dct using 1; ext t
  simp only [J, zero_add, eval_add, eval_smul, smul_eq_mul, zero_smul, add_zero, zero_mul,
    integral_const_mul, mul_eq_mul_left_iff, inv_eq_zero, V, F]; left
  simpa [F] using (integral_sub (fi t) (fi 0)).symm

private lemma optimal_iff {K w n p} (W : Weight K w) (hp : IsMonicOfDegree p n) :
    Opt K w n p ↔ Moments K w n p := by
  constructor
  · intro opt q dq
    have h : IsLocalMin (fun t : ℝ ↦ J K w (p + t • q)) 0 := by
      apply IsMinOn.isLocalMin (s := Set.univ) _ univ_mem
      intro t _; simp only [zero_smul, add_zero]; apply opt
      by_cases qz : q = 0
      · simpa [qz] using hp
      · apply hp.add_right
        exact (natDegree_smul_le ..).trans_lt ((natDegree_lt_iff_degree_lt qz).mpr dq)
    exact (variation W p q hp.monic.ne_zero).deriv.symm.trans h.deriv_eq_zero
  · intro mom q hq
    have e := mom (q - p) (show (q - p).degree < (n:WithBot ℕ) by
      have h := degree_sub_lt_left (p := q) (q := p) (by rw [degree_eq_natDegree hq.monic.ne_zero,
        degree_eq_natDegree hp.monic.ne_zero, hq.natDegree_eq, hp.natDegree_eq]) hq.monic.ne_zero
        (hq.leadingCoeff_eq.trans hp.leadingCoeff_eq.symm)
      simpa [degree_eq_natDegree hq.monic.ne_zero, hq.natDegree_eq] using h)
    rw [dual_sub W, dual_self, sub_eq_zero] at e; exact e ▸ dual_le W p q

private lemma J_ne {K w} (W : Weight K w) (V : volume K ≠ 0) {p : ℝ[X]} (pn : p ≠ 0) :
    J K w p ≠ 0 := by
  intro e
  have non : ∀ᵐ x ∂volume.restrict K, 0 ≤ |p.eval x| / w x := by
    filter_upwards [ae_restrict_mem W.compact.measurableSet] with x hx
    exact div_nonneg (abs_nonneg _) (W.pos x hx).le
  have zero := (integral_eq_zero_iff_of_nonneg_ae non (int_abs W p)).mp e
  obtain ⟨x, hx, ne, z⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae V ((ae_nz pn).and zero)
  exact (div_pos (abs_pos.mpr ne) (W.pos x hx)).ne' z

private lemma sg_mul (a b : ℝ) : sg (a * b) = sg a * sg b := by
  rcases lt_trichotomy a 0 with h|rfl|h <;> rcases lt_trichotomy b 0 with e|rfl|e <;>
    simp_all [sg, mul_pos_iff, mul_neg_iff]; grind

/-- A lower-degree factor cannot carry the sign of a minimizing polynomial up to a fixed sign. -/
private lemma no_fixed_factor {K w n p A B} (W : Weight K w) (V : volume K ≠ 0)
    (M : Moments K w n p) (fac : p = A * B) (da : (A : ℝ[X]).degree < n) (an : A ≠ 0)
    (sb : (∀ᵐ x ∂volume.restrict K, 0 < B.eval x) ∨ ∀ᵐ x ∂volume.restrict K, B.eval x < 0) :
    False := by
  have h0 := M A da; have hne := J_ne W V an
  rcases sb with pos|neg
  · apply hne; rw [← h0]; apply integral_congr_ae; filter_upwards [pos] with x hx
    rw [fac, eval_mul, sg_mul, show sg (B.eval x) = 1 by simp [sg, hx], mul_one, sg_self]
  · have e : dual K w p A = -J K w A := by
      rw [← integral_neg]; apply integral_congr_ae; filter_upwards [neg] with x hx
      rw [fac, eval_mul, sg_mul, show sg (B.eval x) = -1 by simp [sg, hx, hx.not_gt], mul_neg_one,
        neg_mul, sg_self, neg_div]
    exact hne (by linarith)

private lemma all_real_simple {K w n p} (W : Weight K w) (V : volume K ≠ 0)
    (hp : IsMonicOfDegree p n) (M : Moments K w n p) : p.roots.card = n ∧ p.roots.Nodup := by
  have pn := hp.monic.ne_zero
  have pd := hp.natDegree_eq
  obtain ⟨B, fac, deg, empty⟩ := exists_prod_multiset_X_sub_C_mul p
  let A := (p.roots.map fun z ↦ X - C z).prod
  have an : A ≠ 0 := (monic_multisetProd_X_sub_C p.roots).ne_zero
  have bn : B ≠ 0 := by intro z; simp [z] at fac; exact pn fac.symm
  have ev (t : ℝ) : B.eval t ≠ 0 := by
    intro z; have mem := (mem_roots bn).mpr z; simp [empty] at mem
  have fixed : (∀ t, 0 < B.eval t) ∨ ∀ t, B.eval t < 0 := by
    by_cases h : ∀ t, 0 < B.eval t
    · exact Or.inl h
    · push Not at h; obtain ⟨a, ha⟩ := h; right; intro t
      by_contra! ht
      obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ t)
        B.differentiable.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (B.eval a) (B.eval t) from ⟨ha, ht⟩)
      exact ev z hz
  constructor
  · by_contra neq
    have hlt : A.natDegree < n := by
      dsimp [A]; rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega
    exact no_fixed_factor W V M fac.symm ((natDegree_lt_iff_degree_lt an).mp hlt) an
      (fixed.imp Eventually.of_forall Eventually.of_forall)
  · classical
    rw [Multiset.nodup_iff_count_le_one]; intro r; by_contra! many
    have dvd : (X - C r) ^ 2 ∣ p := (le_rootMultiplicity_iff pn).mp (by rwa [← count_roots])
    obtain ⟨q, hq⟩ := dvd
    have qn : q ≠ 0 := by intro z; simp only [z, mul_zero] at hq; exact pn hq
    have de := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) qn, natDegree_pow, natDegree_X_sub_C,
      hp.natDegree_eq] at de
    apply no_fixed_factor W V M (hq.trans (mul_comm ..))
      ((natDegree_lt_iff_degree_lt qn).mp (by omega)) qn (Or.inl ?_)
    filter_upwards [(finite_singleton r).countable.ae_notMem (volume.restrict K)] with x hx
    simpa using (sq_pos_of_ne_zero (sub_ne_zero.mpr (show x ≠ r from hx)))

private abbrev unionI {m : ℕ} (a b : Fin (m + 1) → ℝ) := ⋃ i, Icc (a i) (b i)
private lemma nonnull {m} {a b : Fin (m + 1) → ℝ} (h : ∀ i, a i < b i) :
    volume (unionI a b) ≠ 0 := by
  apply ne_of_gt; apply lt_of_lt_of_le _ (measure_mono (subset_iUnion (fun i ↦ Icc (a i) (b i)) 0))
  rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (h 0))

private lemma sign_agree {K w n p q} (W : Weight K w) (hp : IsMonicOfDegree p n)
    (hq : IsMonicOfDegree q n) (M : Moments K w n p) (same : J K w q = J K w p) :
    ∀ᵐ x ∂volume.restrict K, 0 ≤ p.eval x * q.eval x := by
  have d : (q - p).degree < n := by
    have e : q.degree = n := (degree_eq_natDegree hq.monic.ne_zero).trans (by rw [hq.natDegree_eq])
    have f : p.degree = n := (degree_eq_natDegree hp.monic.ne_zero).trans (by rw [hp.natDegree_eq])
    exact e ▸ degree_sub_lt_left (e.trans f.symm) hq.monic.ne_zero
      (hq.leadingCoeff_eq.trans hp.leadingCoeff_eq.symm)
  have e := M (q - p) d; rw [dual_sub W, dual_self, sub_eq_zero, ← same] at e
  have le : ∀ᵐ x ∂volume.restrict K, sg (p.eval x) * q.eval x / w x ≤ |q.eval x|/w x := by
    filter_upwards [ae_restrict_mem W.compact.measurableSet] with x hx
    exact div_le_div_of_nonneg_right (sg_le ..) (W.pos x hx).le
  have ae := (integral_eq_iff_of_ae_le (int_dual W p q) (int_abs W q) le).mp e
  filter_upwards [ae, ae_restrict_mem W.compact.measurableSet] with x hx hxK
  have g := (div_left_inj₀ (W.pos x hxK).ne').mp hx
  rcases lt_trichotomy (p.eval x) 0 with u|z|u
  · rw [show sg (p.eval x) = -1 by simp [sg, u, u.not_gt], neg_one_mul] at g
    exact mul_nonneg_of_nonpos_of_nonpos u.le (by linarith [abs_nonneg (q.eval x)])
  · simp [z]
  · rw [show sg (p.eval x) = 1 by simp [sg, u], one_mul] at g
    exact mul_nonneg u.le (g ▸ abs_nonneg _)

private lemma common_root {K w n p q} (W : Weight K w) (hp : IsMonicOfDegree p n)
    (hq : IsMonicOfDegree q n) (M : Moments K w n p) (same : J K w q = J K w p)
    {r : ℝ} (hr : r ∈ interior K) (root : p.eval r = 0) (simple : p.derivative.eval r ≠ 0) :
    q.eval r = 0 := by
  let f (x : ℝ) := p.eval x * q.eval x
  have fc : Continuous f := p.differentiable.continuous.mul q.differentiable.continuous
  have h := ae_restrict_of_ae_restrict_of_subset interior_subset (sign_agree W hp hq M same)
  have ae : (fun x ↦ max (f x) 0) =ᵐ[volume.restrict (interior K)] f :=
    h.mono fun x hx ↦ max_eq_left hx
  have pt := Measure.eqOn_open_of_ae_eq ae isOpen_interior
    (fc.max continuous_const).continuousOn fc.continuousOn
  have localmin : IsLocalMin f r := by
    filter_upwards [isOpen_interior.mem_nhds hr] with x hx
    have e := pt hx; change f r ≤ f x; rw [show f r = 0 by simp [f, root]]
    exact e ▸ le_max_right _ _
  have deriv := localmin.deriv_eq_zero
  change _root_.deriv (p.eval * q.eval) r = 0 at deriv
  rw [(p.hasDerivAt r |>.mul (q.hasDerivAt r)).deriv, root, zero_mul, add_zero] at deriv
  exact (mul_eq_zero.mp deriv).resolve_left simple

private lemma slide {m : ℕ} (a b : Fin (m + 1) → ℝ) (h : ∀ i, a i < b i)
    (sep : ∀ i j, i < j → b i < a j) (r : ℝ) (out : ∀ i, r ∉ Ioo (a i) (b i)) :
    ∃ y : ℝ, y ≠ r ∧ ∀ i, (b i ≤ r ∧ b i ≤ y) ∨ (r ≤ a i ∧ y ≤ a i) := by
  classical
  let l := insert (r - 1) ((univ.filter (fun i ↦ b i ≤ r)).image b)
  let u := insert (r + 1) ((univ.filter (fun i ↦ r ≤ a i)).image a)
  have ln : l.Nonempty := ⟨_, mem_insert_self ..⟩; have un : u.Nonempty := ⟨_, mem_insert_self ..⟩
  let lo := l.max' ln; let hi := u.min' un
  have below (v) (hv : v ∈ l) : v ≤ r := by
    rcases mem_insert.mp hv with h|h
    · linarith
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2
  have above (v) (hv : v ∈ u) : r ≤ v := by
    rcases mem_insert.mp hv with h|h
    · linarith
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2
  have left := below lo (max'_mem ..); have right := above hi (min'_mem ..)
  have unequal : lo < hi := by
    by_contra! hh
    have lr : lo = r := by linarith
    have rr : hi = r := by linarith
    have ml : r ∈ l := lr ▸ max'_mem l ln; have mu : r ∈ u := rr ▸ min'_mem u un
    obtain h₁|hl := mem_insert.mp ml
    · linarith
    obtain h₂|hu := mem_insert.mp mu
    · linarith
    obtain ⟨i, _, bi⟩ := mem_image.mp hl; obtain ⟨j, _, aj⟩ := mem_image.mp hu
    rcases lt_trichotomy i j with lt|e|lt
    · linarith [sep i j lt]
    · subst j; linarith [h i]
    · linarith [sep j i lt, h j, h i]
  let y := if r = lo then hi else lo
  have yn : y ≠ r := by
    dsimp [y]; split_ifs with e
    · linarith
    · exact Ne.symm e
  have yl : lo ≤ y := by dsimp [y]; split_ifs <;> linarith
  have yu : y ≤ hi := by dsimp [y]; split_ifs <;> linarith
  refine ⟨y, yn, fun i ↦ ?_⟩
  by_cases bi : b i ≤ r
  · left; refine ⟨bi, le_trans ?_ yl⟩; exact le_max' l _ (mem_insert_of_mem
      (mem_image_of_mem b (mem_filter.mpr ⟨mem_univ _, bi⟩)))
  · have ai : r ≤ a i := by by_contra! bad; exact out i ⟨bad, lt_of_not_ge bi⟩
    right; refine ⟨ai, le_trans yu ?_⟩; exact min'_le u _ (mem_insert_of_mem
      (mem_image_of_mem a (mem_filter.mpr ⟨mem_univ _, ai⟩)))

private lemma move_root {m n} {a b : Fin (m + 1) → ℝ} (ab : ∀ i, a i < b i)
    (sep : ∀ i j, i < j → b i < a j) {w p} (W : Weight (unionI a b) w)
    (hp : IsMonicOfDegree p n) (M : Moments (unionI a b) w n p)
    {r : ℝ} (root : p.eval r = 0) (out : ∀ i, r ∉ Ioo (a i) (b i)) :
    ∃ q : ℝ[X], IsMonicOfDegree q n ∧ J (unionI a b) w q = J (unionI a b) w p ∧ q ≠ p := by
  obtain ⟨y, yr, sites⟩ := slide a b ab sep r out
  let H := p /ₘ (X - C r); have fac : (X - C r) * H = p := mul_divByMonic_eq_iff_isRoot.mpr root
  have hn : H ≠ 0 := by intro z; simp [z] at fac; exact hp.monic.ne_zero fac.symm
  let q := (X - C y) * H
  have hm : H.Monic := by
    change H.leadingCoeff = 1
    have e := congrArg leadingCoeff fac; simpa [leadingCoeff_mul, hp.leadingCoeff_eq] using e
  have qd : IsMonicOfDegree q n := by
    refine ⟨?_, (monic_X_sub_C y).mul hm⟩
    have e := congrArg natDegree fac
    simpa [q, natDegree_mul (X_sub_C_ne_zero _) hn, hp.natDegree_eq] using e
  have neq : q ≠ p := by
    intro e; rw [← fac] at e; have eq := mul_right_cancel₀ hn e
    have cy : (C y : ℝ[X]) = C r := sub_right_injective eq
    exact yr (C_injective cy)
  have signs : ∀ᵐ x ∂volume.restrict (unionI a b), sg (q.eval x) = sg (p.eval x) := by
    filter_upwards [ae_restrict_mem W.compact.measurableSet,
      (finite_singleton y).countable.ae_notMem (volume.restrict (unionI a b)),
      (finite_singleton r).countable.ae_notMem (volume.restrict (unionI a b))] with x hx xy xr
    obtain ⟨i, ix⟩ := mem_iUnion.mp hx; rw [← fac]
    simp only [q, eval_mul, eval_sub, eval_X, eval_C, sg_mul]
    congr 1; change x ≠ y at xy; change x ≠ r at xr
    rcases sites i with ⟨br, by'⟩|⟨ar, ay⟩
    · have u := lt_of_le_of_ne (ix.2.trans br) xr; have v := lt_of_le_of_ne (ix.2.trans by') xy
      simp [sg, sub_neg.mpr u, sub_neg.mpr v, not_lt.mpr u.le, not_lt.mpr v.le]
    · have u := lt_of_le_of_ne (ar.trans ix.1) xr.symm
      have v := lt_of_le_of_ne (ay.trans ix.1) xy.symm
      simp [sg, sub_pos.mpr u, sub_pos.mpr v]
  have mq : Moments (unionI a b) w n q := by
    intro A d; rw [← M A d]; exact integral_congr_ae (signs.mono fun x e ↦ by dsimp only; rw [e])
  have le := ((optimal_iff W qd).mpr mq) p hp
  exact ⟨q, qd, le.antisymm (((optimal_iff W hp).mpr M) q qd), neq⟩

/-- **Sign-moment criterion for weighted monic integral approximation.** On a compact set
$K\subset\mathbb R$ with continuous positive weight $w$, a monic degree-$n$ polynomial $P$
minimizes $\int_K |P(x)|/w(x)\,dx$ among real monic degree-$n$ polynomials if and only if
$\int_K \operatorname{sgn}(P(x))Q(x)/w(x)\,dx=0$ for every polynomial $Q$ of degree below $n$.

Source: S. Foucart and J. B. Lasserre, *Computation of Chebyshev Polynomials for Union of
Intervals*, Comput. Methods Funct. Theory 19 (2019), no. 4, 625–641,
[DOI](https://doi.org/10.1007/s40315-019-00285-w), read in
[arXiv:1903.04335v1](https://arxiv.org/pdf/1903.04335v1), Proposition 7, (64),
p. 13, with [4, Theorem 10.4] as cited there. They state the criterion for
interval unions; the statement for arbitrary compact real sets is proved here. -/
theorem minimizing_iff_sign_moments {n : ℕ} (K : Set ℝ) (hK : IsCompact K) (w : ℝ → ℝ)
    (hw : ContinuousOn w K) (wp : ∀ x ∈ K, 0 < w x) (p : ℝ[X]) (hp : p.IsMonicOfDegree n) :
    (∀ q : ℝ[X], q.IsMonicOfDegree n → (∫ x in K, |p.eval x| / w x) ≤
      ∫ x in K, |q.eval x| / w x) ↔ ∀ q : ℝ[X], q.degree < (n : WithBot ℕ) →
      (∫ x in K, (if 0 < p.eval x then 1 else if p.eval x < 0 then -1 else 0) *
        q.eval x / w x) = 0 :=
  optimal_iff ⟨hK, hw, wp⟩ hp

/-- **Uniqueness of weighted monic integral minimizers on a union of intervals.**
Let $K$ be the union of a nonempty finite family of ordered, disjoint nondegenerate closed
intervals. Let $w$ be continuous and positive on $K$, and suppose the real monic degree-$n$
polynomial $P$ minimizes $J(P)=\int_K|P(x)|/w(x)\,dx$ among such polynomials. It is the unique
minimizer if and only if it has $n$ distinct real roots, each strictly inside a component
interval. A root at either endpoint of a gap is not interior.

Source: S. Foucart and J. B. Lasserre, *Computation of Chebyshev Polynomials for Union of
Intervals*, Comput. Methods Funct. Theory 19 (2019), no. 4, 625–641,
[DOI](https://doi.org/10.1007/s40315-019-00285-w), read in
[arXiv:1903.04335v1](https://arxiv.org/pdf/1903.04335v1), (24), p. 5, and
Proposition 7 with (64)–(68), p. 13. The paper normalizes the hull into
$[-1,1]$; the statement for arbitrary real endpoints is proved here. -/
theorem unique_minimizer_iff_interior_roots {m n : ℕ} (a b : Fin (m + 1) → ℝ)
    (ab : ∀ i, a i < b i) (sep : ∀ i j, i < j → b i < a j) (w : ℝ → ℝ)
    (hw : ContinuousOn w (⋃ i, Icc (a i) (b i))) (wp : ∀ x ∈ ⋃ i, Icc (a i) (b i), 0 < w x)
    (p : ℝ[X]) (hp : p.IsMonicOfDegree n) :
    let J := fun q : ℝ[X] ↦ ∫ x in ⋃ i, Icc (a i) (b i), |q.eval x| / w x
    (∀ q, q.IsMonicOfDegree n → J p ≤ J q) →
    ((∀ q, q.IsMonicOfDegree n → J q = J p → q = p) ↔
      p.roots.card = n ∧ p.roots.Nodup ∧ ∀ r ∈ p.roots, ∃ i, r ∈ Ioo (a i) (b i)) := by
  classical
  dsimp only; intro opt
  have W : Weight (unionI a b) w := ⟨isCompact_iUnion fun i ↦ isCompact_Icc, hw, wp⟩
  have M := (optimal_iff W hp).mp opt
  constructor
  · intro uniq; obtain ⟨cnt, simple⟩ := all_real_simple W (nonnull ab) hp M
    refine ⟨cnt, simple, fun r hr ↦ ?_⟩; by_contra! out
    obtain ⟨q, qd, eq, ne⟩ := move_root ab sep W hp M ((mem_roots hp.monic.ne_zero).mp hr) out
    exact ne (uniq q qd eq)
  · rintro ⟨cnt, simple, inside⟩ q hq same; apply sub_eq_zero.mp; by_contra ne
    have nz : n ≠ 0 := by
      intro z; rw [z, isMonicOfDegree_zero_iff] at hp hq; simp [hp, hq] at ne
    have d := hq.natDegree_sub_lt nz hp
    apply ne; apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (s := p.roots.toFinset)
    · intro r hr; have mem := Multiset.mem_toFinset.mp hr
      obtain ⟨i, hi⟩ := inside r mem
      have int := interior_mono (subset_iUnion (fun i ↦ Icc (a i) (b i)) i)
      have root := (mem_roots hp.monic.ne_zero).mp mem
      have nd : p.derivative.eval r ≠ 0 := by
        intro z; have e := (one_lt_rootMultiplicity_iff_isRoot hp.monic.ne_zero).mpr ⟨root, z⟩
        rw [← count_roots] at e; have := Multiset.nodup_iff_count_le_one.mp simple r; omega
      rw [eval_sub, common_root W hp hq M same (int (by simpa using hi)) root nd, root, sub_self]
    · simpa [Multiset.toFinset_card_of_nodup simple, cnt] using d

end Polynomial.WeightedApproximation
