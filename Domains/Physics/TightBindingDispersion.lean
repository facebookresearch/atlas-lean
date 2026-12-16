/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.QuantumMechanics.TightBindingImpurityChain
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dispersion and bandwidth of the one-dimensional nearest-neighbour tight-binding chain

For lattice spacing `a > 0`, on-site energy `ε₀` and nearest-neighbour hopping `-t`, the dispersion
`E(k) = ε₀ - 2t cos(ka)` on `[-π/a, π/a]` has bandwidth `4|t|`. For `t > 0`, the discrete Fourier
transform diagonalizes the Hamiltonian on `ℓ²(ℤ)`.

## Main declarations

* `tightBindingDispersion`: the dispersion relation `E(k) = ε₀ - 2t cos(ka)`.
* `brillouinZoneMeasure`: the Fourier measure `(a/(2π)) dk` on `[-π/a, π/a]`.
* `tightBinding_dispersion_bandwidth`: Fourier diagonalization, spectrum, extrema and
  exact bandwidth, including the `t < 0` and `t = 0` cases.

## References

* [N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Ch. 10)][ashcroft1976solid].
* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*
  (Vol. III, §13-2, Eq. (13.13) and Fig. 13-3)][feynman2010lecturesIII].
* [S. H. Simon, *The Oxford Solid State Basics* (Ch. 11)][simon2013solid].
-/

namespace WantedExt.Physics.TightBindingDispersion

open Domains.Physics.QuantumMechanics.TightBindingImpurityChain

@[expose] public section

/-- **Dispersion of the one-dimensional nearest-neighbour tight-binding chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10; Feynman, Leighton and Sands, *The Feynman Lectures
on Physics*, Vol. III, Section 13-2; Simon, *The Oxford Solid State Basics*, Chapter 11,
Section 11.2).

For real parameters $\varepsilon_0$, $t$, $a$ and wave number $k$, the dispersion is
$E(k) = \varepsilon_0 - 2t\cos(ka)$. For lattice spacing $a > 0$, the first Brillouin zone is
$[-\pi/a, \pi/a]$ and the hopping matrix element is $-t$. When also $t > 0$, this is the free
dispersion in
`Domains.Physics.QuantumMechanics.TightBindingImpurityChain.tightBinding_impurityChain`, with
$F = 0$, $A = t$, $E_0 = \varepsilon_0$ and $b = a$. -/
noncomputable def tightBindingDispersion (ε₀ t a k : ℝ) : ℝ :=
  ε₀ - 2 * t * Real.cos (k * a)

/-- **Fourier measure on the first Brillouin zone of the one-dimensional chain** (Ashcroft and
Mermin, *Solid State Physics*, Chapter 10).

For real lattice parameter $a$, `brillouinZoneMeasure` $a$ is Lebesgue measure on $\mathbb R$,
scaled by `ENNReal.ofReal` $(a/(2\pi))$ and restricted to $[-\pi/a, \pi/a]$. For $a > 0$ its density
on that interval is $a/(2\pi)$; for $a \le 0$ it is the zero measure. -/
noncomputable def brillouinZoneMeasure (a : ℝ) : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (a / (2 * Real.pi)) • MeasureTheory.volume).restrict
    (Set.Icc (-Real.pi / a) (Real.pi / a))

end

open MeasureTheory Set Filter
open scoped ENNReal
open MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

-- Lebesgue measure on one period becomes probability Haar measure after normalization.
private lemma normalized_volume (P : ℝ) [hP : Fact (0 < P)] :
    ENNReal.ofReal P⁻¹ • (volume : Measure (AddCircle P)) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ← ENNReal.ofReal_mul (inv_pos.mpr hP.out).le, inv_mul_cancel₀ hP.out.ne',
    ENNReal.ofReal_one, one_smul]

-- Pull back along the negative quotient map, with its inverse defined on a half-open period.
private lemma exists_fourier {a : ℝ} (ha : 0 < a) :
    ∃ F : lp (fun _ : ℤ => ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (brillouinZoneMeasure a),
      ∀ n : ℤ, ⇑(F (lp.single 2 n (1 : ℂ))) =ᵐ[brillouinZoneMeasure a] fun k =>
        Complex.exp (-(↑(k * n * a)) * Complex.I) := by
  let P := 2 * Real.pi / a
  let l := -Real.pi / a
  have hP : 0 < P := by dsimp [P]; positivity
  let : Fact (0 < P) := ⟨hP⟩
  have hzone : brillouinZoneMeasure a =
      ENNReal.ofReal P⁻¹ • volume.restrict (Ioc l (l + P)) := by
    rw [brillouinZoneMeasure, Measure.restrict_smul, restrict_Ioc_eq_restrict_Icc]
    simp only [P, l, inv_div]
    congr 3
    ring
  let q : ℝ → AddCircle P := fun k => -(k : AddCircle P)
  let r : AddCircle P → ℝ := fun x => (AddCircle.equivIoc P l (-x) : ℝ)
  have hq : MeasurePreserving q (brillouinZoneMeasure a) AddCircle.haarAddCircle := by
    rw [hzone, ← normalized_volume P]
    apply MeasurePreserving.smul_measure
    exact (Measure.measurePreserving_neg volume).comp (AddCircle.measurePreserving_mk P l)
  have hr : MeasurePreserving r AddCircle.haarAddCircle (brillouinZoneMeasure a) := by
    rw [hzone, ← normalized_volume P]
    apply MeasurePreserving.smul_measure
    exact ((measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc P)).comp (Measure.measurePreserving_neg volume)
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ q hq
  have hU : Function.Surjective U := by
    intro y
    let v := Lp.compMeasurePreserving r hr y
    refine ⟨v, Lp.ext ?_⟩
    have hmem : ∀ᵐ k ∂brillouinZoneMeasure a, k ∈ Ioc l (l + P) := by
      rw [hzone]
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    filter_upwards [Lp.coeFn_compMeasurePreserving v hq,
      hq.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving y hr), hmem]
      with k hk hv hkl
    change Lp.compMeasurePreserving q hq v k = y k
    calc _ = v (q k) := hk
      _ = y (r (q k)) := hv
      _ = y k := by simp [q, r, AddCircle.equivIoc_coe_eq hkl]
  let b := @fourierBasis P _
  refine ⟨b.repr.symm.trans (LinearIsometryEquiv.ofSurjective U hU), fun n => ?_⟩
  rw [← b.repr_self n, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  change ⇑(Lp.compMeasurePreserving q hq (b n)) =ᵐ[_] _
  refine (Lp.coeFn_compMeasurePreserving _ hq).trans ?_
  have hb : ⇑(b n) =ᵐ[AddCircle.haarAddCircle] fourier n := by
    rw [show ⇑b = _ from coe_fourierBasis]
    exact coeFn_fourierLp 2 n
  refine (hq.quasiMeasurePreserving.ae_eq_comp hb).trans (.of_forall fun k => ?_)
  change fourier n (-(k : AddCircle P)) = _
  rw [← AddCircle.coe_neg, fourier_coe_apply]
  congr 1
  simp only [P, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_intCast]
  field_simp [ha.ne', Real.pi_ne_zero]

private noncomputable abbrev Lattice := lp (fun _ : ℤ => ℂ) 2

private noncomputable abbrev site (n : ℤ) : Lattice := lp.single 2 n 1

-- A lattice delta couples only to its two neighbours.
private lemma apply_site {ε₀ t : ℝ} (T : Lattice →L[ℂ] Lattice)
    (hT : ∀ x, ⇑(T x) = tightBindingHamiltonian ε₀ t 0 ⇑x) (n : ℤ) :
    T (site n) = (ε₀ : ℂ) • site n - (t : ℂ) • (site (n + 1) + site (n - 1)) := by
  apply lp.ext
  rw [hT]
  funext j
  change ((ε₀ : ℂ) + (0 : ℝ) * _) * site n j -
      (t : ℂ) * (site n (j + 1) + site n (j - 1)) =
    (ε₀ : ℂ) * site n j - (t : ℂ) * (site (n + 1) j + site (n - 1) j)
  simp only [site, lp.single_apply, Pi.single_apply, Complex.ofReal_zero, zero_mul, add_zero,
    show j + 1 = n ↔ j = n - 1 by omega, show j - 1 = n ↔ j = n + 1 by omega]
  rw [add_comm (ite (j = n - 1) _ _)]

private noncomputable abbrev phase (a k : ℝ) (n : ℤ) := Complex.exp (-(↑(k * n * a)) * Complex.I)

-- The plane-wave identity also gives the multiplier on the Fourier image of a delta.
private lemma phase_recurrence {ε₀ t a : ℝ} (ht : 0 < t) (ha : 0 < a) (k : ℝ) (n : ℤ) :
    (ε₀ : ℂ) * phase a k n - t * (phase a k (n + 1) + phase a k (n - 1)) =
      (tightBindingDispersion ε₀ t a k : ℂ) * phase a k n := by
  have h := congrFun ((tightBinding_impurityChain (E₀ := ε₀) ht).2.1 a (-k) ha) n
  simpa [tightBindingHamiltonian, tightBindingDispersion, phase, neg_mul] using h

private noncomputable abbrev symbol (ε₀ t a k : ℝ) : ℂ := tightBindingDispersion ε₀ t a k

private lemma continuous_symbol (ε₀ t a : ℝ) : Continuous (symbol ε₀ t a) :=
  Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_id.mul continuous_const))))

private lemma bounded_symbol (ε₀ t a : ℝ) : MemLp (symbol ε₀ t a) ∞ (brillouinZoneMeasure a) := by
  apply memLp_top_of_bound (continuous_symbol ε₀ t a).aestronglyMeasurable (|ε₀| + |2 * t|)
  filter_upwards with k
  simp only [symbol, Complex.norm_real, Real.norm_eq_abs, tightBindingDispersion]
  calc |ε₀ - 2 * t * Real.cos (k * a)| ≤ |ε₀| + |2 * t * Real.cos (k * a)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) _

private lemma intertwines {ε₀ t a : ℝ} (ht : 0 < t) (ha : 0 < a) (T : Lattice →L[ℂ] Lattice)
    (hT : ∀ x, ⇑(T x) = tightBindingHamiltonian ε₀ t 0 ⇑x)
    (F : Lattice ≃ₗᵢ[ℂ] Lp ℂ 2 (brillouinZoneMeasure a))
    (hF : ∀ n, ⇑(F (site n)) =ᵐ[brillouinZoneMeasure a] fun k => phase a k n) (x : Lattice) :
    F (T x) = lpMulCLM _ (bounded_symbol ε₀ t a) (F x) := by
  let M := lpMulCLM _ (bounded_symbol ε₀ t a)
  -- Check the identity on lattice deltas, then sum their expansion in ℓ².
  have hsite (n : ℤ) : F (T (site n)) = M (F (site n)) := by
    rw [apply_site T hT, map_sub, map_smul, map_smul, map_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((ε₀ : ℂ) • F (site n))
      ((t : ℂ) • (F (site (n + 1)) + F (site (n - 1)))),
      Lp.coeFn_smul (ε₀ : ℂ) (F (site n)),
      Lp.coeFn_smul (t : ℂ) (F (site (n + 1)) + F (site (n - 1))),
      Lp.coeFn_add (F (site (n + 1))) (F (site (n - 1))),
      lpMulCLM_apply (bounded_symbol ε₀ t a) (F (site n)), hF n, hF (n + 1), hF (n - 1)]
      with k hsub he ht' hadd hM hn hp hm
    change _ = lpMulCLM _ _ _ k
    rw [hsub, Pi.sub_apply, he, ht', Pi.smul_apply, Pi.smul_apply, hadd, Pi.add_apply,
      hM, hn, hp, hm]
    exact phase_recurrence ht ha k n
  let f := F.toContinuousLinearEquiv.toContinuousLinearMap
  have hx := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) x
  apply (hx.mapL (f.comp T)).unique
  refine (hx.mapL (M.comp f)).congr_fun fun n => ?_
  have hs : lp.single 2 n (x n) = x n • site n := by
    rw [← lp.single_smul]; simp
  simp only [hs, ContinuousLinearMap.comp_apply, map_smul]
  exact congrArg (x n • ·) (hsite n)

private lemma energy_bounds (ε₀ t a k : ℝ) :
    tightBindingDispersion ε₀ t a k ∈ Icc (ε₀ - 2 * |t|) (ε₀ + 2 * |t|) := by
  have h : |2 * t * Real.cos (k * a)| ≤ |2 * t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rcases abs_le.mp h with ⟨hl, hu⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hl hu
  constructor <;> dsimp [tightBindingDispersion] <;> linarith

private lemma energy_zero (ε₀ t a : ℝ) : tightBindingDispersion ε₀ t a 0 = ε₀ - 2 * t := by
  simp [tightBindingDispersion]

private lemma energy_edge (ε₀ t : ℝ) {a : ℝ} (ha : 0 < a) :
    tightBindingDispersion ε₀ t a (Real.pi / a) = ε₀ + 2 * t := by
  simp [tightBindingDispersion, div_mul_cancel₀ _ ha.ne']

private lemma energy_even (ε₀ t a k : ℝ) :
    tightBindingDispersion ε₀ t a (-k) = tightBindingDispersion ε₀ t a k := by
  simp [tightBindingDispersion]

private lemma cos_anti {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun k => Real.cos (k * a)) (Icc 0 (Real.pi / a)) := by
  intro x hx y hy hxy
  exact Real.strictAntiOn_cos ⟨mul_nonneg hx.1 ha.le, (le_div_iff₀ ha).mp hx.2⟩
    ⟨mul_nonneg hy.1 ha.le, (le_div_iff₀ ha).mp hy.2⟩ (mul_lt_mul_of_pos_right hxy ha)

-- On a single zone the two signs of the wave number are the only degeneracy.
private lemma eq_or_eq_neg_of_energy_eq {ε₀ t a k j : ℝ} (ht : t ≠ 0) (ha : 0 < a)
    (hk : k ∈ Icc (-Real.pi / a) (Real.pi / a)) (hj : j ∈ Icc (-Real.pi / a) (Real.pi / a))
    (he : tightBindingDispersion ε₀ t a k = tightBindingDispersion ε₀ t a j) : k = j ∨ k = -j := by
  have hcos := mul_left_cancel₀ (mul_ne_zero two_ne_zero ht) (sub_right_inj.mp he)
  have habs {x : ℝ} (hx : x ∈ Icc (-Real.pi / a) (Real.pi / a)) : |x| ∈ Icc 0 (Real.pi / a) :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by simpa only [neg_div] using hx.1, hx.2⟩⟩
  apply abs_eq_abs.mp ((cos_anti ha).injOn (habs hk) (habs hj) ?_)
  have hc (x : ℝ) : Real.cos (|x| * a) = Real.cos (x * a) := by
    rw [← Real.cos_abs (x * a), abs_mul, abs_of_pos ha]
  exact (hc k).trans (hcos.trans (hc j).symm)

-- Every neighbourhood of a point of the closed zone meets its interior in positive measure,
-- including at an endpoint. Thus a continuous symbol has its full image as essential range.
private lemma zone_essentialRange {a : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hf : Continuous f) :
    essentialRange f (brillouinZoneMeasure a) = f '' Icc (-Real.pi / a) (Real.pi / a) := by
  let l := -Real.pi / a
  let u := Real.pi / a
  have hlu : l < u := by dsimp [l, u]; exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) ha
  have hc : 0 < ENNReal.ofReal (a / (2 * Real.pi)) := ENNReal.ofReal_pos.mpr (by positivity)
  ext z
  constructor
  · intro hz
    apply (isCompact_Icc.image hf).isClosed.closure_eq.subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    have h := hz ε hε
    rw [brillouinZoneMeasure, Measure.restrict_apply (hf.measurable measurableSet_ball)] at h
    obtain ⟨x, hx, hzone⟩ := nonempty_of_measure_ne_zero h.ne'
    exact ⟨f x, ⟨x, hzone, rfl⟩, (dist_comm _ _).trans_lt hx⟩
  · rintro ⟨k, hk, rfl⟩ ε hε
    let U := f ⁻¹' Metric.ball (f k) ε
    have hopen : IsOpen U := Metric.isOpen_ball.preimage hf
    have hk' : k ∈ closure (Ioo l u) := by rwa [closure_Ioo hlu.ne]
    have hpos := (hopen.inter isOpen_Ioo).measure_pos volume
      (mem_closure_iff.mp hk' U hopen (Metric.mem_ball_self hε))
    rw [brillouinZoneMeasure, Measure.restrict_apply hopen.measurableSet, smul_apply, smul_eq_mul]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hc.ne' (hpos.trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne')

private lemma essentialRange_symbol {ε₀ t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    essentialRange (symbol ε₀ t a) (brillouinZoneMeasure a) =
      Complex.ofReal '' Icc (ε₀ - 2 * t) (ε₀ + 2 * t) := by
  rw [zone_essentialRange ha (continuous_symbol ε₀ t a)]
  ext z
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨_, by simpa [abs_of_pos ht] using energy_bounds ε₀ t a k, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hu : 0 ≤ Real.pi / a := (div_pos Real.pi_pos ha).le
    rw [← energy_zero ε₀ t a, ← energy_edge ε₀ t ha] at hv
    have hcont : Continuous (tightBindingDispersion ε₀ t a) :=
      continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.mul continuous_const)))
    obtain ⟨k, hk, rfl⟩ := intermediate_value_Icc hu hcont.continuousOn hv
    exact ⟨k, ⟨by simpa only [neg_div] using (neg_nonpos.mpr hu).trans hk.1, hk.2⟩, rfl⟩

private lemma level_null {ε₀ t a : ℝ} (ht : 0 < t) (ha : 0 < a) (z : ℂ) :
    brillouinZoneMeasure a {k | symbol ε₀ t a k = z} = 0 := by
  rw [brillouinZoneMeasure, Measure.restrict_apply
    (isClosed_eq (continuous_symbol ε₀ t a) continuous_const).measurableSet, smul_apply,
    smul_eq_mul, mul_eq_zero]
  right
  apply Set.Finite.measure_zero
  let s := {k | symbol ε₀ t a k = z} ∩ Icc (-Real.pi / a) (Real.pi / a)
  change s.Finite
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · simp [hs]
  · apply ((Set.finite_singleton (-j)).insert j).subset
    intro k hk
    have he : symbol ε₀ t a k = symbol ε₀ t a j := hk.1.trans hj.1.symm
    simpa using eq_or_eq_neg_of_energy_eq ht.ne' ha hk.2 hj.2 (Complex.ofReal_injective he)

-- Conjugation preserves the spectrum and sends any eigenvector to an eigenvector.
private lemma spectral_band {ε₀ t a : ℝ} (ht : 0 < t) (ha : 0 < a) (T : Lattice →L[ℂ] Lattice)
    (F : Lattice ≃ₗᵢ[ℂ] Lp ℂ 2 (brillouinZoneMeasure a))
    (h : ∀ x, F (T x) = lpMulCLM _ (bounded_symbol ε₀ t a) (F x)) :
    spectrum ℂ T = Complex.ofReal '' Icc (ε₀ - 2 * t) (ε₀ + 2 * t) ∧
      ∀ z : ℂ, ¬ Module.End.HasEigenvalue T.toLinearMap z := by
  let : IsFiniteMeasure (brillouinZoneMeasure a) := ⟨by
    rw [brillouinZoneMeasure, Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let M := lpMulCLM _ (bounded_symbol ε₀ t a)
  have hconj : F.conjStarAlgEquiv T = M := by
    ext1 y
    simpa using h (F.symm y)
  constructor
  · calc spectrum ℂ T = spectrum ℂ (F.conjStarAlgEquiv T) := (AlgEquiv.spectrum_eq _ _).symm
      _ = _ := by
        rw [hconj]
        exact (spectrum_lpMulCLM _).trans (essentialRange_symbol ht ha)
  · intro z hz
    obtain ⟨x, hx, hx₀⟩ := hz.exists_hasEigenvector
    have hx' : T x = z • x := Module.End.mem_eigenspace_iff.mp hx
    have hv : Module.End.HasEigenvalue M.toLinearMap z := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := F x)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun he => hx₀ (F.map_eq_zero_iff.mp he)⟩
      change M (F x) = z • F x
      rw [← h, hx', map_smul]
    have hpos := (hasEigenvalue_lpMulCLM_iff (bounded_symbol ε₀ t a) z).mp hv
    exact (level_null ht ha z).not_gt hpos

public section

/-- **Dispersion and bandwidth of the one-dimensional nearest-neighbour tight-binding chain**
(For the plane-wave dispersion and band edges, see Feynman, Leighton and Sands, *The Feynman
Lectures on Physics*, Vol. III, §13-2, Eq. (13.13) and Fig. 13-3. For tight-binding background, see
Ashcroft and Mermin, *Solid State Physics*, Chapter 10, pp. 176–182, and Simon, *The Oxford Solid
State Basics*, Chapter 11, §11.2, pp. 103–106.)

Let `a > 0`, `ε₀ ∈ ℝ` and `t ∈ ℝ`, and let `H = tightBindingHamiltonian ε₀ t 0` be the
translation-invariant nearest-neighbour tight-binding Hamiltonian on `ℓ²(ℤ; ℂ)`.

1. For `t > 0`: every bounded operator `T` on `ℓ²(ℤ)` restricting `H` that is self-adjoint
   (such a `T` exists by `tightBinding_impurityChain`) is conjugated by the unitary discrete
   Fourier transform `F` from `ℓ²(ℤ)` onto `L²([-π/a, π/a], (a/(2π)) dk)` — pinned by
   `F δ_n = exp(-i k n a)` a.e. on lattice basis vectors `lp.single 2 n 1`, which fixes `F` by
   linearity and continuity — to the operator of multiplication by `E(k) = ε₀ - 2t cos(ka)`;
   the spectrum of `T` is purely continuous and equals the closed interval
   `[ε₀ - 2t, ε₀ + 2t]`.
2. For `t > 0`, over `k ∈ [-π/a, π/a]` the dispersion `E` is even, strictly increasing on
   `[0, π/a]` and strictly decreasing on `[-π/a, 0]`, attains its unique minimum
   `E_min = ε₀ - 2t` at the zone center `k = 0` and its maximum `E_max = ε₀ + 2t` at the zone
   boundaries `k = ±π/a`, and the exact bandwidth is `W = E_max - E_min = 4t`.
3. For `t < 0` the dispersion keeps the same formula with minimum `ε₀ - 2|t|` at `k = ±π/a`,
   maximum `ε₀ + 2|t|` at `k = 0`, and bandwidth `4|t|`; for `t = 0` the band collapses to the
   flat level `ε₀`.

The conjugation identity is stated as equality in `L²` with the multiplication action holding
almost everywhere, the `L²` reading of the pointwise identity
`(F H F⁻¹ ψ̂)(k) = E(k)ψ̂(k)`. The Fourier convention is `δ_n ↦ exp(-i k n a)`; since `E` is
even, the opposite sign gives the same conjugation. -/
theorem tightBinding_dispersion_bandwidth {ε₀ t a : ℝ} (ha : 0 < a) :
    (0 < t →
      (∀ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        (∀ x, ⇑(T x) = tightBindingHamiltonian ε₀ t 0 ⇑x) →
        IsSelfAdjoint T →
        (∃ F : lp (fun _ : ℤ => ℂ) 2 ≃ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a),
          (∀ n : ℤ, ⇑(F (lp.single 2 n (1 : ℂ))) =ᵐ[brillouinZoneMeasure a] fun k =>
            Complex.exp (-(↑(k * n * a)) * Complex.I)) ∧
          ∃ M : MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a) →L[ℂ]
            MeasureTheory.Lp ℂ 2 (brillouinZoneMeasure a),
            (∀ y, ⇑(M y) =ᵐ[brillouinZoneMeasure a] fun k =>
              ↑(tightBindingDispersion ε₀ t a k) * ⇑y k) ∧
            ∀ x, F (T x) = M (F x)) ∧
        spectrum ℂ T = Complex.ofReal '' (Set.Icc (ε₀ - 2 * t) (ε₀ + 2 * t)) ∧
        ∀ μ : ℂ, ¬ Module.End.HasEigenvalue T.toLinearMap μ) ∧
      (∀ k : ℝ, tightBindingDispersion ε₀ t a (-k) = tightBindingDispersion ε₀ t a k) ∧
      StrictMonoOn (tightBindingDispersion ε₀ t a) (Set.Icc 0 (Real.pi / a)) ∧
      StrictAntiOn (tightBindingDispersion ε₀ t a) (Set.Icc (-Real.pi / a) 0) ∧
      tightBindingDispersion ε₀ t a 0 = ε₀ - 2 * t ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        ε₀ - 2 * t ≤ tightBindingDispersion ε₀ t a k) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ - 2 * t → k = 0) ∧
      tightBindingDispersion ε₀ t a (Real.pi / a) = ε₀ + 2 * t ∧
      tightBindingDispersion ε₀ t a (-Real.pi / a) = ε₀ + 2 * t ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k ≤ ε₀ + 2 * t) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ + 2 * t → k = Real.pi / a ∨ k = -Real.pi / a) ∧
      (ε₀ + 2 * t) - (ε₀ - 2 * t) = 4 * t) ∧
    (t < 0 →
      tightBindingDispersion ε₀ t a 0 = ε₀ + 2 * |t| ∧
      tightBindingDispersion ε₀ t a (Real.pi / a) = ε₀ - 2 * |t| ∧
      tightBindingDispersion ε₀ t a (-Real.pi / a) = ε₀ - 2 * |t| ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k ≤ ε₀ + 2 * |t|) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ + 2 * |t| → k = 0) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        ε₀ - 2 * |t| ≤ tightBindingDispersion ε₀ t a k) ∧
      (∀ k ∈ Set.Icc (-Real.pi / a) (Real.pi / a),
        tightBindingDispersion ε₀ t a k = ε₀ - 2 * |t| → k = Real.pi / a ∨ k = -Real.pi / a) ∧
      (ε₀ + 2 * |t|) - (ε₀ - 2 * |t|) = 4 * |t|) ∧
    (t = 0 → ∀ k : ℝ, tightBindingDispersion ε₀ t a k = ε₀) := by
  have hu : 0 ≤ Real.pi / a := (div_pos Real.pi_pos ha).le
  have hl : -Real.pi / a ≤ 0 := by simpa only [neg_div] using neg_nonpos.mpr hu
  have hnegEdge : tightBindingDispersion ε₀ t a (-Real.pi / a) = ε₀ + 2 * t := by
    rw [neg_div, energy_even, energy_edge ε₀ t ha]
  have center (ht : t ≠ 0) {k} (hk : k ∈ Icc (-Real.pi / a) (Real.pi / a))
      (he : tightBindingDispersion ε₀ t a k = ε₀ - 2 * t) : k = 0 := by
    simpa using eq_or_eq_neg_of_energy_eq ht ha hk ⟨hl, hu⟩ (he.trans (energy_zero ε₀ t a).symm)
  have edge (ht : t ≠ 0) {k} (hk : k ∈ Icc (-Real.pi / a) (Real.pi / a))
      (he : tightBindingDispersion ε₀ t a k = ε₀ + 2 * t) :
      k = Real.pi / a ∨ k = -Real.pi / a := by
    simpa only [neg_div] using eq_or_eq_neg_of_energy_eq ht ha hk ⟨hl.trans hu, le_rfl⟩
      (he.trans (energy_edge ε₀ t ha).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    have hmono : StrictMonoOn (tightBindingDispersion ε₀ t a) (Icc 0 (Real.pi / a)) := by
      intro x hx y hy hxy
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left (cos_anti ha hx hy hxy) (by positivity)) _
    have bounds (k : ℝ) := energy_bounds ε₀ t a k
    simp only [abs_of_pos ht] at bounds
    refine ⟨?_, energy_even ε₀ t a, hmono, ?_, energy_zero ε₀ t a, fun k _ => (bounds k).1,
      fun _ => center ht.ne', energy_edge ε₀ t ha, hnegEdge, fun k _ => (bounds k).2,
      fun _ => edge ht.ne', by ring⟩
    · intro T hT _
      obtain ⟨F, hF⟩ := exists_fourier ha
      have h := intertwines ht ha T hT F hF
      exact ⟨⟨F, hF, _, lpMulCLM_apply (bounded_symbol ε₀ t a), h⟩, spectral_band ht ha T F h⟩
    · intro x hx y hy hxy
      rw [← energy_even ε₀ t a x, ← energy_even ε₀ t a y]
      apply hmono _ _ (neg_lt_neg hxy)
      · exact ⟨neg_nonneg.mpr hy.2, by simpa only [neg_div, neg_le] using hy.1⟩
      · exact ⟨neg_nonneg.mpr hx.2, by simpa only [neg_div, neg_le] using hx.1⟩
  · intro ht
    have hmax : ε₀ + 2 * |t| = ε₀ - 2 * t := by rw [abs_of_neg ht]; ring
    have hmin : ε₀ - 2 * |t| = ε₀ + 2 * t := by rw [abs_of_neg ht]; ring
    exact ⟨(energy_zero ε₀ t a).trans hmax.symm, (energy_edge ε₀ t ha).trans hmin.symm,
      hnegEdge.trans hmin.symm, fun k _ => (energy_bounds ε₀ t a k).2,
      fun _ hk he => center ht.ne hk (he.trans hmax), fun k _ => (energy_bounds ε₀ t a k).1,
      fun _ hk he => edge ht.ne hk (he.trans hmin), by ring⟩
  · rintro rfl k
    simp [tightBindingDispersion]

end

end WantedExt.Physics.TightBindingDispersion
