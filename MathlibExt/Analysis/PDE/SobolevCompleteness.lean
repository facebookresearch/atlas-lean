/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import MathlibExt.Analysis.FunctionalAnalysis.LpGeometry

/-!
# Completeness of Sobolev spaces on open domains

For an open set `U ⊆ ℝⁿ`, the Sobolev space `W^{k,p}(U)` with its standard norm is a Banach
space: every Cauchy sequence converges, with each weak derivative converging in `L^p(U)` to the
weak derivative of the limit. For `p = 2`, `H^k(U) = W^{k,2}(U)` is a Hilbert space under the sum
of the `L²` inner products of the weak derivatives; for `1 < p < ∞`, `W^{k,p}(U)` is reflexive
and separable.

The isometric model is the closed subspace of the finite `ℓᵖ` product of derivative coordinates
that obey the test-function identities. At finite exponents greater than one, integrating a
scalar midpoint estimate gives uniform convexity of this model.
-/

@[expose] public section

namespace WantedExt.Analysis.SobolevCompletenessWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (MemSobolevOn sobolevNorm IsWeakDerivOn isWeakDerivOn_zero_self multiIndices weakDerivNorm)

noncomputable def sobolevInnerSum {n : ℕ} (k : ℕ) (U : Set (E n))
    (Gu Gv : (Fin n → ℕ) → E n → ℝ) : ℝ :=
  ∑ α ∈ multiIndices n k, ∫ x in U, Gu α x * Gv α x

noncomputable def sobolevNormDisplayed {n : ℕ} (k : ℕ) (p : ℝ≥0∞) (U : Set (E n))
    (f : E n → ℝ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ α ∈ multiIndices n k, weakDerivNorm U p α f
  else (∑ α ∈ multiIndices n k, weakDerivNorm U p α f ^ p.toReal) ^ (1 / p.toReal : ℝ)

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (mixedDeriv partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace Distributions
open Metric TopologicalSpace
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted
  (exists_subseq_tendsto_real_dual_of_norm_le)

variable {n k : ℕ} {U : Set (E n)} {p : ℝ≥0∞} {a : Fin n → ℕ}
  {f g h : E n → ℝ}

/-! ### Weak derivatives and their norms -/

private theorem zero_mem : (0 : Fin n → ℕ) ∈ multiIndices n k := by
  simp [multiIndices, Fintype.mem_piFinset]

private theorem finite_weak_rep (hf : MemSobolevOn k p U f) (ha : a ∈ multiIndices n k) :
    ∃ g, MemLp g p (volume.restrict U) ∧ IsWeakDerivOn U a f g := by
  have hs : weakDerivNorm U p a f < ⊤ :=
    (Finset.single_le_sum (f := fun i => weakDerivNorm U p i f) (fun _ _ =>
        zero_le) ha).trans_lt hf.2
  unfold weakDerivNorm at hs
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hs
  obtain ⟨hg, hfin⟩ := iInf_lt_iff.mp hg
  exact ⟨g, hfin, hg.2⟩

private theorem mem_of_reps (hf : MemLp f p (volume.restrict U))
    (hw : ∀ a ∈ multiIndices n k, ∃ g, MemLp g p (volume.restrict U) ∧ IsWeakDerivOn U a f g) :
    MemSobolevOn k p U f := by
  refine ⟨hf, ENNReal.sum_lt_top.mpr fun a ha => ?_⟩
  obtain ⟨g, hg, hgw⟩ := hw a ha
  exact (iInf₂_le g ⟨hg.aestronglyMeasurable, hgw⟩ :
      weakDerivNorm U p a f ≤ _).trans_lt hg.eLpNorm_lt_top

private theorem weak_congr (hf : f =ᵐ[volume.restrict U] h) {g' : E n → ℝ}
    (hg : g =ᵐ[volume.restrict U] g') (hw : IsWeakDerivOn U a f g) : IsWeakDerivOn U a h g' := by
  refine ⟨hw.1.congr hf, hw.2.1.congr hg, fun ψ hψ => ?_⟩
  calc
    _ = ∫ x in U, f x * mixedDeriv a ψ x := integral_congr_ae (hf.symm.mul .rfl)
    _ = _ := hw.2.2 ψ hψ
    _ = _ := congrArg (_ * ·) (integral_congr_ae (hg.mul (.rfl (f := ψ))))

private theorem integrable_test (hU : IsOpen U) (hf : LocallyIntegrableOn f U)
    {ψ : E n → ℝ} (hψ : IsTestFunctionOn U ψ) :
    Integrable (fun x => f x * ψ x) (volume.restrict U) := by
  let φ : 𝓓((⟨U, hU⟩ : Opens (E n)), ℝ) := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  have hprod : Integrable (fun x => ψ x • f x) volume := φ.integrable_smul hf
  have hUprod : Integrable (fun x => ψ x • f x) (volume.restrict U) :=
    hprod.mono_measure Measure.restrict_le_self
  simpa only [smul_eq_mul, mul_comm] using hUprod

private theorem test_ext (hU : IsOpen U) (hg : LocallyIntegrableOn g U) (hh :
    LocallyIntegrableOn h U)
    (hw : ∀ ψ, IsTestFunctionOn U ψ → (∫ x in U, g x * ψ x) = ∫ x in U, h x * ψ x) :
    g =ᵐ[volume.restrict U] h := by
  apply (ae_restrict_iff' hU.measurableSet).mpr
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.sub hh)
  have hz' : ∀ᵐ x ∂volume, x ∈ U → (g - h) x = 0 := by
    apply hz
    intro ψ hsm hc hs
    let hψ : IsTestFunctionOn U ψ := ⟨hsm, hc, hs⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
        U) (fun x hx => show ψ x • (g - h) x = 0 by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul])]
    have he := integral_sub (integrable_test hU hg hψ) (integrable_test hU hh hψ)
    simpa only [smul_eq_mul, Pi.sub_apply, mul_comm (ψ _) _, sub_mul, hw ψ hψ, sub_self] using he
  filter_upwards [hz'] with x hx hxU using sub_eq_zero.mp (hx hxU)

private theorem weak_unique (hU : IsOpen U) (hg : IsWeakDerivOn U a f g) (hh :
    IsWeakDerivOn U a f h) :
    g =ᵐ[volume.restrict U] h := by
  refine test_ext hU hg.2.1 hh.2.1 fun ψ hψ => ?_
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
    ((hg.2.2 ψ hψ).symm.trans (hh.2.2 ψ hψ))

private theorem weak_norm (hU : IsOpen U) (hg : AEStronglyMeasurable g (volume.restrict U))
    (hw : IsWeakDerivOn U a f g) : weakDerivNorm U p a f = eLpNorm g p (volume.restrict U) := by
  apply le_antisymm (iInf₂_le g ⟨hg, hw⟩)
  exact le_iInf₂ fun _ hh => (eLpNorm_congr_ae (weak_unique hU hw hh.2)).le

private theorem inner_well_defined (hU : IsOpen U) {v : E n → ℝ}
    {G H G' H' : (Fin n → ℕ) → E n → ℝ}
    (hG : ∀ a ∈ multiIndices n k, MemLp (G a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a f (G a))
    (hH : ∀ a ∈ multiIndices n k, MemLp (H a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a v (H a))
    (hG' : ∀ a ∈ multiIndices n k, MemLp (G' a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a f (G' a))
    (hH' : ∀ a ∈ multiIndices n k, MemLp (H' a) 2 (volume.restrict U) ∧
        IsWeakDerivOn U a v (H' a)) :
    (∀ a ∈ multiIndices n k, Integrable (fun x => G a x * H a x) (volume.restrict U)) ∧
      sobolevInnerSum k U G H = sobolevInnerSum k U G' H' := by
  refine ⟨fun a ha => (hG a ha).1.integrable_mul (hH a ha).1, Finset.sum_congr rfl fun a ha => ?_⟩
  exact integral_congr_ae ((weak_unique hU (hG a ha).2 (hG' a ha).2).mul
    (weak_unique hU (hH a ha).2 (hH' a ha).2))

private theorem norm_two_sq : sobolevNormDisplayed k 2 U f ^ (2 : ℝ) =
    ∑ a ∈ multiIndices n k, weakDerivNorm U 2 a f ^ (2 : ℝ) := by
  simp only [sobolevNormDisplayed, ENNReal.ofNat_ne_top, ite_false, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_mul]
  norm_num

private theorem test_partial (hU : IsOpen U) {ψ : E n → ℝ} (hψ : IsTestFunctionOn U ψ) (i : Fin n) :
    IsTestFunctionOn U (partialDeriv i ψ) := by
  let φ : 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens (E n)), ℝ) := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  let d : 𝓓((⟨U, hU⟩ : TopologicalSpace.Opens (E n)), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hd : ⇑d = partialDeriv i ψ := by
    funext x
    simpa [d, φ, v, partialDeriv] using
      (hψ.1.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
        (v := EuclideanSpace.single i 1) (x := x)
  rw [← hd]
  exact ⟨d.contDiff, d.hasCompactSupport, d.tsupport_subset⟩

private theorem test_mixed (hU : IsOpen U) {ψ : E n → ℝ} (hψ : IsTestFunctionOn U ψ) :
    IsTestFunctionOn U (mixedDeriv a ψ) := by
  unfold mixedDeriv
  induction List.finRange n with
  | nil => exact hψ
  | cons i l ih =>
    simp only [List.foldr_cons]
    generalize a i = j
    induction j with
    | zero => exact ih
    | succ j hj => rw [Function.iterate_succ_apply']; exact test_partial hU hj i

private theorem weak_sub (hU : IsOpen U) {f' g' : E n → ℝ} (hw : IsWeakDerivOn U a f g)
    (hw' : IsWeakDerivOn U a f' g') : IsWeakDerivOn U a (f - f') (g - g') := by
  refine ⟨hw.1.sub hw'.1, hw.2.1.sub hw'.2.1, fun ψ hψ => ?_⟩
  have hd := test_mixed (a := a) hU hψ
  simp only [Pi.sub_apply, sub_mul, integral_sub (integrable_test hU hw.1 hd)
    (integrable_test hU hw'.1 hd), integral_sub (integrable_test hU hw.2.1 hψ)
    (integrable_test hU hw'.2.1 hψ), hw.2.2 ψ hψ, hw'.2.2 ψ hψ, mul_sub]

private theorem inner_sq (hU : IsOpen U) {G : (Fin n → ℕ) → E n → ℝ}
    (hG : ∀ a ∈ multiIndices n k, MemLp (G a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a f (G a)) :
    ENNReal.ofReal (sobolevInnerSum k U G G) = sobolevNormDisplayed k 2 U f ^ (2 : ℝ) := by
  rw [norm_two_sq, sobolevInnerSum, ENNReal.ofReal_sum_of_nonneg (fun a _ =>
      integral_nonneg fun x => mul_self_nonneg (G a x))]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hm, hw⟩ := hG a ha
  let z := hm.toLp (G a)
  have he : (∫ x in U, G a x * G a x) = inner ℝ z z := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change G a x * G a x = (z x) * (z x)
    rw [show z x = G a x from hx]
  rw [he, real_inner_self_eq_norm_sq, weak_norm hU hm.aestronglyMeasurable hw]
  rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_toLp,
      ENNReal.ofReal_toReal hm.eLpNorm_ne_top]

private theorem inner_definite (hU : IsOpen U) {G : (Fin n → ℕ) → E n → ℝ}
    (hG : ∀ a ∈ multiIndices n k, MemLp (G a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a f (G a))
    (hzero : sobolevInnerSum k U G G = 0) : f =ᵐ[volume.restrict U] 0 := by
  have ha := zero_mem (n := n) (k := k)
  obtain ⟨hm, hw⟩ := hG 0 ha
  have hs := inner_sq hU hG
  rw [hzero, ENNReal.ofReal_zero, norm_two_sq] at hs
  have hterm := Finset.single_le_sum (f := fun a => weakDerivNorm U 2 a f ^ (2 : ℝ))
    (fun _ _ => zero_le) ha
  rw [← hs, weak_norm hU hm.aestronglyMeasurable hw] at hterm
  have hnorm : eLpNorm (G 0) 2 (volume.restrict U) = 0 := by simpa using bot_unique hterm
  exact (weak_unique hU (isWeakDerivOn_zero_self hw.1) hw).trans
    ((eLpNorm_eq_zero_iff (by norm_num)).mp hnorm)

/-! ### The finite product of derivative coordinates -/

private abbrev Idx (n k : ℕ) := ↥(multiIndices n k)
private noncomputable abbrev Coord (p : ℝ≥0∞) (U : Set (E n)) := Lp ℝ p (volume.restrict U)
private abbrev Jet (k : ℕ) (p : ℝ≥0∞) (U : Set (E n)) := PiLp p (fun _ : Idx n k => Coord p U)
private abbrev Represents (z : Jet k p U) (f : E n → ℝ) :=
  ∀ i : Idx n k, IsWeakDerivOn U i.1 f (z i)

private theorem exists_jet (hf : MemSobolevOn k p U f) : ∃ z : Jet k p U, Represents z f := by
  choose G hG hw using fun i : Idx n k => finite_weak_rep hf i.2
  exact ⟨WithLp.toLp p (fun i => (hG i).toLp (G i)), fun i =>
      weak_congr .rfl (hG i).coeFn_toLp.symm (hw i)⟩

private theorem jet_edist (hU : IsOpen U) (hp : 1 ≤ p) {z w : Jet k p U}
    (hz : Represents z f) (hw : Represents w g) :
        edist z w = sobolevNormDisplayed k p U (f - g) := by
  have h (i : Idx n k) : weakDerivNorm U p i.1 (f - g) = edist (z i) (w i) := by
    rw [weak_norm hU ((Lp.memLp (z i)).sub (Lp.memLp (w i))).aestronglyMeasurable (weak_sub hU
        (hz i) (hw i))]
    exact (Lp.edist_def _ _).symm
  classical
  by_cases ht : p = ⊤
  · subst p
    rw [PiLp.edist_eq_iSup, sobolevNormDisplayed, ite_eq_left rfl]
    apply le_antisymm
    · exact iSup_le fun i => (h i).symm.le.trans (le_iSup₂ (f :=
        fun a (_ : a ∈ multiIndices n k) => weakDerivNorm U ∞ a (f - g)) i.1 i.2)
    · exact iSup₂_le fun a ha => (h ⟨a, ha⟩).le.trans (le_iSup (fun j : Idx n k =>
        edist (z j) (w j)) ⟨a, ha⟩)
  · have hpos := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
    rw [PiLp.edist_eq_sum hpos, sobolevNormDisplayed, ite_eq_right ht]
    congr 1
    calc
      _ = ∑ i : Idx n k, weakDerivNorm U p i.1 (f - g) ^ p.toReal :=
        Finset.sum_congr rfl fun i _ => congrArg (· ^ p.toReal) (h i).symm
      _ = _ := Finset.sum_coe_sort (multiIndices n k) (fun a =>
          weakDerivNorm U p a (f - g) ^ p.toReal)

private abbrev zeroIdx (n k : ℕ) : Idx n k := ⟨0, zero_mem⟩
private noncomputable abbrev profile (z : Jet k p U) : E n → ℝ := z (zeroIdx n k)

private theorem represents_profile (hU : IsOpen U) {z : Jet k p U} (h : Represents z f) :
    f =ᵐ[volume.restrict U] profile z :=
  weak_unique hU (isWeakDerivOn_zero_self (h (zeroIdx n k)).1) (h (zeroIdx n k))

private theorem mem_profile {z : Jet k p U} (h : Represents z (profile z)) :
    MemSobolevOn k p U (profile z) :=
  mem_of_reps (Lp.memLp _) (fun a ha => ⟨_, Lp.memLp (z ⟨a, ha⟩), h ⟨a, ha⟩⟩)

private noncomputable def extendJet (z : Jet k p U) (a : Fin n → ℕ) : E n → ℝ :=
  if ha : a ∈ multiIndices n k then ⇑(z ⟨a, ha⟩) else 0

private theorem coord_tendsto [Fact (1 ≤ p)] {t : ℕ → Jet k p U} {z : Jet k p U}
    (ht : Tendsto t atTop (𝓝 z)) (i : Idx n k) :
    Tendsto (fun m => eLpNorm (⇑(t m i) - ⇑(z i)) p (volume.restrict U)) atTop (𝓝 0) := by
  have h := ((PiLp.continuous_apply p (fun _ : Idx n k => Coord p U) i).tendsto z).comp ht
  simpa only [Lp.edist_def, Function.comp_apply,
      edist_self] using h.edist (tendsto_const_nhds (x := z i))

private theorem test_continuous [hp : Fact (1 ≤ p)] {ψ : E n → ℝ} (hψ : IsTestFunctionOn U ψ) :
    Continuous (fun z : Coord p U => ∫ x in U, z x * ψ x) := by
  let q := p.conjExponent
  let : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.out
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hm : MemLp ψ q (volume.restrict U) := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := (B.lpPairing (volume.restrict U) p q).flip (hm.toLp ψ)
  have he (z : Coord p U) : L z = ∫ x in U, z x * ψ x := by
    change (B.lpPairing _ p q z) (hm.toLp ψ) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae (EventuallyEq.rfl.mul hm.coeFn_toLp)
  exact L.continuous.congr he

private theorem closed_jet (hU : IsOpen U) (hp : 1 ≤ p) [Fact (1 ≤ p)]
    {u : ℕ → E n → ℝ} {t : ℕ → Jet k p U} {z : Jet k p U}
    (ht : ∀ m, Represents (t m) (u m)) (hz : Tendsto t atTop (𝓝 z)) : Represents z (profile z) := by
  have loc (i : Idx n k) : LocallyIntegrableOn (z i : E n → ℝ) U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp _).locallyIntegrable hp)
  intro i
  refine ⟨loc (zeroIdx n k), loc i, fun ψ hψ => ?_⟩
  have lim (j : Idx n k) {φ : E n → ℝ} (hφ : IsTestFunctionOn U φ) :=
    ((test_continuous (p := p) hφ).tendsto (z j)).comp
      (((PiLp.continuous_apply p (fun _ : Idx n k => Coord p U) j).tendsto z).comp hz)
  have he (m : ℕ) := weak_congr (represents_profile hU (ht m)) EventuallyEq.rfl (ht m i)
  exact tendsto_nhds_unique (lim (zeroIdx n k) (test_mixed (a := i.1) hU hψ))
    (((lim i hψ).const_mul ((-1 : ℝ) ^ (∑ j, i.1 j))).congr (fun m => ((he m).2.2 ψ hψ).symm))

private theorem complete_seq (hU : IsOpen U) (hp : 1 ≤ p) (u : ℕ → E n → ℝ)
    (hu : ∀ m, MemSobolevOn k p U (u m))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m₁ m₂, N ≤ m₁ → N ≤ m₂ →
        sobolevNormDisplayed k p U (u m₁ - u m₂) < ε) :
    ∃ (G : ℕ → (Fin n → ℕ) → E n → ℝ) (u_lim : E n → ℝ),
      (∀ m α, α ∈ multiIndices n k → MemLp (G m α) p (volume.restrict U) ∧
          IsWeakDerivOn U α (u m) (G m α)) ∧
      MemSobolevOn k p U u_lim ∧
      (∃ V : (Fin n → ℕ) → E n → ℝ, (∀ α ∈ multiIndices n k, MemLp (V α) p (volume.restrict U)) ∧
        (∀ α ∈ multiIndices n k, Tendsto (fun m =>
            eLpNorm (G m α - V α) p (volume.restrict U)) atTop (𝓝 0)) ∧
        u_lim = V 0 ∧ ∀ α ∈ multiIndices n k, IsWeakDerivOn U α u_lim (V α)) ∧
      Tendsto (fun m => sobolevNormDisplayed k p U (u m - u_lim)) atTop (𝓝 0) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  choose t ht using fun m => exists_jet (hu m)
  have hC : CauchySeq t := by
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun i hi j hj => (jet_edist hU hp (ht i) (ht j)) ▸ hN i j hi hj⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hzw := closed_jet hU hp ht hz
  refine ⟨fun m => extendJet (t m), profile z, ?_, mem_profile hzw, ⟨extendJet z, ?_, ?_, ?_,
      ?_⟩, ?_⟩
  · intro m a ha
    simpa only [extendJet, dite_eq_left ha] using And.intro (Lp.memLp (t m ⟨a, ha⟩)) (ht m ⟨a, ha⟩)
  · intro a ha
    simpa only [extendJet, dite_eq_left ha] using Lp.memLp (z ⟨a, ha⟩)
  · intro a ha
    simpa only [extendJet, dite_eq_left ha] using coord_tendsto hz ⟨a, ha⟩
  · simp [extendJet, zero_mem, profile, zeroIdx]
  · intro a ha
    simpa only [extendJet, dite_eq_left ha] using hzw ⟨a, ha⟩
  · simpa only [jet_edist hU hp (ht _) hzw, edist_self] using hz.edist (tendsto_const_nhds (x := z))

private theorem hilbert_complete (hU : IsOpen U) (u : ℕ → E n → ℝ)
    (G : ℕ → (Fin n → ℕ) → E n → ℝ)
    (hG : ∀ m a, a ∈ multiIndices n k → MemLp (G m a) 2 (volume.restrict U) ∧
        IsWeakDerivOn U a (u m) (G m a))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m l, N ≤ m → N ≤ l →
      sobolevInnerSum k U (fun a => G m a - G l a) (fun a => G m a - G l a) < ε) :
    ∃ (f : E n → ℝ) (H : (Fin n → ℕ) → E n → ℝ), MemSobolevOn k 2 U f ∧
      (∀ a ∈ multiIndices n k, MemLp (H a) 2 (volume.restrict U) ∧ IsWeakDerivOn U a f (H a)) ∧
      Tendsto (fun m => sobolevInnerSum k U (fun a => G m a - H a) (fun a =>
          G m a - H a)) atTop (𝓝 0) := by
  let t (m : ℕ) : Jet k 2 U := WithLp.toLp 2 fun i => ((hG m i.1 i.2).1).toLp (G m i.1)
  have ht (m : ℕ) : Represents (t m) (u m) := fun i =>
    weak_congr .rfl (hG m i.1 i.2).1.coeFn_toLp.symm (hG m i.1 i.2).2
  have eqdist (m : ℕ) {w : Jet k 2 U} {v : E n → ℝ} {V : (Fin n → ℕ) → E n → ℝ}
      (hw : Represents w v) (hV : ∀ a ∈ multiIndices n k, MemLp (V a) 2 (volume.restrict U) ∧
          IsWeakDerivOn U a v (V a)) :
      sobolevInnerSum k U (fun a => G m a - V a) (fun a => G m a - V a) = dist (t m) w ^ 2 := by
    have hs := inner_sq hU (fun a ha => And.intro ((hG m a ha).1.sub (hV a ha).1)
      (weak_sub hU (hG m a ha).2 (hV a ha).2))
    rw [← jet_edist hU (by norm_num : (1 : ℝ≥0∞) ≤ 2) (ht m) hw, edist_dist] at hs
    have hn : 0 ≤ sobolevInnerSum k U (fun a => G m a - V a) (fun a => G m a - V a) :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun x => mul_self_nonneg _
    simpa only [ENNReal.toReal_ofReal hn, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal dist_nonneg,
      Real.rpow_two] using congrArg ENNReal.toReal hs
  have hC : CauchySeq t := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm l hl => ?_⟩
    have h := hN m l hm hl
    rw [eqdist m (ht l) (hG l)] at h
    nlinarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hw := closed_jet hU (by norm_num) ht hz
  have hV (a) (ha : a ∈ multiIndices n k) : MemLp (extendJet z a) 2 (volume.restrict U) ∧
      IsWeakDerivOn U a (profile z) (extendJet z a) := by
    simpa only [extendJet, dite_eq_left ha] using And.intro (Lp.memLp (z ⟨a, ha⟩)) (hw ⟨a, ha⟩)
  refine ⟨profile z, extendJet z, mem_profile hw, hV, ?_⟩
  simpa only [eqdist _ hw hV, zero_pow (by decide :
      2 ≠ 0)] using (tendsto_iff_dist_tendsto_zero.mp hz).pow 2

private theorem separable_sobolev (hU : IsOpen U) (hp : 1 ≤ p) (hfin : p < ⊤) :
    ∃ S : Set (E n → ℝ), S.Countable ∧ (∀ f ∈ S, MemSobolevOn k p U f) ∧
      ∀ f, MemSobolevOn k p U f → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ g ∈ S, sobolevNormDisplayed k p U (f - g) < ε := by
  classical
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (p < ⊤) := ⟨hfin⟩
  let : Fact (p ≠ ⊤) := ⟨hfin.ne⟩
  let T := {z : Jet k p U // Represents z (profile z)}
  let : SecondCountableTopology (Coord p U) := inferInstanceAs
    (SecondCountableTopology (Lp ℝ p (volume.restrict U)))
  let : SecondCountableTopology (Jet k p U) :=
    PiLp.secondCountableTopology p (fun _ : Idx n k => Coord p U)
  let : SecondCountableTopology T := inferInstanceAs
    (SecondCountableTopology {z : Jet k p U // Represents z (profile z)})
  let P (z : T) := profile z.val
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense T
  refine ⟨P '' D, hc.image P, ?_, ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact mem_profile z.property
  · intro f hf ε hε
    obtain ⟨z, hz⟩ := exists_jet hf
    let x : T := ⟨z, fun i => weak_congr (represents_profile hU hz) .rfl (hz i)⟩
    obtain ⟨y, hy, he⟩ := EMetric.mem_closure_iff.mp (hd x) ε hε
    exact ⟨P y, ⟨y, hy, rfl⟩, (jet_edist hU hp hz y.property) ▸ (show edist z y.val < ε from he)⟩

/-! ### Uniform convexity of the derivative-coordinate space -/

private noncomputable def avgPow (r a b : ℝ) := (|a| ^ r + |b| ^ r) / 2
private noncomputable def midPow (r a b : ℝ) := |(a + b) / 2| ^ r

-- Compare the vectors (a,b) and (b,a). Their norms agree, and their common midpoint has
-- both coordinates equal to (a+b)/2. Strict convexity gives exactly the scalar deficit.
private theorem midPow_strict {a b : ℝ} [Fact (1 ≤ p)] (hr : 1 < p.toReal) (hp : p ≠ ⊤)
    (hab : a ≠ b) : midPow p.toReal a b < avgPow p.toReal a b := by
  let V := PiLp p (fun _ : Fin 2 => ℝ)
  let : StrictConvexSpace ℝ V :=
    MathlibExt.Analysis.FunctionalAnalysis.LpGeometry.strictConvexSpace_piLp_two hr hp
  let x : V := WithLp.toLp p ![a, b]
  let y : V := WithLp.toLp p ![b, a]
  have hr0 := zero_lt_one.trans hr
  have power (z : V) : ‖z‖ ^ p.toReal = |z 0| ^ p.toReal + |z 1| ^ p.toReal := by
    rw [PiLp.norm_eq_sum hr0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _), one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one,
      Fin.sum_univ_two]
    rfl
  have heq : ‖x‖ = ‖y‖ := (Real.rpow_left_inj (norm_nonneg x) (norm_nonneg y) hr0.ne').mp
    (by rw [power, power]; exact add_comm _ _)
  have hn : ¬ SameRay ℝ x y := fun h => hab (congrArg (fun v : V => v 0) (h.eq_of_norm_eq heq))
  have hm : ‖(1 / 2 : ℝ) • (x + y)‖ < ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_add_lt_of_not_sameRay hn]
  have h := Real.rpow_lt_rpow (norm_nonneg _) hm hr0
  rw [power, power] at h
  change |1 / 2 * (a + b)| ^ p.toReal + |1 / 2 * (b + a)| ^ p.toReal <
    |a| ^ p.toReal + |b| ^ p.toReal at h
  rw [add_comm b a, one_div_mul_eq_div] at h
  unfold midPow avgPow
  linarith

-- On the unit sphere the midpoint deficit is strictly positive away from the diagonal.
-- Bound the ratio there by compactness, then rescale the estimate to arbitrary scalar pairs.
private theorem scalar_gap [Fact (1 ≤ p)] {ε : ℝ} (hr : 1 < p.toReal) (hp : p ≠ ⊤) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, midPow p.toReal a (-b) ≤ ε * avgPow p.toReal a b +
      C * (avgPow p.toReal a b - midPow p.toReal a b) := by
  let r := p.toReal
  let A (x : ℝ × ℝ) := avgPow r x.1 x.2
  let B (x : ℝ × ℝ) := avgPow r x.1 x.2 - midPow r x.1 x.2
  let D (x : ℝ × ℝ) := midPow r x.1 (-x.2)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have ca : Continuous A := by dsimp [A, avgPow]; fun_prop (disch := positivity)
  have cb : Continuous B := by dsimp [B, avgPow, midPow]; fun_prop (disch := positivity)
  have cd : Continuous D := by dsimp [D, midPow]; fun_prop (disch := positivity)
  have ha (x : ℝ × ℝ) : 0 ≤ A x := by dsimp [A, avgPow]; positivity
  have hb (x : ℝ × ℝ) : 0 ≤ B x := by
    by_cases h : x.1 = x.2
    · simp [B, avgPow, midPow, h, ← two_mul]
    · exact sub_nonneg.mpr (midPow_strict hr hp h).le
  let S := Metric.sphere (0 : ℝ × ℝ) 1 ∩ {x | ε * A x ≤ D x}
  have compact : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_le
      (continuous_const.mul ca) cd)
  have pos (x : ℝ × ℝ) (hx : x ∈ S) : 0 < B x := by
    apply sub_pos.mpr (midPow_strict hr hp ?_)
    intro h
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.1
    have hx1 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Prod.ext h0 (h.symm.trans h0)
      simp [this] at hn
    have ha' : 0 < A x := by dsimp [A, avgPow]; rw [← h]; positivity
    have hd : D x = 0 := by simp [D, midPow, h, Real.zero_rpow hr0.ne']
    exact (not_le_of_gt (mul_pos hε ha')) (hd ▸ hx.2)
  obtain ⟨C, hC, hbound⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, D x ≤ C * B x := by
    by_cases hs : S.Nonempty
    · obtain ⟨u, hu, huMax⟩ := compact.exists_isMaxOn hs
        (cd.continuousOn.div cb.continuousOn fun x hx => (pos x hx).ne')
      exact ⟨max 1 (D u / B u), lt_of_lt_of_le one_pos (le_max_left ..), fun x hx =>
        (div_le_iff₀ (pos x hx)).mp ((huMax hx).trans (le_max_right ..))⟩
    · exact ⟨1, one_pos, fun x hx => (hs ⟨x, hx⟩).elim⟩
  have localBound (x : ℝ × ℝ) (hx : ‖x‖ = 1) : D x ≤ ε * A x + C * B x := by
    by_cases h : ε * A x ≤ D x
    · exact (hbound x ⟨mem_sphere_zero_iff_norm.mpr hx,
        h⟩).trans (le_add_of_nonneg_left (mul_nonneg hε.le (ha x)))
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (mul_nonneg hC.le (hb x)))
  refine ⟨C, hC, fun a b => ?_⟩
  let x : ℝ × ℝ := (a, b)
  by_cases h0 : x = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
    simp [midPow, avgPow, Real.zero_rpow (zero_lt_one.trans hr).ne']
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr h0
    let t := ‖x‖⁻¹
    have ht : 0 < t := inv_pos.mpr hx
    have hl := localBound (t • x) (by rw [norm_smul, Real.norm_of_nonneg ht.le,
        inv_mul_cancel₀ hx.ne'])
    have scale (u v : ℝ) : midPow r (t * u) (t * v) = t ^ r * midPow r u v := by
      simp [midPow, ← mul_add, mul_div_assoc, abs_mul, abs_of_pos ht,
          Real.mul_rpow ht.le (abs_nonneg _)]
    have scaleA : A (t • x) = t ^ r * avgPow r a b := by
      dsimp [A, avgPow, x]; simp only [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
      ring
    change midPow r (t * a) (-(t * b)) ≤ ε * A (t • x) + C * (A (t • x) - midPow r (t * a)
        (t * b)) at hl
    rw [← mul_neg, scale, scale, scaleA] at hl
    exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht r)).mp (by linear_combination hl)

private theorem coord_energy (hp : 1 < p) (hfin : p < ⊤) (x : Coord p U) :
    ∫ s in U, |x s| ^ p.toReal = ‖x‖ ^ p.toReal := by
  have h0 := (zero_lt_one.trans hp).ne'
  have hr := ENNReal.toReal_pos h0 hfin.ne
  have hn : 0 ≤ ∫ s in U, ‖x s‖ ^ p.toReal := integral_nonneg fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp x).eLpNorm_eq_integral_rpow_norm h0 hfin.ne,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), ← Real.rpow_mul hn,
    inv_mul_cancel₀ hr.ne', Real.rpow_one]
  rfl

private theorem jet_energy (hp : 1 < p) (hfin : p < ⊤) [Fact (1 ≤ p)] (x : Jet k p U) :
    (∑ i : Idx n k, ∫ s in U, |x i s| ^ p.toReal) = ‖x‖ ^ p.toReal := by
  have hr := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hfin.ne
  simp only [coord_energy hp hfin, PiLp.norm_eq_sum hr,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
    one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]

-- Integrating the scalar estimate and summing over derivatives gives a modulus for the jet
-- space. This proves uniform convexity for every finite exponent strictly bigger than one.
private theorem jet_uniform (hp : 1 < p) (hfin : p < ⊤) [Fact (1 ≤ p)] :
    UniformConvexSpace (Jet k p U) := by
  have hr : 1 < p.toReal := by simpa using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfin.ne).mpr hp
  have hr0 := zero_lt_one.trans hr
  constructor
  intro ε hε
  let r := p.toReal
  let a := (ε / 2) ^ r
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨C, hC, hg⟩ := scalar_gap hr hfin.ne (half_pos ha)
  let b := max 0 (1 - a / (2 * C))
  have hb0 : 0 ≤ b := le_max_left ..
  have hb : b < 1 := max_lt (by norm_num) (sub_lt_self _ (div_pos ha (by positivity)))
  have hr' : 0 < (1 / r) := one_div_pos.mpr hr0
  have hgap := Real.rpow_lt_one hb0 hb hr'
  refine ⟨2 * (1 - b ^ (1 / r)), by linarith, ?_⟩
  intro x hx y hy hxy
  let m := (1 / 2 : ℝ) • (x + y)
  let d := (1 / 2 : ℝ) • (x - y)
  have coeM (i : Idx n k) : ⇑(m i) =ᵐ[volume.restrict U] (fun s => (x i s + y i s) / 2) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (x i + y i), Lp.coeFn_add (x i) (y i)] with s hs ht
    change ((1 / 2 : ℝ) • (x i + y i)) s = _
    rw [hs, Pi.smul_apply, ht, Pi.add_apply, smul_eq_mul]
    ring
  have coeD (i : Idx n k) : ⇑(d i) =ᵐ[volume.restrict U] (fun s => (x i s + -(y i s)) / 2) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (x i - y i), Lp.coeFn_sub (x i) (y i)] with s hs ht
    change ((1 / 2 : ℝ) • (x i - y i)) s = _
    rw [hs, Pi.smul_apply, ht, Pi.sub_apply, smul_eq_mul]
    ring
  let e (z : Coord p U) (s : E n) := |z s| ^ r
  have eint (z : Coord p U) : Integrable (e z) (volume.restrict U) :=
    (integrable_norm_rpow_iff (Lp.aestronglyMeasurable z)
        (zero_lt_one.trans hp).ne' hfin.ne).mpr (Lp.memLp z)
  let A (i : Idx n k) (s : E n) := (e (x i) s + e (y i) s) / 2
  have ia (i) : Integrable (A i) (volume.restrict U) := ((eint (x i)).add (eint (y i))).div_const 2
  have bound (i : Idx n k) : (∫ s in U, e (d i) s) ≤ a / 2 * (∫ s in U, A i s) + C * ((∫ s in U,
      A i s) - ∫ s in U, e (m i) s) := by
    let F (s : E n) := a / 2 * A i s
    let H (s : E n) := C * (A i s - e (m i) s)
    have hF : Integrable F (volume.restrict U) := (ia i).const_mul _
    have hH : Integrable H (volume.restrict U) := ((ia i).sub (eint (m i))).const_mul _
    calc
      _ ≤ ∫ s in U, F s + H s := by
        apply integral_mono_ae (eint _) (hF.add hH)
        filter_upwards [coeD i, coeM i] with s hd hm
        change |d i s| ^ r ≤ a / 2 * avgPow r (x i s) (y i s) +
          C * (avgPow r (x i s) (y i s) - |m i s| ^ r)
        rw [hd, hm]
        exact hg _ _
      _ = _ := by
        rw [integral_add hF hH]
        dsimp only [F, H]
        rw [integral_const_mul, integral_const_mul, integral_sub (ia i) (eint (m i))]
  have energy (z : Jet k p U) : (∑ i, ∫ s in U, e (z i) s) = ‖z‖ ^ r := jet_energy hp hfin z
  have sumA : (∑ i : Idx n k, ∫ s in U, A i s) = 1 := by
    simp only [A, integral_div, integral_add (eint _) (eint _)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, energy x, energy y, hx, hy, Real.one_rpow]
    norm_num
  have hB := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sumA, mul_one] at hB
  rw [energy d, energy m] at hB
  have hd : a ≤ ‖d‖ ^ r := by
    apply Real.rpow_le_rpow (by positivity) _ hr0.le
    simp only [d, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
  have hm : ‖m‖ ^ r ≤ b := by
    apply le_trans _ (le_max_right ..)
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 2 * C)]
    nlinarith [hB, hd]
  have hm' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg m) r) hm hr'.le
  rw [← Real.rpow_mul (norm_nonneg _), one_div, mul_inv_cancel₀ hr0.ne', Real.rpow_one] at hm'
  simp only [m, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm'
  rw [one_div r]
  linarith

/-! ### Weak subsequences in the closed Sobolev subspace -/

private theorem weak_smul (c : ℝ) (hw : IsWeakDerivOn U a f g) :
    IsWeakDerivOn U a (c • f) (c • g) := by
  refine ⟨hw.1.smul c, hw.2.1.smul c, fun ψ hψ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hw.2.2 ψ hψ]
  ring

private theorem weak_add (hU : IsOpen U) {f' g' : E n → ℝ} (hw : IsWeakDerivOn U a f g)
    (hw' : IsWeakDerivOn U a f' g') : IsWeakDerivOn U a (f + f') (g + g') := by
  simpa using weak_sub hU hw (weak_smul (-1) hw')

private def graphSpace (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Jet k p U) where
  carrier := {z | ∃ f, Represents z f}
  zero_mem' := ⟨0, fun i => weak_congr .rfl (Lp.coeFn_zero ..).symm
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero U i.val)⟩
  add_mem' := by
    rintro z w ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, fun i => weak_congr .rfl (Lp.coeFn_add (z i) (w i)).symm (weak_add hU (hf i)
        (hg i))⟩
  smul_mem' := by
    rintro c z ⟨f, hf⟩
    exact ⟨c • f, fun i => weak_congr .rfl (Lp.coeFn_smul c (z i)).symm (weak_smul c (hf i))⟩

private theorem graph_rep [Fact (1 ≤ p)] (hU : IsOpen U) (x : graphSpace hU k p) :
    Represents x.val (profile x.val) := by
  obtain ⟨f, hf⟩ := x.property
  exact fun i => weak_congr (represents_profile hU hf) .rfl (hf i)

private theorem graph_closed [hp : Fact (1 ≤ p)] (hU : IsOpen U) : IsClosed ((graphSpace hU k p :
    Submodule ℝ _) : Set (Jet k p U)) := by
  apply IsSeqClosed.isClosed
  intro t z ht hz
  choose f hf using ht
  exact ⟨profile z, closed_jet hU hp.out hf hz⟩

private theorem jet_zero_norm (hU : IsOpen U) (hp : 1 ≤ p) [Fact (1 ≤ p)] {z : Jet k p U}
    (hz : Represents z f) : sobolevNormDisplayed k p U f = ENNReal.ofReal ‖z‖ := by
  have hw : Represents (0 : Jet k p U) 0 := fun i => weak_congr .rfl (Lp.coeFn_zero ..).symm
    (MathlibExt.Analysis.PDE.CylinderSobolev.isWeakDerivOn_zero U i.1)
  simpa only [sub_zero, edist_dist, dist_zero_right] using (jet_edist hU hp hz hw).symm

private theorem weak_subseq (hU : IsOpen U) (hp : 1 < p) (hfin : p < ⊤)
    (u : ℕ → E n → ℝ) (hu : ∀ m, MemSobolevOn k p U (u m))
    (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m, sobolevNormDisplayed k p U (u m) ≤ C) :
    ∃ (ns : ℕ → ℕ) (u_lim : E n → ℝ), StrictMono ns ∧ MemSobolevOn k p U u_lim ∧
      ∀ φ : (E n → ℝ) → ℝ,
        (∀ f g, MemSobolevOn k p U f → MemSobolevOn k p U g → φ (f + g) = φ f + φ g) →
        (∀ c : ℝ, ∀ f, MemSobolevOn k p U f → φ (c • f) = c * φ f) →
        (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, MemSobolevOn k p U f →
            ENNReal.ofReal |φ f| ≤ C * sobolevNormDisplayed k p U f) →
        Tendsto (fun j => φ (u (ns j))) atTop (𝓝 (φ u_lim)) := by
  classical
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let W := graphSpace hU k p
  let : CompleteSpace W := (graph_closed (k := k) (p := p) hU).completeSpace_coe
  let : UniformConvexSpace (Jet k p U) := jet_uniform hp hfin
  let : UniformConvexSpace W := ⟨fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub (Jet k p U) hε
    exact ⟨δ, hδ, fun x hx y hy hxy => h (x := (x : Jet k p U)) (y :=
        (y : Jet k p U)) hx.le hy.le hxy⟩⟩
  choose z hz using fun m => exists_jet (hu m)
  let x (m : ℕ) : W := ⟨z m, u m, hz m⟩
  obtain ⟨C, hCt, hC⟩ := hb
  have bound (m : ℕ) : ‖x m‖ ≤ C.toReal := by
    have h := hC m
    rw [jet_zero_norm hU hp.le (hz m)] at h
    simpa [x] using ENNReal.toReal_mono hCt.ne h
  obtain ⟨ns, hns, v, hv⟩ := exists_subseq_tendsto_real_dual_of_norm_le bound
  refine ⟨ns, profile v.val, hns, mem_profile (graph_rep hU v), ?_⟩
  rintro φ hadd hsmul ⟨K, hK, hbound⟩
  -- The bound makes the functional independent of representatives with the same jet.
  have same {z : Jet k p U} {f g : E n → ℝ} (hf : Represents z f) (hg : Represents z g)
      (hmf : MemSobolevOn k p U f) (hmg : MemSobolevOn k p U g) : φ f = φ g := by
    have hdiff (i : Idx n k) := weak_sub hU (hf i) (hg i)
    have h0 : Represents (0 : Jet k p U) (f - g) := by
      intro i
      have h := hdiff i
      rw [sub_self] at h
      exact weak_congr .rfl (Lp.coeFn_zero ..).symm h
    have hm : MemSobolevOn k p U (f - g) := mem_of_reps (hmf.1.sub hmg.1)
      fun a ha => ⟨_, Lp.memLp _, h0 ⟨a, ha⟩⟩
    have hk := hbound _ hm
    rw [jet_zero_norm hU hp.le h0, norm_zero, ENNReal.ofReal_zero, mul_zero] at hk
    have hfg : φ (f - g) = 0 := abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp (bot_unique hk))
    simpa only [sub_add_cancel, hfg, zero_add] using hadd (f - g) g hm hmg
  let A : W →ₗ[ℝ] ℝ := {
    toFun := fun w => φ (profile w.val)
    map_add' := by
      intro b c
      let f := profile b.val
      let g := profile c.val
      have hb := graph_rep hU b
      have hc := graph_rep hU c
      have hsum : Represents (b + c).val (f + g) := fun i =>
        weak_congr .rfl (Lp.coeFn_add (b.val i) (c.val i)).symm (weak_add hU (hb i) (hc i))
      have hm : MemSobolevOn k p U (f + g) :=
          mem_of_reps ((mem_profile hb).1.add (mem_profile hc).1)
        fun a ha => ⟨_, Lp.memLp _, hsum ⟨a, ha⟩⟩
      exact (same (graph_rep hU (b + c)) hsum (mem_profile (graph_rep hU _)) hm).trans
        (hadd f g (mem_profile hb) (mem_profile hc))
    map_smul' := by
      intro c b
      let f := profile b.val
      have hb := graph_rep hU b
      have hsc : Represents (c • b).val (c • f) := fun i =>
        weak_congr .rfl (Lp.coeFn_smul c (b.val i)).symm (weak_smul c (hb i))
      have hm : MemSobolevOn k p U (c • f) := mem_of_reps ((mem_profile hb).1.const_smul c)
        fun a ha => ⟨_, Lp.memLp _, hsc ⟨a, ha⟩⟩
      exact (same (graph_rep hU (c • b)) hsc (mem_profile (graph_rep hU _)) hm).trans
        (hsmul c f (mem_profile hb)) }
  let L := A.mkContinuous K.toReal (by
    intro w
    have hw := graph_rep hU w
    have h := hbound _ (mem_profile hw)
    rw [jet_zero_norm hU hp.le hw] at h
    change |φ (profile w.val)| ≤ K.toReal * ‖w.val‖
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (norm_nonneg _)]
          using ENNReal.toReal_mono (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) h)
  exact (hv L).congr fun j => same (graph_rep hU (x (ns j))) (hz _)
      (mem_profile (graph_rep hU _)) (hu _)

/-- **Completeness of Sobolev spaces on open domains.** Let `U ⊆ ℝⁿ` be open, `k ≥ 0` and
`1 ≤ p ≤ ∞`. Then `W^{k,p}(U)` (represented by functions satisfying `MemSobolevOn`, identified
almost everywhere on `U`) with the norm `‖u‖ = (∑_{|α| ≤ k} ‖D^α u‖_{L^p(U)}^p)^{1/p}` for `p < ∞`
and `max_{|α| ≤ k} ‖D^α u‖_{L^∞(U)}` for `p = ∞` (`sobolevNormDisplayed`, built from the `L^p` norms
`weakDerivNorm` of the weak derivatives) is a Banach space: every Cauchy sequence `uₘ` has weak
derivatives converging in `L^p(U)` to the weak derivatives of a limit `u`, and
`‖uₘ - u‖_{W^{k,p}(U)} → 0`. For `p = 2`, the inner product `(u, v) = ∑_{|α| ≤ k} ∫_U D^α u D^α v`
(`sobolevInnerSum`, well defined on weak-derivative representatives) induces the displayed
`W^{k,2}(U)` norm and makes `H^k(U) = W^{k,2}(U)` a complete inner-product space. For `1 < p < ∞`,
`W^{k,p}(U)` is reflexive (bounded sequences have weakly convergent subsequences) and separable
(countable dense subset in the Sobolev norm).

This is Theorem 2 of Section 5.2.3 (p. 262) of L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS (2010) (https://doi.org/10.1090/gsm/019), and Proposition 9.1 (p. 264) with the
higher-order spaces `W^{m,p}` (p. 270) of Section 9.1 of H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Springer (2011)
(https://doi.org/10.1007/978-0-387-70914-7). Membership requires `L^p(U)` membership and finiteness
of the imported sum `sobolevNorm`. The Cauchy, convergence, density and boundedness conditions use
`sobolevNormDisplayed`. -/
theorem sobolev_complete {n k : ℕ} {U : Set (E n)} (hU : IsOpen U)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k p U (u m)) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m₁ m₂, N ≤ m₁ → N ≤ m₂ →
        sobolevNormDisplayed k p U (u m₁ - u m₂) < ε) →
      ∃ (G : ℕ → (Fin n → ℕ) → E n → ℝ) (u_lim : E n → ℝ),
        (∀ m α, α ∈ multiIndices n k →
          MemLp (G m α) p (volume.restrict U) ∧ IsWeakDerivOn U α (u m) (G m α)) ∧
        MemSobolevOn k p U u_lim ∧
        (∃ Uα : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k, MemLp (Uα α) p (volume.restrict U)) ∧
          (∀ α ∈ multiIndices n k,
            Tendsto (fun m => eLpNorm (G m α - Uα α) p (volume.restrict U))
              atTop (𝓝 0)) ∧
          u_lim = Uα 0 ∧
          ∀ α ∈ multiIndices n k, IsWeakDerivOn U α u_lim (Uα α)) ∧
        Tendsto (fun m => sobolevNormDisplayed k p U (u m - u_lim)) atTop (𝓝 0)) ∧
    (p = 2 →
      (∀ (u v : E n → ℝ), MemSobolevOn k 2 U u → MemSobolevOn k 2 U v →
        ∀ (Gu Gv Hu Hv : (Fin n → ℕ) → E n → ℝ),
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Gv α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α v (Gv α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Hu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Hu α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Hv α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α v (Hv α)) →
          (∀ α ∈ multiIndices n k,
            Integrable (fun x => Gu α x * Gv α x) (volume.restrict U)) ∧
          sobolevInnerSum k U Gu Gv = sobolevInnerSum k U Hu Hv) ∧
      (∀ (u : E n → ℝ), MemSobolevOn k 2 U u →
        ∀ Gu : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          ENNReal.ofReal (sobolevInnerSum k U Gu Gu) =
              sobolevNormDisplayed k 2 U u ^ (2 : ℝ) ∧
            sobolevNormDisplayed k 2 U u ^ (2 : ℝ) =
              ∑ α ∈ multiIndices n k, weakDerivNorm U 2 α u ^ (2 : ℝ)) ∧
      (∀ (u : E n → ℝ), MemSobolevOn k 2 U u →
        ∀ Gu : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          sobolevInnerSum k U Gu Gu = 0 → u =ᵐ[volume.restrict U] 0) ∧
      ∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k 2 U (u m)) →
        ∀ G : ℕ → (Fin n → ℕ) → E n → ℝ,
          (∀ m α, α ∈ multiIndices n k →
            MemLp (G m α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α (u m) (G m α)) →
          (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m₁ m₂, N ≤ m₁ → N ≤ m₂ →
            sobolevInnerSum k U (fun α => G m₁ α - G m₂ α)
              (fun α => G m₁ α - G m₂ α) < ε) →
          ∃ (u_lim : E n → ℝ) (G_lim : (Fin n → ℕ) → E n → ℝ),
            MemSobolevOn k 2 U u_lim ∧
            (∀ α ∈ multiIndices n k,
              MemLp (G_lim α) 2 (volume.restrict U) ∧
              IsWeakDerivOn U α u_lim (G_lim α)) ∧
            Tendsto
              (fun m => sobolevInnerSum k U (fun α => G m α - G_lim α)
                (fun α => G m α - G_lim α))
              atTop (𝓝 0)) ∧
    (1 < p → p < ⊤ →
      (∃ S : Set (E n → ℝ), S.Countable ∧ (∀ f ∈ S, MemSobolevOn k p U f) ∧
        ∀ f, MemSobolevOn k p U f → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ g ∈ S, sobolevNormDisplayed k p U (f - g) < ε) ∧
      ∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k p U (u m)) →
        (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m, sobolevNormDisplayed k p U (u m) ≤ C) →
        ∃ (ns : ℕ → ℕ) (u_lim : E n → ℝ), StrictMono ns ∧
          MemSobolevOn k p U u_lim ∧
          ∀ φ : (E n → ℝ) → ℝ,
            (∀ f g, MemSobolevOn k p U f → MemSobolevOn k p U g →
              φ (f + g) = φ f + φ g) →
            (∀ c : ℝ, ∀ f, MemSobolevOn k p U f → φ (c • f) = c * φ f) →
            (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, MemSobolevOn k p U f →
              ENNReal.ofReal |φ f| ≤ C * sobolevNormDisplayed k p U f) →
            Tendsto (fun j => φ (u (ns j))) atTop (𝓝 (φ u_lim))) := by
  refine ⟨complete_seq hU hp, ?_, fun hgt hfin =>
      ⟨separable_sobolev hU hp hfin, weak_subseq hU hgt hfin⟩⟩
  rintro rfl
  refine ⟨fun _ _ _ _ _ _ _ _ => inner_well_defined hU, ?_, ?_, fun u _ G =>
      hilbert_complete hU u G⟩
  · exact fun _ _ _ hG => ⟨inner_sq hU hG, norm_two_sq⟩
  · exact fun _ _ _ => inner_definite hU

end WantedExt.Analysis.SobolevCompletenessWanted
