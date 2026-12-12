/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BoundaryESSStabilityIsESSIffIsLocallySuperior
public import Domains.Biology.Ecology.BoundaryESSStabilityReLtZero
public import Domains.Biology.Ecology.BoundaryESSStabilityTendstoOfPos
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic stability of boundary ESS and the four-member hypercycle

Every evolutionarily stable state `p` of a symmetric matrix game `A`, whether interior or on the
boundary of the simplex `Δ = {x | x ≥ 0, ∑ x = 1}`, is asymptotically stable for the replicator
dynamics `ẋ_i = x_i ((A x)_i - x · A x)`. The proof uses the support-restricted relative entropy
`V(x) = ∑_{p_i > 0} p_i (log p_i - log x_i)` together with local superiority
(`isESS_iff_isLocallySuperior`).

Conversely, the four-member hypercycle `a_{i, i-1} = k_i` (`k_i > 0`, indices mod 4) has an
interior rest point `p_i ∝ 1 / k_{i+1}` that is not an ESS yet is asymptotically stable: the
barycentric rescaling `y_i = (x_i / p_i) / ∑_j (x_j / p_j)` reduces the dynamics to a positive
time-rescaling of the equal-rate hypercycle, where `W(y) = -(1/4) ∑_i log (4 y_i)` decreases with
derivative `-(c R / 4) ((y₀ + y₂) - (y₁ + y₃))²` and two Barbalat steps force convergence to `p`.

## References

* J. Hofbauer, P. Schuster and K. Sigmund, *A note on evolutionary stable strategies and game
  dynamics*, J. Theor. Biol. 81 (1979), 609–612.
* J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40
  (2003), 479–519, §2.6, Theorem 7.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BoundaryESSStability

open Matrix Filter Topology Real Set Finset
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
  (simplex replicatorField IsReplicatorSolution IsESS IsLocallySuperior
   isESS_iff_isLocallySuperior isReplicatorSolution_iff_isSolution_mulVec replicatorField_apply)
open MathlibExt.Biology.Dynamics.Replicator
  (IsSolution continuous_mulVec_fitness exists_isSolution_mulVec meanFitness_mulVec)

variable {ι : Type*} [Fintype ι]

/-- `p` is **asymptotically stable** for the replicator dynamics of `A` on `Δ`: `p ∈ Δ`; every
state of `Δ` has a forward solution; `p` is Lyapunov stable (for every `ε > 0` there is `δ > 0` such
that every solution starting in `Δ` within `δ` of `p` stays within `ε` of `p` for all `t ≥ 0`);
and `p` is locally attracting (there is `δ > 0` such that every solution starting in `Δ` within
`δ` of `p` converges to `p`). -/
def IsAsymptoticallyStable (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧
  (∀ x₀ ∈ simplex ι, ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ IsReplicatorSolution A x) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsReplicatorSolution A x → x 0 ∈ simplex ι →
      ‖x 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖x t - p‖ < ε) ∧
  ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsReplicatorSolution A x → x 0 ∈ simplex ι →
    ‖x 0 - p‖ < δ → Tendsto x atTop (𝓝 p)

/-! ### Part 1: Every ESS (interior or boundary) is asymptotically stable -/

private noncomputable def suppEntropy (p y : ι → ℝ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), p i * (log (p i) - log (y i))

private theorem suppEntropy_self (p : ι → ℝ) : suppEntropy p p = 0 := by
  classical
  simp [suppEntropy]

private theorem sum_filter_pos_eq {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ∑ i ∈ (by classical exact Finset.univ.filter (fun i => 0 < p i)), p i = 1 := by
  classical
  rw [← hp.2]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  have hle : p i ≤ 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hi
  exact le_antisymm hle (hp.1 i)

private theorem suppEntropy_pos {p y : ι → ℝ} (hp : p ∈ simplex ι) (hy : y ∈ simplex ι)
    (hypos : ∀ i, 0 < p i → 0 < y i) (hne : y ≠ p) : 0 < suppEntropy p y := by
  classical
  let S := Finset.univ.filter (fun i => 0 < p i)
  have hkey : ∀ i ∈ S, p i - y i ≤ p i * (log (p i) - log (y i)) ∧
      (y i ≠ p i → p i - y i < p i * (log (p i) - log (y i))) := by
    intro i hi
    have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
    have hyi : 0 < y i := hypos i hpi
    have hz : 0 < y i / p i := div_pos hyi hpi
    have hlog : log (p i) - log (y i) = -log (y i / p i) := by
      rw [log_div hyi.ne' hpi.ne']
      ring
    have hmul : p i * (y i / p i - 1) = y i - p i := by
      rw [mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hpi.ne']
    rw [hlog]
    refine ⟨?_, fun hne_i => ?_⟩
    · nlinarith [log_le_sub_one_of_pos hz, hpi]
    · have hz1 : y i / p i ≠ 1 := fun h1 => hne_i ((div_eq_one_iff_eq hpi.ne').1 h1)
      nlinarith [log_lt_sub_one_of_pos hz hz1, hpi]
  have hsum_p : ∑ i ∈ S, p i = 1 := sum_filter_pos_eq hp
  have hsum_y_le : ∑ i ∈ S, y i ≤ 1 := by
    rw [← hy.2]
    exact Finset.sum_le_univ_sum_of_nonneg hy.1
  by_cases hex : ∃ j ∈ S, y j ≠ p j
  · obtain ⟨j, hjS, hjne⟩ := hex
    have hlt := Finset.sum_lt_sum (fun i hi => (hkey i hi).1) ⟨j, hjS, (hkey j hjS).2 hjne⟩
    rw [Finset.sum_sub_distrib, hsum_p] at hlt
    change 0 < ∑ i ∈ S, p i * (log (p i) - log (y i))
    linarith
  · exfalso
    push Not at hex
    have hsum_y_eq : ∑ i ∈ S, y i = 1 := by
      calc ∑ i ∈ S, y i = ∑ i ∈ S, p i := Finset.sum_congr rfl fun i hi => hex i hi
        _ = 1 := hsum_p
    have hrest : ∑ i ∈ Finset.univ \ S, y i = 0 := by
      have hadd := Finset.sum_sdiff (Finset.subset_univ S) (f := y)
      rw [hsum_y_eq, hy.2] at hadd
      linarith
    have hzero : ∀ i ∈ Finset.univ \ S, y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.1 i).mp hrest
    apply hne
    funext i
    by_cases hi : i ∈ S
    · exact hex i hi
    · have hpi0 : p i = 0 := by
        have hle : p i ≤ 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact hi
        exact le_antisymm hle (hp.1 i)
      rw [hzero i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩), hpi0]

private theorem continuousOn_suppEntropy (p : ι → ℝ) :
    ContinuousOn (suppEntropy p) {y | ∀ i, 0 < p i → y i ≠ 0} := by
  classical
  unfold suppEntropy
  refine continuousOn_finsetSum _ fun i hi => continuousOn_const.mul ?_
  have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
  exact continuousOn_const.sub ((continuous_apply i).continuousOn.log fun y hy => hy i hpi)

private theorem continuousAt_suppEntropy {p : ι → ℝ} : ContinuousAt (suppEntropy p) p := by
  classical
  refine (continuousOn_suppEntropy p).continuousAt (IsOpen.mem_nhds ?_ fun i hi => hi.ne')
  have heq : {y : ι → ℝ | ∀ i, 0 < p i → y i ≠ 0} =
      ⋂ i : {i : ι // 0 < p i}, {y : ι → ℝ | y i.1 ≠ 0} := by
    ext y
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i.1) continuous_const

private theorem hasDerivAt_suppEntropy {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : p ∈ simplex ι)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorSolution A x) {t : ℝ} (ht : 0 ≤ t)
    (hxpos : ∀ i, 0 < p i → x t i ≠ 0) :
    HasDerivAt (fun s => suppEntropy p (x s)) (-(p ⬝ᵥ A *ᵥ x t - x t ⬝ᵥ A *ᵥ x t)) t := by
  classical
  let S := Finset.univ.filter (fun i => 0 < p i)
  have hs := HasDerivAt.fun_sum (u := S) fun i hi =>
    (((hx i t ht).log (hxpos i (Finset.mem_filter.mp hi).2)).const_sub (log (p i))).const_mul (p i)
  unfold suppEntropy
  convert hs using 1
  have hterm : ∀ i ∈ S, p i * -(replicatorField A (x t) i / x t i) =
      -(p i * (A *ᵥ x t) i) + p i * (x t ⬝ᵥ A *ᵥ x t) := by
    intro i hi
    have hne : x t i ≠ 0 := hxpos i (Finset.mem_filter.mp hi).2
    rw [replicatorField_apply, mul_div_cancel_left₀ _ hne]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, sum_filter_pos_eq hp, one_mul]
  have hdot : ∑ i ∈ S, p i * (A *ᵥ x t) i = p ⬝ᵥ A *ᵥ x t := by
    simp only [dotProduct]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hle : p i ≤ 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact hi
    rw [le_antisymm hle (hp.1 i), zero_mul]
  rw [hdot]
  ring

private theorem exists_support_radius {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ∃ r > 0, ∀ y : ι → ℝ, ‖y - p‖ < r → ∀ i, 0 < p i → 0 < y i := by
  classical
  let S := Finset.univ.filter (fun i => 0 < p i)
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := sum_filter_pos_eq hp
    change ∑ i ∈ S, p i = 1 at h1
    rw [hemp, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S p hSne
  refine ⟨p i₀, (Finset.mem_filter.mp hi₀S).2, fun y hy i hi => ?_⟩
  have h1 : |y i - p i| ≤ ‖y - p‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - p) i
  have h2 := neg_abs_le (y i - p i)
  have h3 := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  linarith

private theorem isClosed_simplex_annulus (p : ι → ℝ) (a b : ℝ) :
    IsCompact (simplex ι ∩ {y : ι → ℝ | a ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ b}) := by
  have hsimp : simplex ι = {y : ι → ℝ | ∀ i, 0 ≤ y i} ∩ {y : ι → ℝ | ∑ i, y i = 1} := rfl
  have hcl : IsClosed (simplex ι ∩ {y : ι → ℝ | a ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ b}) := by
    rw [hsimp]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · have hset : {y : ι → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y : ι → ℝ | 0 ≤ y i} := by ext y; simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    · exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  exact (isCompact_closedBall p b).of_isClosed_subset hcl fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.2.2

private theorem exists_pos_le_on_simplex_annulus {p : ι → ℝ} {F : (ι → ℝ) → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : ∀ y : ι → ℝ, ‖y - p‖ ≤ b → ∀ i, 0 < p i → 0 < y i)
    (hF : ContinuousOn F {y | ∀ i, 0 < p i → 0 < y i})
    (hpos : ∀ y ∈ simplex ι, (∀ i, 0 < p i → 0 < y i) → ‖y - p‖ ≤ b → y ≠ p → 0 < F y) :
    ∃ m > 0, ∀ y ∈ simplex ι, a ≤ ‖y - p‖ → ‖y - p‖ ≤ b → m ≤ F y := by
  set K := simplex ι ∩ {y : ι → ℝ | a ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ b}
  have hKc : IsCompact K := isClosed_simplex_annulus p a b
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨1, one_pos, fun y hy h1 h2 => ?_⟩
    have : y ∈ K := ⟨hy, h1, h2⟩
    rw [hK] at this
    exact absurd this (notMem_empty y)
  · obtain ⟨y₀, hy₀, hmin⟩ := hKc.exists_isMinOn hK
      (hF.mono fun y hy i hi => hb y hy.2.2 i hi)
    refine ⟨F y₀, hpos y₀ hy₀.1 (hb _ hy₀.2.2) hy₀.2.2 ?_, fun y hy h1 h2 => hmin ⟨hy, h1, h2⟩⟩
    rintro rfl
    have := hy₀.2.1
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 ha)

private theorem isESS_lyapunov_radius {A : Matrix ι ι ℝ} {p : ι → ℝ} (h : IsESS A p) :
    ∃ R > 0, (∀ y : ι → ℝ, ‖y - p‖ ≤ R → ∀ i, 0 < p i → 0 < y i) ∧
      (∀ y ∈ simplex ι, ‖y - p‖ ≤ R → y ≠ p → y ⬝ᵥ A *ᵥ y < p ⬝ᵥ A *ᵥ y) := by
  obtain ⟨r₁, hr₁, hr₁p⟩ := exists_support_radius h.1
  have hloc := (isESS_iff_isLocallySuperior A p).mp h
  obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp hloc.2
  set R := min (r₁ / 2) (r₂ / 2)
  have hR : 0 < R := lt_min (half_pos hr₁) (half_pos hr₂)
  refine ⟨R, hR, fun y hy => hr₁p y (hy.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))),
    fun y hy hnorm hne => hr₂p ?_ hy hne⟩
  rw [dist_eq_norm]
  exact hnorm.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))

private theorem isESS_lyapunovStable {A : Matrix ι ι ℝ} {p : ι → ℝ} (h : IsESS A p) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsReplicatorSolution A x → x 0 ∈ simplex ι →
      ‖x 0 - p‖ < δ → ∀ t, 0 ≤ t → ‖x t - p‖ < ε := by
  obtain ⟨R, hR, hRpos, hRsup⟩ := isESS_lyapunov_radius h
  intro ε hε
  set e := min ε R
  have he : 0 < e := lt_min hε hR
  have he_pos : ∀ y : ι → ℝ, ‖y - p‖ ≤ e → ∀ i, 0 < p i → 0 < y i := fun y hy =>
    hRpos y (hy.trans (min_le_right _ _))
  obtain ⟨m, hm, hmV⟩ := exists_pos_le_on_simplex_annulus he he_pos
    ((continuousOn_suppEntropy p).mono fun y hy i hi => (hy i hi).ne')
    fun y hy hypos _ hne => suppEntropy_pos h.1 hy hypos hne
  obtain ⟨δ, hδ, hδV⟩ := Metric.continuousAt_iff.1 (continuousAt_suppEntropy (p := p)) m hm
  refine ⟨min δ e, lt_min hδ he, fun x hx hx0 hd t ht => ?_⟩
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hf := continuous_mulVec_fitness A
  have hsimp : ∀ s, 0 ≤ s → x s ∈ simplex ι := fun s hs => hsol.mem_simplex hf hx0.1 hx0.2 hs
  have hxpos : ∀ s, 0 ≤ s → ∀ i, 0 < p i → 0 < x s i := fun s hs i hi =>
    hsol.pos_of_pos hf (he_pos (x 0) (hd.le.trans (min_le_right _ _)) i hi) hs
  have hV0 : suppEntropy p (x 0) < m := by
    have hlt := hδV (x := x 0) (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
    rw [suppEntropy_self, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (fun s => ‖x s - p‖) (Set.Icc 0 t) := fun s hs =>
    ((continuousAt_pi.2 fun i => (hx i s hs.1).continuousAt).sub
      continuousAt_const).norm.continuousWithinAt
  let E : Set ℝ := Set.Icc 0 t ∩ (fun s => ‖x s - p‖) ⁻¹' Set.Ici e
  have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, (min_le_left _ _).trans hge⟩
  have hE_bdd : BddBelow E := ⟨0, fun s hs => hs.1.1⟩
  have hE_closed : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set T := sInf E
  have hT_mem : T ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have hT0 : 0 ≤ T := hT_mem.1.1
  have hT_ge : e ≤ ‖x T - p‖ := hT_mem.2
  have hT_le_all : ∀ s ∈ Set.Icc 0 T, ‖x s - p‖ ≤ e := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · by_contra hgt
      push Not at hgt
      have hcontT : ContinuousOn (fun u => ‖x u - p‖) (Set.Icc 0 T) :=
        hcont.mono (Set.Icc_subset_Icc_right hT_mem.1.2)
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hT0 hcontT
        ⟨(hd.trans_le (min_le_right _ _)).le, hgt.le⟩
      have huE : u ∈ E := ⟨⟨hu.1, hu.2.trans hT_mem.1.2⟩, hue.ge⟩
      have hTu : T ≤ u := csInf_le hE_bdd huE
      have huT : u = T := le_antisymm hu.2 hTu
      rw [huT] at hue
      linarith
    · by_contra hgt
      push Not at hgt
      have hsE : s ∈ E := ⟨⟨hs.1, hlt.le.trans hT_mem.1.2⟩, hgt.le⟩
      exact (not_le_of_gt hlt) (csInf_le hE_bdd hsE)
  have hanti : AntitoneOn (fun s => suppEntropy p (x s)) (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => -(p ⬝ᵥ A *ᵥ x s - x s ⬝ᵥ A *ᵥ x s)) (convex_Icc 0 T)
      (fun s hs => (hasDerivAt_suppEntropy h.1 hx hs.1
        (fun i hi => (hxpos s hs.1 i hi).ne')).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_suppEntropy h.1 hx (interior_subset hs).1
        (fun i hi => (hxpos s (interior_subset hs).1 i hi).ne')).hasDerivWithinAt) fun s hs => ?_
    have hs_mem := interior_subset hs
    have hs_le : ‖x s - p‖ ≤ R := (hT_le_all s hs_mem).trans (min_le_right _ _)
    by_cases heq : x s = p
    · simp [heq]
    · linarith [hRsup (x s) (hsimp s hs_mem.1) hs_le heq]
  have h1 := hmV (x T) (hsimp T hT0) hT_ge (hT_le_all T ⟨hT0, le_rfl⟩)
  have h2 := hanti ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0
  linarith

/-- **Every ESS is asymptotically stable** (Hofbauer, Schuster and Sigmund 1979). For every
payoff matrix `A` and every ESS `p` of `A`, interior or on the boundary of `Δ`, `p` is
asymptotically stable for the replicator dynamics: `p ∈ Δ`, solutions from `Δ` exist, `p` is
Lyapunov stable on `Δ`, and `p` attracts every solution starting in `Δ` near `p`.

Source: Hofbauer, Schuster and Sigmund (1979), corollary after D4. -/
public theorem isAsymptoticallyStable_of_isESS {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (h : IsESS A p) : IsAsymptoticallyStable A p := by
  refine ⟨h.1, fun x₀ hx₀ => ?_, isESS_lyapunovStable h, ?_⟩
  · obtain ⟨x, hx0, hsol⟩ := exists_isSolution_mulVec A hx₀
    exact ⟨x, hx0, isReplicatorSolution_iff_isSolution_mulVec.mpr hsol⟩
  · obtain ⟨R, hR, hRpos, hRsup⟩ := isESS_lyapunov_radius h
    obtain ⟨δ, hδ, hstab⟩ := isESS_lyapunovStable h R hR
    refine ⟨δ, hδ, fun x hx hx0 hd => ?_⟩
    have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
    have hf := continuous_mulVec_fitness A
    have hin : ∀ s, 0 ≤ s → ‖x s - p‖ < R := hstab x hx hx0 hd
    have hsimp : ∀ s, 0 ≤ s → x s ∈ simplex ι := fun s hs => hsol.mem_simplex hf hx0.1 hx0.2 hs
    have hxpos : ∀ s, 0 ≤ s → ∀ i, 0 < p i → 0 < x s i := fun s hs i hi =>
      hsol.pos_of_pos hf (hRpos (x 0) (hin 0 le_rfl).le i hi) hs
    have hanti_add : ∀ c : ℝ, (∀ s, 0 ≤ s → c ≤ p ⬝ᵥ A *ᵥ x s - x s ⬝ᵥ A *ᵥ x s) →
        AntitoneOn (fun s => suppEntropy p (x s) + c * s) (Set.Ici 0) := by
      intro c hc
      have hderiv : ∀ s, 0 ≤ s → HasDerivAt (fun u => suppEntropy p (x u) + c * u)
          (-(p ⬝ᵥ A *ᵥ x s - x s ⬝ᵥ A *ᵥ x s) + c) s := fun s hs => by
        have h1 := hasDerivAt_suppEntropy h.1 hx hs fun i hi => (hxpos s hs i hi).ne'
        have h2 := (hasDerivAt_id' s).const_mul c
        convert h1.add h2 using 1
        ring
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s => -(p ⬝ᵥ A *ᵥ x s - x s ⬝ᵥ A *ᵥ x s) + c) (convex_Ici 0)
        (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      linarith [hc s (interior_subset hs)]
    have hanti : AntitoneOn (fun s => suppEntropy p (x s)) (Set.Ici 0) := by
      have h0 := hanti_add 0 fun s hs => by
        by_cases heq : x s = p
        · simp [heq]
        · linarith [hRsup (x s) (hsimp s hs) (hin s hs).le heq]
      simpa only [zero_mul, add_zero] using h0
    rw [Metric.tendsto_atTop]
    intro η hη
    set η' := min η R
    have hη' : 0 < η' := lt_min hη hR
    obtain ⟨m, hm, hmV⟩ := exists_pos_le_on_simplex_annulus hη' hRpos
      ((continuousOn_suppEntropy p).mono fun y hy i hi => (hy i hi).ne')
      fun y hy hypos _ hne => suppEntropy_pos h.1 hy hypos hne
    obtain ⟨ρ, hρ, hρV⟩ := Metric.continuousAt_iff.1 (continuousAt_suppEntropy (p := p)) m hm
    set ρ' := min ρ η'
    have hρ' : 0 < ρ' := lt_min hρ hη'
    have hcont_adv : Continuous fun y : ι → ℝ => p ⬝ᵥ A *ᵥ y - y ⬝ᵥ A *ᵥ y := by
      have hmA := continuous_mulVec_fitness A
      simp only [dotProduct]
      fun_prop
    obtain ⟨c, hc, hcg⟩ := exists_pos_le_on_simplex_annulus hρ' hRpos
      hcont_adv.continuousOn fun y hy _ hle hne => sub_pos.2 (hRsup y hy hle hne)
    have hclaim : ∃ T, 0 ≤ T ∧ suppEntropy p (x T) < m := by
      by_contra hno
      push Not at hno
      have hfar : ∀ s, 0 ≤ s → ρ' ≤ ‖x s - p‖ := fun s hs => by
        by_contra hlt
        push Not at hlt
        have := hρV (x := x s) (by rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
        rw [suppEntropy_self, Real.dist_eq, sub_zero] at this
        linarith [hno s hs, le_abs_self (suppEntropy p (x s))]
      have hantic := hanti_add c fun s hs =>
        hcg (x s) (hsimp s hs) (hfar s hs) (hin s hs).le
      have hV0 := hno 0 le_rfl
      set T := suppEntropy p (x 0) / c + 1
      have hT : 0 ≤ T := by
        have : 0 ≤ suppEntropy p (x 0) / c := div_nonneg (hm.le.trans hV0) hc.le
        linarith
      have h1 := hantic (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
      have hcT : c * T = suppEntropy p (x 0) + c := by
        dsimp only [T]
        field_simp [hc.ne']
      simp only [mul_zero, add_zero] at h1
      linarith [hno T hT]
    obtain ⟨T, hT0, hTV⟩ := hclaim
    refine ⟨T, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hs0 : 0 ≤ s := hT0.trans hs
    have hsT := hanti (Set.mem_Ici.2 hT0) (Set.mem_Ici.2 hs0) hs
    by_contra hge
    push Not at hge
    have := hmV (x s) (hsimp s hs0) ((min_le_left _ _).trans hge) (hin s hs0).le
    linarith

/-! ### Part 2: Elementary Barbalat lemmas and the four-member hypercycle -/

private theorem abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {M a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s) (hM : ∀ s ∈ Set.Icc a b, |f' s| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => hf s (Set.Ioo_subset_Icc_self hs))
    have hfc : |f' c| ≤ M := hM c (Set.Ioo_subset_Icc_self hc)
    have hdiff : f b - f a = f' c * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
      field_simp [hne] at hslope
      linarith
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.2 hlt)]
    exact mul_le_mul_of_nonneg_right hfc (sub_nonneg.2 hab)

private theorem tendsto_zero_of_lyapunov_sq {W W' f f' : ℝ → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hWnn : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hWderiv : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t)
    (hWle : ∀ t, 0 ≤ t → W' t ≤ -(m * f t ^ 2))
    (hfderiv : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hfbd : ∀ t, 0 ≤ t → |f' t| ≤ M) :
    Tendsto f atTop (𝓝 0) := by
  have hWanti : AntitoneOn W (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') (convex_Ici 0)
      (fun t ht => (hWderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hWderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have := hWle t (interior_subset ht)
    nlinarith [sq_nonneg (f t)]
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  set h := ε / (2 * M)
  have hh : 0 < h := div_pos hε (by positivity)
  set δ := m * (ε / 2) ^ 2 * h
  have hδ : 0 < δ := by positivity
  have hdrop : ∀ t, 0 ≤ t → ε ≤ |f t| → W (t + h) ≤ W t - δ := by
    intro t ht hft
    have hseg_deriv : ∀ s, t ≤ s → HasDerivAt (fun u => W u + m * (ε / 2) ^ 2 * u)
        (W' s + m * (ε / 2) ^ 2) s := fun s hs => by
      have h1 := hWderiv s (ht.trans hs)
      have h2 := (hasDerivAt_id' s).const_mul (m * (ε / 2) ^ 2)
      convert h1.add h2 using 1
      ring
    have hanti_seg : AntitoneOn (fun s => W s + m * (ε / 2) ^ 2 * s) (Set.Icc t (t + h)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s => W' s + m * (ε / 2) ^ 2) (convex_Icc t (t + h))
        (fun s hs => (hseg_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hseg_deriv s (interior_subset hs).1).hasDerivWithinAt)
        fun s hs => ?_
      have hs_mem := interior_subset hs
      have hs0 : 0 ≤ s := ht.trans hs_mem.1
      have hdiff : |f s - f t| ≤ M * (s - t) :=
        abs_sub_le_of_deriv_bound hs_mem.1
          (fun u hu => hfderiv u (ht.trans hu.1))
          (fun u hu => hfbd u (ht.trans hu.1))
      have hMh : M * (s - t) ≤ ε / 2 := by
        have hst : s - t ≤ h := by linarith [hs_mem.2]
        have h1 : M * (s - t) ≤ M * h := mul_le_mul_of_nonneg_left hst hM.le
        have h2 : M * h = ε / 2 := by dsimp only [h]; field_simp [hM.ne']
        linarith
      have hfs : ε / 2 ≤ |f s| := by
        have htri : |f t| ≤ |f s - f t| + |f s| := by
          have := abs_add_le (f t - f s) (f s)
          rw [sub_add_cancel, abs_sub_comm] at this
          exact this
        linarith
      have hsq : (ε / 2) ^ 2 ≤ f s ^ 2 := by
        rw [← sq_abs (f s)]
        exact pow_le_pow_left₀ (by linarith) hfs 2
      have := hWle s hs0
      nlinarith
    have hstep := hanti_seg ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only [δ] at ⊢
    linarith
  have hnext : ∀ T, 0 ≤ T → ∃ t, T ≤ t ∧ ε ≤ |f t| := fun T _ => by
    obtain ⟨t, htT, hft⟩ := hfreq T
    rw [Real.dist_eq, sub_zero] at hft
    exact ⟨t, htT, hft⟩
  have hseq : ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ W (t + h) ≤ W 0 - ((n : ℝ) + 1) * δ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t, ht0, hft⟩ := hnext 0 le_rfl
      refine ⟨t, ht0, ?_⟩
      have h1 := hdrop t ht0 hft
      have h2 := hWanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht0) ht0
      push_cast
      linarith
    | succ n ih =>
      obtain ⟨t, ht0, hWt⟩ := ih
      obtain ⟨t', ht'ge, hft'⟩ := hnext (t + h) (by linarith)
      have ht'0 : 0 ≤ t' := by linarith
      refine ⟨t', ht'0, ?_⟩
      have h1 := hdrop t' ht'0 hft'
      have h2 := hWanti (Set.mem_Ici.2 (by linarith : 0 ≤ t + h)) (Set.mem_Ici.2 ht'0) ht'ge
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (W 0 / δ)
  obtain ⟨t, ht0, hWt⟩ := hseq N
  have hW_neg : W (t + h) < 0 := by
    have hprod : W 0 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    linarith
  linarith [hWnn (t + h) (by linarith)]

private theorem tendsto_deriv_zero_of_tendsto_zero {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hM : 0 < M) (hf_lim : Tendsto f atTop (𝓝 0))
    (hfderiv : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf'deriv : ∀ t, 0 ≤ t → HasDerivAt f' (f'' t) t)
    (hf''bd : ∀ t, 0 ≤ t → |f'' t| ≤ M) :
    Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf_lim ⊢
  intro ε hε
  set h := ε / (2 * M)
  have hh : 0 < h := div_pos hε (by positivity)
  obtain ⟨T₀, hT₀⟩ := hf_lim (ε * h / 4) (by positivity)
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hft : |f t| < ε * h / 4 := by
    simpa [Real.dist_eq] using hT₀ t htT
  have hfth : |f (t + h)| < ε * h / 4 := by
    simpa [Real.dist_eq] using hT₀ (t + h) (by linarith)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + h)
    (fun s hs => (hfderiv s (ht0.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hfderiv s (ht0.trans (Set.Ioo_subset_Icc_self hs).1))
  have hc_sub : t + h - t = h := by ring
  rw [hc_sub] at hslope
  have hfc : |f' c| < ε / 2 := by
    rw [hslope, abs_div, abs_of_pos hh]
    have htri : |f (t + h) - f t| ≤ |f (t + h)| + |f t| := abs_sub _ _
    have hsum : |f (t + h) - f t| < ε * h / 2 := by linarith
    rw [div_lt_iff₀ hh]
    linarith
  have hdiff : |f' c - f' t| ≤ ε / 2 := by
    have h1 := abs_sub_le_of_deriv_bound hc.1.le
      (fun s hs => hf'deriv s (ht0.trans hs.1))
      (fun s hs => hf''bd s (ht0.trans hs.1))
    have hct : c - t ≤ h := by linarith [hc.2]
    have h2 : M * (c - t) ≤ M * h := mul_le_mul_of_nonneg_left hct hM.le
    have h3 : M * h = ε / 2 := by dsimp only [h]; field_simp [hM.ne']
    linarith
  rw [Real.dist_eq, sub_zero]
  have htri : |f' t| ≤ |f' c - f' t| + |f' c| := by
    have := abs_add_le (f' t - f' c) (f' c)
    rw [sub_add_cancel, abs_sub_comm] at this
    exact this
  linarith

/-- The payoff matrix of the **four-member hypercycle** with rates `k`:
`a_{i, i-1} = k_i` (indices mod 4) and all other entries `0`. -/
def hypercycle (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if j = i - 1 then k i else 0

private theorem hypercycle_mulVec (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    (hypercycle k *ᵥ x) i = k i * x (i - 1) := by
  simp only [mulVec, dotProduct, hypercycle, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private noncomputable def hypercycleEquil (k : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let S := ∑ j : Fin 4, (k j)⁻¹
  fun i => (k (i + 1))⁻¹ / S

private theorem hypercycleEquil_pos {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) (i : Fin 4) :
    0 < hypercycleEquil k i := by
  have hS : 0 < ∑ j : Fin 4, (k j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) ⟨0, Finset.mem_univ 0⟩
  exact div_pos (inv_pos.2 (hk (i + 1))) hS

private theorem hypercycleEquil_sum {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ∑ i : Fin 4, hypercycleEquil k i = 1 := by
  have hS : (∑ j : Fin 4, (k j)⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) ⟨0, Finset.mem_univ 0⟩).ne'
  simp only [hypercycleEquil, div_eq_mul_inv, ← Finset.sum_mul]
  have hperm : ∑ i : Fin 4, (k (i + 1))⁻¹ = ∑ j : Fin 4, (k j)⁻¹ := by
    simp only [Fin.sum_univ_four]
    have h0 : ((0 : Fin 4) + 1) = 1 := by decide
    have h1 : ((1 : Fin 4) + 1) = 2 := by decide
    have h2 : ((2 : Fin 4) + 1) = 3 := by decide
    have h3 : ((3 : Fin 4) + 1) = 0 := by decide
    rw [h0, h1, h2, h3]
    ring
  rw [hperm, mul_inv_cancel₀ hS]

private theorem hypercycleEquil_mem {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    hypercycleEquil k ∈ simplex (Fin 4) :=
  ⟨fun i => (hypercycleEquil_pos hk i).le, hypercycleEquil_sum hk⟩

private theorem hypercycleEquil_mulVec {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) (i : Fin 4) :
    (hypercycle k *ᵥ hypercycleEquil k) i = (∑ j : Fin 4, (k j)⁻¹)⁻¹ := by
  rw [hypercycle_mulVec, hypercycleEquil]
  simp only [sub_add_cancel]
  rw [mul_div_assoc', mul_inv_cancel₀ (hk i).ne', one_div]

private theorem hypercycle_not_isESS_at_equil {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ¬ IsESS (hypercycle k) (hypercycleEquil k) := by
  set p := hypercycleEquil k
  have hp_pos : ∀ i, 0 < p i := hypercycleEquil_pos hk
  have hp_sum : ∑ i : Fin 4, p i = 1 := hypercycleEquil_sum hk
  set t := min (p 0) (p 2)
  have ht : 0 < t := lt_min (hp_pos 0) (hp_pos 2)
  let q : Fin 4 → ℝ := ![p 0 + t, p 1, p 2 - t, p 3]
  have hq_mem : q ∈ simplex (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ p 0 + t; linarith [hp_pos 0]
      · change 0 ≤ p 1; exact (hp_pos 1).le
      · change 0 ≤ p 2 - t; linarith [min_le_right (p 0) (p 2)]
      · change 0 ≤ p 3; exact (hp_pos 3).le
    · simp only [Fin.sum_univ_four, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      simp only [Fin.sum_univ_four] at hp_sum
      linarith
  have hq_ne : q ≠ p := by
    intro h
    have h0 := congrFun h 0
    simp only [q, Matrix.cons_val_zero] at h0
    linarith
  have hAp : ∀ x ∈ simplex (Fin 4), x ⬝ᵥ hypercycle k *ᵥ p = (∑ j : Fin 4, (k j)⁻¹)⁻¹ := by
    intro x hx
    simp only [dotProduct, p, hypercycleEquil_mulVec hk, ← Finset.sum_mul, hx.2, one_mul]
  have hq_eq_p : q ⬝ᵥ hypercycle k *ᵥ q = p ⬝ᵥ hypercycle k *ᵥ q := by
    simp only [dotProduct, hypercycle_mulVec, Fin.sum_univ_four, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    have h0 : ((0 : Fin 4) - 1) = 3 := by decide
    have h1 : ((1 : Fin 4) - 1) = 0 := by decide
    have h2 : ((2 : Fin 4) - 1) = 1 := by decide
    have h3 : ((3 : Fin 4) - 1) = 2 := by decide
    rw [h0, h1, h2, h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hk0 : k 0 * p 3 = (∑ j : Fin 4, (k j)⁻¹)⁻¹ := by
      simpa [h0, hypercycle_mulVec] using hypercycleEquil_mulVec hk 0
    have hk2 : k 2 * p 1 = (∑ j : Fin 4, (k j)⁻¹)⁻¹ := by
      simpa [h2, hypercycle_mulVec] using hypercycleEquil_mulVec hk 2
    have hmul : t * (k 0 * p 3) = t * (k 2 * p 1) := congrArg (t * ·) (hk0.trans hk2.symm)
    linarith
  intro hESS
  rcases hESS.2 q hq_mem hq_ne with hlt | ⟨_, hlt⟩
  · rw [hAp q hq_mem, hAp p ⟨fun i => (hp_pos i).le, hp_sum⟩] at hlt
    exact lt_irrefl _ hlt
  · linarith

/-! #### Barycentric rescaling for the four-member hypercycle -/

private noncomputable def hcC (k : Fin 4 → ℝ) : ℝ :=
  (∑ j : Fin 4, (k j)⁻¹)⁻¹

private noncomputable def hcR (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 4, x j / hypercycleEquil k j

private noncomputable def hcY (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (x i / hypercycleEquil k i) / hcR k x

private noncomputable def hcQ₀ : Fin 4 → ℝ :=
  fun _ => 1 / 4

private noncomputable def hcW (k : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  suppEntropy hcQ₀ (hcY k x)

private theorem hcC_pos {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) : 0 < hcC k :=
  inv_pos.2 (Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) ⟨0, Finset.mem_univ 0⟩)

private theorem hcQ₀_mem : hcQ₀ ∈ simplex (Fin 4) :=
  ⟨fun _ => by norm_num [hcQ₀], by simp [hcQ₀]⟩

private theorem hcR_pos {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < hcR k x :=
  Finset.sum_pos (fun j _ => div_pos (hx j) (hypercycleEquil_pos hk j)) ⟨0, Finset.mem_univ 0⟩

private theorem hcY_pos {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) (i : Fin 4) : 0 < hcY k x i :=
  div_pos (div_pos (hx i) (hypercycleEquil_pos hk i)) (hcR_pos hk hx)

private theorem hcY_mem {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 < x i) : hcY k x ∈ simplex (Fin 4) := by
  refine ⟨fun i => (hcY_pos hk hx i).le, ?_⟩
  simp only [hcY, div_eq_mul_inv, ← Finset.sum_mul]
  change hcR k x * (hcR k x)⁻¹ = 1
  exact mul_inv_cancel₀ (hcR_pos hk hx).ne'

private theorem hcR_self {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    hcR k (hypercycleEquil k) = 4 := by
  simp only [hcR, Fin.sum_univ_four]
  rw [div_self (hypercycleEquil_pos hk 0).ne', div_self (hypercycleEquil_pos hk 1).ne',
    div_self (hypercycleEquil_pos hk 2).ne', div_self (hypercycleEquil_pos hk 3).ne']
  norm_num

private theorem hcY_self {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    hcY k (hypercycleEquil k) = hcQ₀ := by
  funext i
  simp only [hcY, hcR_self hk, hcQ₀, div_self (hypercycleEquil_pos hk i).ne']

private theorem hcY_eq_iff {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : Fin 4 → ℝ}
    (hx : x ∈ simplex (Fin 4)) (hxpos : ∀ i, 0 < x i) :
    hcY k x = hcQ₀ ↔ x = hypercycleEquil k := by
  constructor
  · intro hyq
    have hratio : ∀ i, x i / hypercycleEquil k i = hcR k x / 4 := fun i => by
      have hi := congrFun hyq i
      simp only [hcY, hcQ₀] at hi
      rw [div_eq_iff (hcR_pos hk hxpos).ne'] at hi
      linarith
    have hx_eq : ∀ i, x i = (hcR k x / 4) * hypercycleEquil k i := fun i => by
      have := hratio i
      rw [div_eq_iff (hypercycleEquil_pos hk i).ne'] at this
      linarith
    have hR4 : hcR k x / 4 = 1 := by
      have h1 : ∑ i : Fin 4, x i = (hcR k x / 4) * ∑ i : Fin 4, hypercycleEquil k i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hx_eq i
      rw [hx.2, hypercycleEquil_sum hk, mul_one] at h1
      exact h1.symm
    funext i
    rw [hx_eq i, hR4, one_mul]
  · rintro rfl
    exact hcY_self hk

private theorem hcW_self {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    hcW k (hypercycleEquil k) = 0 := by
  simp [hcW, hcY_self hk, suppEntropy_self]

private theorem hcW_pos {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : Fin 4 → ℝ}
    (hx : x ∈ simplex (Fin 4)) (hxpos : ∀ i, 0 < x i) (hne : x ≠ hypercycleEquil k) :
    0 < hcW k x :=
  suppEntropy_pos hcQ₀_mem (hcY_mem hk hxpos) (fun i _ => hcY_pos hk hxpos i)
    (mt (hcY_eq_iff hk hx hxpos).mp hne)

private theorem continuousOn_hcW {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ContinuousOn (hcW k) {x | ∀ i, 0 < x i} := by
  have hR_cont : Continuous (hcR k) := by
    unfold hcR
    fun_prop
  have hy_contOn : ContinuousOn (hcY k) {x | ∀ i, 0 < x i} :=
    continuousOn_pi.2 fun i => by
      have hnum : Continuous (fun y : Fin 4 → ℝ => y i / hypercycleEquil k i) := by fun_prop
      exact hnum.continuousOn.div hR_cont.continuousOn fun x hx => (hcR_pos hk hx).ne'
  exact (continuousOn_suppEntropy hcQ₀).comp hy_contOn fun x hx i _ => (hcY_pos hk hx i).ne'

private theorem continuousAt_hcW {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ContinuousAt (hcW k) (hypercycleEquil k) := by
  refine (continuousOn_hcW hk).continuousAt (IsOpen.mem_nhds ?_ (hypercycleEquil_pos hk))
  have heq : {x : Fin 4 → ℝ | ∀ i, 0 < x i} = ⋂ i : Fin 4, {x | 0 < x i} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

private theorem hc_hasDerivAt_R_Y_W {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ → Fin 4 → ℝ} (hx : IsReplicatorSolution (hypercycle k) x)
    (hxpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i) {t : ℝ} (ht : 0 ≤ t) :
    let R := hcR k (x t)
    let y := hcY k (x t)
    let Ψ := ∑ j : Fin 4, y j * y (j - 1)
    HasDerivAt (fun s => hcR k (x s))
      (hcC k * R ^ 2 * Ψ - R * (x t ⬝ᵥ hypercycle k *ᵥ x t)) t ∧
    (∀ i, HasDerivAt (fun s => hcY k (x s) i) (hcC k * R * y i * (y (i - 1) - Ψ)) t) ∧
    HasDerivAt (fun s => hcW k (x s))
      (-(hcC k * R / 4 * ((y 0 + y 2) - (y 1 + y 3)) ^ 2)) t := by
  dsimp only
  have hRt : 0 < hcR k (x t) := hcR_pos hk (hxpos t ht)
  have hkp : ∀ i : Fin 4, k i * hypercycleEquil k (i - 1) = hcC k := fun i => by
    simpa [hcC, hypercycle_mulVec] using hypercycleEquil_mulVec hk i
  have hxi_eq : ∀ i : Fin 4, x t i / hypercycleEquil k i = hcR k (x t) * hcY k (x t) i := by
    intro i
    simp only [hcY]
    field_simp [hRt.ne']
  have hu_deriv : ∀ i : Fin 4, HasDerivAt (fun s => x s i / hypercycleEquil k i)
      ((x t i / hypercycleEquil k i) *
        (hcC k * hcR k (x t) * hcY k (x t) (i - 1) - x t ⬝ᵥ hypercycle k *ᵥ x t)) t := by
    intro i
    have h1 := (hx i t ht).div_const (hypercycleEquil k i)
    convert h1 using 1
    rw [replicatorField_apply, hypercycle_mulVec]
    have hkx : k i * x t (i - 1) = hcC k * hcR k (x t) * hcY k (x t) (i - 1) := by
      have hpi1 : hypercycleEquil k (i - 1) ≠ 0 := (hypercycleEquil_pos hk (i - 1)).ne'
      calc k i * x t (i - 1)
          = (k i * hypercycleEquil k (i - 1)) * (x t (i - 1) / hypercycleEquil k (i - 1)) := by
            field_simp [hpi1]
        _ = hcC k * (hcR k (x t) * hcY k (x t) (i - 1)) := by rw [hkp i, hxi_eq (i - 1)]
        _ = hcC k * hcR k (x t) * hcY k (x t) (i - 1) := by ring
    rw [hkx]
    ring
  have hR_deriv : HasDerivAt (fun s => hcR k (x s))
      (hcC k * hcR k (x t) ^ 2 * (∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
        hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t)) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun i _ => hu_deriv i
    have hterm : ∀ i : Fin 4,
        (x t i / hypercycleEquil k i) *
          (hcC k * hcR k (x t) * hcY k (x t) (i - 1) - x t ⬝ᵥ hypercycle k *ᵥ x t) =
        hcC k * hcR k (x t) ^ 2 * (hcY k (x t) i * hcY k (x t) (i - 1)) -
          (x t i / hypercycleEquil k i) * (x t ⬝ᵥ hypercycle k *ᵥ x t) := by
      intro i
      rw [hxi_eq i]
      ring
    have heq : ∑ i : Fin 4, (x t i / hypercycleEquil k i) *
          (hcC k * hcR k (x t) * hcY k (x t) (i - 1) - x t ⬝ᵥ hypercycle k *ᵥ x t) =
        hcC k * hcR k (x t) ^ 2 * (∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
          hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t) := by
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    rw [← heq]
    exact hsum
  have hy_i : ∀ i : Fin 4, HasDerivAt (fun s => hcY k (x s) i)
      (hcC k * hcR k (x t) * hcY k (x t) i *
        (hcY k (x t) (i - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1))) t := by
    intro i
    have hq := (hu_deriv i).fun_div hR_deriv hRt.ne'
    have hval : ((x t i / hypercycleEquil k i *
          (hcC k * hcR k (x t) * hcY k (x t) (i - 1) - x t ⬝ᵥ hypercycle k *ᵥ x t)) *
          hcR k (x t) -
        (x t i / hypercycleEquil k i) *
          (hcC k * hcR k (x t) ^ 2 * (∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
            hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t))) / hcR k (x t) ^ 2 =
        hcC k * hcR k (x t) * hcY k (x t) i *
          (hcY k (x t) (i - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) := by
      rw [hxi_eq i]
      field_simp [hRt.ne']
      ring
    rw [← hval]
    exact hq
  have hW_deriv : HasDerivAt (fun s => hcW k (x s))
      (-(hcC k * hcR k (x t) / 4 *
        ((hcY k (x t) 0 + hcY k (x t) 2) - (hcY k (x t) 1 + hcY k (x t) 3)) ^ 2)) t := by
    have hfilt : (by classical exact Finset.univ.filter (fun i : Fin 4 => 0 < hcQ₀ i)) =
        Finset.univ := by
      ext i; simp [hcQ₀]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun i _ =>
      (((hy_i i).log (hcY_pos hk (hxpos t ht) i).ne').const_sub (log (1 / 4 : ℝ))).const_mul
        (1 / 4 : ℝ)
    have hWeq : (fun s => hcW k (x s)) =
        fun s => ∑ i : Fin 4, (1 / 4 : ℝ) * (log (1 / 4 : ℝ) - log (hcY k (x s) i)) := by
      funext s
      classical
      simp only [hcW, suppEntropy, hfilt]
      simp only [hcQ₀]
    rw [hWeq]
    convert hsum using 1
    have hterm : ∀ i : Fin 4,
        (1 / 4 : ℝ) * -(hcC k * hcR k (x t) * hcY k (x t) i *
          (hcY k (x t) (i - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) /
          hcY k (x t) i) =
        -(hcC k * hcR k (x t) / 4) *
          (hcY k (x t) (i - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) := by
      intro i
      field_simp [(hcY_pos hk (hxpos t ht) i).ne']
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
    have hysum : hcY k (x t) 0 + hcY k (x t) 1 + hcY k (x t) 2 + hcY k (x t) 3 = 1 := by
      have := (hcY_mem hk (hxpos t ht)).2
      simpa [Fin.sum_univ_four] using this
    have h0 : ((0 : Fin 4) - 1) = 3 := by decide
    have h1 : ((1 : Fin 4) - 1) = 0 := by decide
    have h2 : ((2 : Fin 4) - 1) = 1 := by decide
    have h3 : ((3 : Fin 4) - 1) = 2 := by decide
    simp only [Fin.sum_univ_four, h0, h1, h2, h3]
    set y0 := hcY k (x t) 0
    set y1 := hcY k (x t) 1
    set y2 := hcY k (x t) 2
    set y3 := hcY k (x t) 3
    have hsq1 : (y0 + y1 + y2 + y3) ^ 2 = y0 + y1 + y2 + y3 := by
      rw [hysum]; norm_num
    have halg : y3 - (y0 * y3 + y1 * y0 + y2 * y1 + y3 * y2) +
        (y0 - (y0 * y3 + y1 * y0 + y2 * y1 + y3 * y2)) +
        (y1 - (y0 * y3 + y1 * y0 + y2 * y1 + y3 * y2)) +
        (y2 - (y0 * y3 + y1 * y0 + y2 * y1 + y3 * y2)) =
        (y0 + y2 - (y1 + y3)) ^ 2 := by
      linear_combination -hsq1
    rw [halg]
    ring
  exact ⟨hR_deriv, hy_i, hW_deriv⟩

private theorem hypercycle_lyapunovStable {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 4 → ℝ, IsReplicatorSolution (hypercycle k) x →
      x 0 ∈ simplex (Fin 4) → ‖x 0 - hypercycleEquil k‖ < δ →
      ∀ t, 0 ≤ t → ‖x t - hypercycleEquil k‖ < ε := by
  obtain ⟨r₀, hr₀, hr₀p⟩ := exists_support_radius (hypercycleEquil_mem hk)
  have hr₀_pos : ∀ x : Fin 4 → ℝ, ‖x - hypercycleEquil k‖ < r₀ → ∀ i, 0 < x i := fun x hx i =>
    hr₀p x hx i (hypercycleEquil_pos hk i)
  intro ε hε
  set e := min ε (r₀ / 2)
  have he : 0 < e := lt_min hε (half_pos hr₀)
  have he_pos : ∀ y : Fin 4 → ℝ, ‖y - hypercycleEquil k‖ ≤ e → ∀ i, 0 < y i := fun y hy =>
    hr₀_pos y (hy.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
  obtain ⟨m, hm, hmW⟩ := exists_pos_le_on_simplex_annulus (p := hypercycleEquil k) he
    (fun y hy i _ => he_pos y hy i)
    ((continuousOn_hcW hk).mono fun y hy i => hy i (hypercycleEquil_pos hk i))
    (fun y hy hypos _ hne => hcW_pos hk hy (fun i => hypos i (hypercycleEquil_pos hk i)) hne)
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousAt_iff.1 (continuousAt_hcW hk) m hm
  refine ⟨min δ e, lt_min hδ he, fun x hx hx0 hd t ht => ?_⟩
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hf := continuous_mulVec_fitness (hypercycle k)
  have hsimp : ∀ s, 0 ≤ s → x s ∈ simplex (Fin 4) := fun s hs => hsol.mem_simplex hf hx0.1 hx0.2 hs
  have hxpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i =>
    hsol.pos_of_pos hf (he_pos (x 0) (hd.le.trans (min_le_right _ _)) i) hs
  have hWanti : AntitoneOn (fun s => hcW k (x s)) (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => -(hcC k * hcR k (x s) / 4 *
        ((hcY k (x s) 0 + hcY k (x s) 2) - (hcY k (x s) 1 + hcY k (x s) 3)) ^ 2))
      (convex_Ici 0)
      (fun s hs => (hc_hasDerivAt_R_Y_W hk hx hxpos hs).2.2.continuousAt.continuousWithinAt)
      (fun s hs =>
        (hc_hasDerivAt_R_Y_W hk hx hxpos (interior_subset hs)).2.2.hasDerivWithinAt)
      fun s hs => ?_
    have hcpos : 0 < hcC k := hcC_pos hk
    have hRs : 0 < hcR k (x s) := hcR_pos hk (hxpos s (interior_subset hs))
    exact neg_nonpos.2 (mul_nonneg (div_nonneg (mul_nonneg hcpos.le hRs.le) (by norm_num))
      (sq_nonneg _))
  have hW0 : hcW k (x 0) < m := by
    have hlt := hδW (x := x 0) (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
    rw [hcW_self hk, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn (fun s => ‖x s - hypercycleEquil k‖) (Set.Icc 0 t) := fun s hs =>
    ((continuousAt_pi.2 fun i => (hx i s hs.1).continuousAt).sub
      continuousAt_const).norm.continuousWithinAt
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht hcont
    ⟨(hd.trans_le (min_le_right _ _)).le, (min_le_left _ _).trans hge⟩
  have h1 := hmW (x s) (hsimp s hs.1) hse.ge hse.le
  have h2 := hWanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs.1) hs.1
  linarith

/-! #### Barbalat convergence of interior four-member hypercycle orbits -/

private noncomputable def hcD (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (hcY k (x t) 0 + hcY k (x t) 2) - (hcY k (x t) 1 + hcY k (x t) 3)

private noncomputable def hcA (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (hcY k (x t) 0 - hcY k (x t) 2) / 2

private noncomputable def hcB (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (hcY k (x t) 1 - hcY k (x t) 3) / 2

private noncomputable def hcD' (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  hcC k * hcR k (x t) * (-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4)

private noncomputable def hcA' (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  hcC k * hcR k (x t) *
    (-hcB k x t / 4 - (hcA k x t + hcB k x t) * hcD k x t / 4 + hcA k x t * hcD k x t ^ 2 / 4)

private noncomputable def hcB' (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  hcC k * hcR k (x t) *
    (hcA k x t / 4 + (hcB k x t - hcA k x t) * hcD k x t / 4 + hcB k x t * hcD k x t ^ 2 / 4)

private noncomputable def hcR' (k : Fin 4 → ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  hcC k * hcR k (x t) ^ 2 * (∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
    hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t)

private theorem hc_coords {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : ℝ → Fin 4 → ℝ}
    {t : ℝ} (hxpos : ∀ i, 0 < x t i) :
    hcY k (x t) 0 = 1 / 4 + hcD k x t / 4 + hcA k x t ∧
    hcY k (x t) 2 = 1 / 4 + hcD k x t / 4 - hcA k x t ∧
    hcY k (x t) 1 = 1 / 4 - hcD k x t / 4 + hcB k x t ∧
    hcY k (x t) 3 = 1 / 4 - hcD k x t / 4 - hcB k x t := by
  have hysum : hcY k (x t) 0 + hcY k (x t) 1 + hcY k (x t) 2 + hcY k (x t) 3 = 1 := by
    have := (hcY_mem hk hxpos).2
    simpa [Fin.sum_univ_four] using this
  dsimp only [hcD, hcA, hcB]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private theorem hc_dab_bd {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : ℝ → Fin 4 → ℝ}
    {t : ℝ} (hxpos : ∀ i, 0 < x t i) :
    |hcD k x t| ≤ 1 ∧ |hcA k x t| ≤ 1 ∧ |hcB k x t| ≤ 1 := by
  have hy_pos : ∀ i, 0 < hcY k (x t) i := hcY_pos hk hxpos
  have hysum : hcY k (x t) 0 + hcY k (x t) 1 + hcY k (x t) 2 + hcY k (x t) 3 = 1 := by
    have := (hcY_mem hk hxpos).2
    simpa [Fin.sum_univ_four] using this
  have h0 := hy_pos 0
  have h1 := hy_pos 1
  have h2 := hy_pos 2
  have h3 := hy_pos 3
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]; dsimp only [hcD]; constructor <;> linarith
  · rw [abs_le]; dsimp only [hcA]; constructor <;> linarith
  · rw [abs_le]; dsimp only [hcB]; constructor <;> linarith

private theorem hc_derivs_d_a_b {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ → Fin 4 → ℝ} (hx : IsReplicatorSolution (hypercycle k) x)
    (hxpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (hcD k x) (hcD' k x t) t ∧
    HasDerivAt (hcA k x) (hcA' k x t) t ∧
    HasDerivAt (hcB k x) (hcB' k x t) t := by
  have hyi := (hc_hasDerivAt_R_Y_W hk hx hxpos ht).2.1
  obtain ⟨hy0, hy2, hy1, hy3⟩ := hc_coords hk (hxpos t ht)
  have h01 : ((0 : Fin 4) - 1) = 3 := by decide
  have h11 : ((1 : Fin 4) - 1) = 0 := by decide
  have h21 : ((2 : Fin 4) - 1) = 1 := by decide
  have h31 : ((3 : Fin 4) - 1) = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hyi 0).fun_add (hyi 2)).fun_sub ((hyi 1).fun_add (hyi 3))
    have hval : (hcC k * hcR k (x t) * hcY k (x t) 0 *
          (hcY k (x t) (0 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) +
        hcC k * hcR k (x t) * hcY k (x t) 2 *
          (hcY k (x t) (2 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1))) -
      (hcC k * hcR k (x t) * hcY k (x t) 1 *
          (hcY k (x t) (1 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) +
        hcC k * hcR k (x t) * hcY k (x t) 3 *
          (hcY k (x t) (3 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1))) =
      hcD' k x t := by
      dsimp only [hcD']
      simp only [Fin.sum_univ_four, h01, h11, h21, h31]
      rw [hy0, hy1, hy2, hy3]
      ring
    rw [← hval]
    exact h
  · have h := ((hyi 0).fun_sub (hyi 2)).div_const 2
    have hval : (hcC k * hcR k (x t) * hcY k (x t) 0 *
          (hcY k (x t) (0 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
        hcC k * hcR k (x t) * hcY k (x t) 2 *
          (hcY k (x t) (2 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1))) / 2 =
      hcA' k x t := by
      dsimp only [hcA']
      simp only [Fin.sum_univ_four, h01, h11, h21, h31]
      rw [hy0, hy1, hy2, hy3]
      ring
    rw [← hval]
    exact h
  · have h := ((hyi 1).fun_sub (hyi 3)).div_const 2
    have hval : (hcC k * hcR k (x t) * hcY k (x t) 1 *
          (hcY k (x t) (1 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)) -
        hcC k * hcR k (x t) * hcY k (x t) 3 *
          (hcY k (x t) (3 - 1) - ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1))) / 2 =
      hcB' k x t := by
      dsimp only [hcB']
      simp only [Fin.sum_univ_four, h01, h11, h21, h31]
      rw [hy0, hy1, hy2, hy3]
      ring
    rw [← hval]
    exact h

private theorem hc_uniform_bounds {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    ∃ pmin pmax kmax : ℝ, 0 < pmin ∧ 0 < pmax ∧ 0 < kmax ∧
      ∀ (x : ℝ → Fin 4 → ℝ), (∀ t, 0 ≤ t → x t ∈ simplex (Fin 4)) →
      (∀ t, 0 ≤ t → ∀ i, 0 < x t i) →
      ∀ t, 0 ≤ t →
        1 / pmax ≤ hcR k (x t) ∧ hcR k (x t) ≤ 1 / pmin ∧
        |hcR' k x t| ≤ hcC k / pmin ^ 2 + kmax / pmin ∧
        |hcD' k x t| ≤ 5 * hcC k / pmin ∧
        |hcA' k x t| ≤ 5 * hcC k / pmin ∧
        |hcB' k x t| ≤ 5 * hcC k / pmin := by
  obtain ⟨i_min, _, hp_min_le⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
    (hypercycleEquil k) ⟨0, Finset.mem_univ 0⟩
  obtain ⟨i_max, _, hp_max_ge⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (hypercycleEquil k) ⟨0, Finset.mem_univ 0⟩
  obtain ⟨j_max, _, hk_max_ge⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    k ⟨0, Finset.mem_univ 0⟩
  set pmin := hypercycleEquil k i_min
  set pmax := hypercycleEquil k i_max
  set kmax := k j_max
  have hpmin : 0 < pmin := hypercycleEquil_pos hk i_min
  have hpmax : 0 < pmax := hypercycleEquil_pos hk i_max
  have hkmax : 0 < kmax := hk j_max
  have hc : 0 < hcC k := hcC_pos hk
  refine ⟨pmin, pmax, kmax, hpmin, hpmax, hkmax, fun x hsimp hxpos t ht => ?_⟩
  have hxsum : ∑ j : Fin 4, x t j = 1 := (hsimp t ht).2
  have hRlo : 1 / pmax ≤ hcR k (x t) := by
    have hle : ∑ j : Fin 4, x t j / pmax ≤ hcR k (x t) :=
      Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_left ((hsimp t ht).1 j) (hypercycleEquil_pos hk j)
          (hp_max_ge j (Finset.mem_univ j))
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hxsum, one_mul] at hle
    simpa only [one_div] using hle
  have hRhi : hcR k (x t) ≤ 1 / pmin := by
    have hle : hcR k (x t) ≤ ∑ j : Fin 4, x t j / pmin :=
      Finset.sum_le_sum fun j _ =>
        div_le_div_of_nonneg_left ((hsimp t ht).1 j) hpmin (hp_min_le j (Finset.mem_univ j))
    simp only [div_eq_mul_inv, ← Finset.sum_mul, hxsum, one_mul] at hle
    simpa only [one_div] using hle
  have hRnn : 0 ≤ hcR k (x t) := (div_pos one_pos hpmax).le.trans hRlo
  have hy_le_one : ∀ i, 0 < hcY k (x t) i ∧ hcY k (x t) i ≤ 1 := fun i => by
    have hmem := hcY_mem hk (hxpos t ht)
    refine ⟨hcY_pos hk (hxpos t ht) i, ?_⟩
    rw [← hmem.2]
    exact Finset.single_le_sum (fun j _ => hmem.1 j) (Finset.mem_univ i)
  have hR'_bd : |hcR' k x t| ≤ hcC k / pmin ^ 2 + kmax / pmin := by
    set Ψt := ∑ j : Fin 4, hcY k (x t) j * hcY k (x t) (j - 1)
    have hΨ_nn : 0 ≤ Ψt := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hy_le_one j).1.le (hy_le_one (j - 1)).1.le
    have hΨ_le : Ψt ≤ 1 := by
      calc Ψt ≤ ∑ j : Fin 4, hcY k (x t) j * 1 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hy_le_one (j - 1)).2 (hy_le_one j).1.le
        _ = 1 := by simp only [mul_one]; exact (hcY_mem hk (hxpos t ht)).2
    have hΦ_nn : 0 ≤ x t ⬝ᵥ hypercycle k *ᵥ x t := by
      simp only [dotProduct, hypercycle_mulVec]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg ((hsimp t ht).1 j) (mul_nonneg (hk j).le ((hsimp t ht).1 (j - 1)))
    have hΦ_le : x t ⬝ᵥ hypercycle k *ᵥ x t ≤ kmax := by
      simp only [dotProduct, hypercycle_mulVec]
      calc ∑ j : Fin 4, x t j * (k j * x t (j - 1))
          ≤ ∑ j : Fin 4, x t j * kmax := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left ?_ ((hsimp t ht).1 j)
            have hxj : x t (j - 1) ≤ 1 := by
              rw [← hxsum]
              exact Finset.single_le_sum (fun i _ => (hsimp t ht).1 i) (Finset.mem_univ (j - 1))
            calc k j * x t (j - 1) ≤ k j * 1 := mul_le_mul_of_nonneg_left hxj (hk j).le
              _ = k j := mul_one _
              _ ≤ kmax := hk_max_ge j (Finset.mem_univ j)
        _ = kmax := by rw [← Finset.sum_mul, hxsum, one_mul]
    have h1 : 0 ≤ hcC k * hcR k (x t) ^ 2 * Ψt := by positivity
    have h2 : hcC k * hcR k (x t) ^ 2 * Ψt ≤ hcC k / pmin ^ 2 := by
      have hR2 : hcR k (x t) ^ 2 ≤ (1 / pmin) ^ 2 := pow_le_pow_left₀ hRnn hRhi 2
      calc hcC k * hcR k (x t) ^ 2 * Ψt ≤ hcC k * hcR k (x t) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hΨ_le (by positivity)
        _ = hcC k * hcR k (x t) ^ 2 := mul_one _
        _ ≤ hcC k * (1 / pmin) ^ 2 := mul_le_mul_of_nonneg_left hR2 hc.le
        _ = hcC k / pmin ^ 2 := by ring
    have h3 : 0 ≤ hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t) := mul_nonneg hRnn hΦ_nn
    have h4 : hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t) ≤ kmax / pmin := by
      calc hcR k (x t) * (x t ⬝ᵥ hypercycle k *ᵥ x t) ≤ (1 / pmin) * kmax :=
            mul_le_mul hRhi hΦ_le hΦ_nn (by positivity)
        _ = kmax / pmin := by ring
    rw [abs_le]
    dsimp only [hcR']
    constructor <;> linarith
  obtain ⟨hd1, ha1, hb1⟩ := hc_dab_bd hk (hxpos t ht)
  have hd2 : |hcD k x t ^ 2| ≤ 1 := by
    rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have hd3 : |hcD k x t ^ 3| ≤ 1 := by
    rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hd1 3
  have hab1 : |hcA k x t * hcB k x t| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (hcA k x t), abs_nonneg (hcB k x t)]
  have hmul_bd : ∀ u : ℝ, |u| ≤ 5 → |hcC k * hcR k (x t) * u| ≤ 5 * hcC k / pmin := by
    intro u hu
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le hRnn)]
    calc hcC k * hcR k (x t) * |u|
        ≤ hcC k * (1 / pmin) * 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRhi hc.le) hu (abs_nonneg _) (by positivity)
      _ = 5 * hcC k / pmin := by ring
  refine ⟨hRlo, hRhi, hR'_bd, ?_, ?_, ?_⟩
  · refine hmul_bd _ ?_
    have h1 := abs_add_le (-4 * hcA k x t * hcB k x t - hcD k x t / 4) (hcD k x t ^ 3 / 4)
    have h2 := abs_sub (-4 * hcA k x t * hcB k x t) (hcD k x t / 4)
    have h3 : |-4 * hcA k x t * hcB k x t| = 4 * |hcA k x t * hcB k x t| := by
      rw [show -4 * hcA k x t * hcB k x t = (-4) * (hcA k x t * hcB k x t) by ring, abs_mul]
      norm_num
    have h4 : |hcD k x t / 4| = |hcD k x t| / 4 := by rw [abs_div]; norm_num
    have h5 : |hcD k x t ^ 3 / 4| = |hcD k x t ^ 3| / 4 := by rw [abs_div]; norm_num
    linarith
  · refine hmul_bd _ ?_
    have h1 := abs_add_le (-hcB k x t / 4 - (hcA k x t + hcB k x t) * hcD k x t / 4)
      (hcA k x t * hcD k x t ^ 2 / 4)
    have h2 := abs_sub (-hcB k x t / 4) ((hcA k x t + hcB k x t) * hcD k x t / 4)
    have h3 : |-hcB k x t / 4| = |hcB k x t| / 4 := by rw [abs_div, abs_neg]; norm_num
    have h4 : |(hcA k x t + hcB k x t) * hcD k x t / 4| ≤ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      have hsum := abs_add_le (hcA k x t) (hcB k x t)
      nlinarith [abs_nonneg (hcA k x t + hcB k x t), abs_nonneg (hcD k x t)]
    have h5 : |hcA k x t * hcD k x t ^ 2 / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      nlinarith [abs_nonneg (hcA k x t), abs_nonneg (hcD k x t ^ 2)]
    linarith
  · refine hmul_bd _ ?_
    have h1 := abs_add_le (hcA k x t / 4 + (hcB k x t - hcA k x t) * hcD k x t / 4)
      (hcB k x t * hcD k x t ^ 2 / 4)
    have h2 := abs_add_le (hcA k x t / 4) ((hcB k x t - hcA k x t) * hcD k x t / 4)
    have h3 : |hcA k x t / 4| = |hcA k x t| / 4 := by rw [abs_div]; norm_num
    have h4 : |(hcB k x t - hcA k x t) * hcD k x t / 4| ≤ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      have hdiff := abs_sub (hcB k x t) (hcA k x t)
      nlinarith [abs_nonneg (hcB k x t - hcA k x t), abs_nonneg (hcD k x t)]
    have h5 : |hcB k x t * hcD k x t ^ 2 / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      nlinarith [abs_nonneg (hcB k x t), abs_nonneg (hcD k x t ^ 2)]
    linarith

private theorem hc_tendsto_div_cR {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) {x : ℝ → Fin 4 → ℝ}
    {pmax : ℝ} (hpmax : 0 < pmax) (hRlo : ∀ t, 0 ≤ t → 1 / pmax ≤ hcR k (x t))
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => g t / (hcC k * hcR k (x t))) atTop (𝓝 0) := by
  have hc : 0 < hcC k := hcC_pos hk
  refine squeeze_zero_norm' (a := fun t => (pmax / hcC k) * |g t|) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hcR_le : hcC k / pmax ≤ hcC k * hcR k (x t) := by
      calc hcC k / pmax = hcC k * (1 / pmax) := by ring
        _ ≤ hcC k * hcR k (x t) := mul_le_mul_of_nonneg_left (hRlo t ht) hc.le
    have hcR_pos : 0 < hcC k * hcR k (x t) := lt_of_lt_of_le (div_pos hc hpmax) hcR_le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hcR_pos, div_le_iff₀ hcR_pos]
    calc |g t| = (pmax / hcC k) * (hcC k / pmax) * |g t| := by field_simp [hc.ne', hpmax.ne']
      _ ≤ (pmax / hcC k) * (hcC k * hcR k (x t)) * |g t| := by
        have : (pmax / hcC k) * (hcC k / pmax) ≤ (pmax / hcC k) * (hcC k * hcR k (x t)) :=
          mul_le_mul_of_nonneg_left hcR_le (by positivity)
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = (pmax / hcC k) * |g t| * (hcC k * hcR k (x t)) := by ring
  · simpa using (hg.abs.const_mul (pmax / hcC k))

private theorem hc_tendsto_d_and_ab {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ → Fin 4 → ℝ} (hx : IsReplicatorSolution (hypercycle k) x)
    (hsimp : ∀ t, 0 ≤ t → x t ∈ simplex (Fin 4))
    (hxpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i) :
    Tendsto (hcD k x) atTop (𝓝 0) ∧ Tendsto (fun t => hcA k x t * hcB k x t) atTop (𝓝 0) := by
  obtain ⟨pmin, pmax, kmax, hpmin, hpmax, hkmax, hbd⟩ := hc_uniform_bounds hk
  have hc : 0 < hcC k := hcC_pos hk
  set M1 := 5 * hcC k / pmin
  set MR := hcC k / pmin ^ 2 + kmax / pmin
  set M2 := 5 * hcC k * MR + 10 * (hcC k / pmin) * M1
  have hM1 : 0 < M1 := by positivity
  have hM2 : 0 < M2 := by positivity
  have hd_lim : Tendsto (hcD k x) atTop (𝓝 0) := by
    refine tendsto_zero_of_lyapunov_sq (W := fun t => hcW k (x t))
      (W' := fun t => -(hcC k * hcR k (x t) / 4 * hcD k x t ^ 2))
      (f := hcD k x) (f' := hcD' k x)
      (m := hcC k / (4 * pmax)) (M := M1) (by positivity) hM1 ?_ ?_ ?_
      (fun t ht => (hc_derivs_d_a_b hk hx hxpos ht).1)
      (fun t ht => (hbd x hsimp hxpos t ht).2.2.2.1)
    · intro t ht
      by_cases heq : x t = hypercycleEquil k
      · rw [heq, hcW_self hk]
      · exact (hcW_pos hk (hsimp t ht) (hxpos t ht) heq).le
    · intro t ht
      exact (hc_hasDerivAt_R_Y_W hk hx hxpos ht).2.2
    · intro t ht
      have hRlo := (hbd x hsimp hxpos t ht).1
      have hcoeff : hcC k / (4 * pmax) ≤ hcC k * hcR k (x t) / 4 := by
        calc hcC k / (4 * pmax) = hcC k * (1 / pmax) / 4 := by ring
          _ ≤ hcC k * hcR k (x t) / 4 := by gcongr
      nlinarith [sq_nonneg (hcD k x t)]
  let d'' : ℝ → ℝ := fun t =>
    (hcC k * hcR' k x t) * (-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4) +
      (hcC k * hcR k (x t)) *
        (-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) - hcD' k x t / 4 +
          3 * hcD k x t ^ 2 * hcD' k x t / 4)
  have hd'_deriv : ∀ t, 0 ≤ t → HasDerivAt (hcD' k x) (d'' t) t := by
    intro t ht
    obtain ⟨hd, ha, hb⟩ := hc_derivs_d_a_b hk hx hxpos ht
    have h1 : HasDerivAt (fun s => hcC k * hcR k (x s)) (hcC k * hcR' k x t) t :=
      (hc_hasDerivAt_R_Y_W hk hx hxpos ht).1.const_mul (hcC k)
    have h2a := (ha.const_mul (-4 : ℝ)).fun_mul hb
    have h2b := hd.div_const 4
    have h2c : HasDerivAt (fun s => hcD k x s ^ 3 / 4) (3 * hcD k x t ^ 2 * hcD' k x t / 4) t := by
      have h3 := (hd.fun_pow 3).div_const 4
      have hval : (↑(3 : ℕ) : ℝ) * hcD k x t ^ (3 - 1) * hcD' k x t / 4 =
          3 * hcD k x t ^ 2 * hcD' k x t / 4 := by
        push_cast; norm_num
      rw [← hval]
      exact h3
    have hprod := h1.fun_mul ((h2a.fun_sub h2b).fun_add h2c)
    have hval : (hcC k * hcR' k x t) *
          (-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4) +
        (hcC k * hcR k (x t)) *
          ((-4 * hcA' k x t * hcB k x t + -4 * hcA k x t * hcB' k x t) - hcD' k x t / 4 +
            3 * hcD k x t ^ 2 * hcD' k x t / 4) = d'' t := by
      dsimp only [d'']
      ring
    rw [← hval]
    exact hprod
  have hd''_bd : ∀ t, 0 ≤ t → |d'' t| ≤ M2 := by
    intro t ht
    obtain ⟨hd1, ha1, hb1⟩ := hc_dab_bd hk (hxpos t ht)
    obtain ⟨hRlo, hRhi, hR'b, hd'b, ha'b, hb'b⟩ := hbd x hsimp hxpos t ht
    have hRnn : 0 ≤ hcR k (x t) := (div_pos one_pos hpmax).le.trans hRlo
    have hpoly1 : |-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4| ≤ 5 := by
      have hab : |hcA k x t * hcB k x t| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (hcA k x t), abs_nonneg (hcB k x t)]
      have hd3 : |hcD k x t ^ 3| ≤ 1 := by
        rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hd1 3
      have h1 := abs_add_le (-4 * hcA k x t * hcB k x t - hcD k x t / 4) (hcD k x t ^ 3 / 4)
      have h2 := abs_sub (-4 * hcA k x t * hcB k x t) (hcD k x t / 4)
      have h3 : |-4 * hcA k x t * hcB k x t| = 4 * |hcA k x t * hcB k x t| := by
        rw [show -4 * hcA k x t * hcB k x t = (-4) * (hcA k x t * hcB k x t) by ring, abs_mul]
        norm_num
      have h4 : |hcD k x t / 4| = |hcD k x t| / 4 := by rw [abs_div]; norm_num
      have h5 : |hcD k x t ^ 3 / 4| = |hcD k x t ^ 3| / 4 := by rw [abs_div]; norm_num
      linarith
    have hpoly2 : |-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) - hcD' k x t / 4 +
        3 * hcD k x t ^ 2 * hcD' k x t / 4| ≤ 10 * M1 := by
      have h1 := abs_add_le (-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) -
          hcD' k x t / 4) (3 * hcD k x t ^ 2 * hcD' k x t / 4)
      have h2 := abs_sub (-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t)) (hcD' k x t / 4)
      have h3 : |-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t)| ≤ 8 * M1 := by
        rw [abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
        have hs := abs_add_le (hcA' k x t * hcB k x t) (hcA k x t * hcB' k x t)
        have hm1 : |hcA' k x t * hcB k x t| ≤ M1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (hcA' k x t), abs_nonneg (hcB k x t)]
        have hm2 : |hcA k x t * hcB' k x t| ≤ M1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (hcA k x t), abs_nonneg (hcB' k x t)]
        linarith
      have h4 : |hcD' k x t / 4| ≤ M1 / 4 := by rw [abs_div]; norm_num; linarith
      have h5 : |3 * hcD k x t ^ 2 * hcD' k x t / 4| ≤ 3 * M1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          show 3 * hcD k x t ^ 2 * hcD' k x t = 3 * (hcD k x t ^ 2 * hcD' k x t) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_pow]
        have hd2 : |hcD k x t| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd1 2
        nlinarith [sq_nonneg |hcD k x t|, abs_nonneg (hcD' k x t)]
      linarith
    have hsum := abs_add_le ((hcC k * hcR' k x t) *
        (-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4))
      ((hcC k * hcR k (x t)) * (-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) -
        hcD' k x t / 4 + 3 * hcD k x t ^ 2 * hcD' k x t / 4))
    have hterm1 : |(hcC k * hcR' k x t) *
        (-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4)| ≤ 5 * hcC k * MR := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
      calc hcC k * |hcR' k x t| *
            |-4 * hcA k x t * hcB k x t - hcD k x t / 4 + hcD k x t ^ 3 / 4|
          ≤ hcC k * MR * 5 := mul_le_mul (mul_le_mul_of_nonneg_left hR'b hc.le) hpoly1
            (abs_nonneg _) (by positivity)
        _ = 5 * hcC k * MR := by ring
    have hterm2 : |(hcC k * hcR k (x t)) *
        (-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) - hcD' k x t / 4 +
          3 * hcD k x t ^ 2 * hcD' k x t / 4)| ≤ 10 * (hcC k / pmin) * M1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le hRnn)]
      calc hcC k * hcR k (x t) *
            |-4 * (hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) - hcD' k x t / 4 +
              3 * hcD k x t ^ 2 * hcD' k x t / 4|
          ≤ hcC k * (1 / pmin) * (10 * M1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRhi hc.le) hpoly2 (abs_nonneg _) (by positivity)
        _ = 10 * (hcC k / pmin) * M1 := by ring
    dsimp only [d'', M2] at hsum ⊢
    linarith
  have hd'_lim : Tendsto (hcD' k x) atTop (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_zero hM2 hd_lim
      (fun t ht => (hc_derivs_d_a_b hk hx hxpos ht).1) hd'_deriv hd''_bd
  have hq_lim := hc_tendsto_div_cR hk hpmax (fun t ht => (hbd x hsimp hxpos t ht).1) hd'_lim
  have heq_ev : (fun t => hcA k x t * hcB k x t) =ᶠ[atTop]
      fun t => (-(hcD' k x t / (hcC k * hcR k (x t))) - hcD k x t / 4 + hcD k x t ^ 3 / 4) / 4 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hcR_ne : hcC k * hcR k (x t) ≠ 0 :=
      (mul_pos hc ((div_pos one_pos hpmax).trans_le (hbd x hsimp hxpos t ht).1)).ne'
    dsimp only [hcD']
    rw [mul_div_cancel_left₀ _ hcR_ne]
    ring
  have hlim_rhs : Tendsto (fun t =>
      (-(hcD' k x t / (hcC k * hcR k (x t))) - hcD k x t / 4 + hcD k x t ^ 3 / 4) / 4)
      atTop (𝓝 0) := by
    have h := ((hq_lim.neg.sub (hd_lim.div_const 4)).add ((hd_lim.pow 3).div_const 4)).div_const 4
    simpa using h
  exact ⟨hd_lim, hlim_rhs.congr' heq_ev.symm⟩

private theorem hc_ab''_poly_bounds {a b d a' b' d' M1 : ℝ}
    (ha1 : |a| ≤ 1) (hb1 : |b| ≤ 1) (hd1 : |d| ≤ 1)
    (ha'b : |a'| ≤ M1) (hb'b : |b'| ≤ M1) (hd'b : |d'| ≤ M1) :
    |(a ^ 2 - b ^ 2) / 4 - (a ^ 2 + b ^ 2) * d / 4 + a * b * d ^ 2 / 2| ≤ 2 ∧
    |(2 * a * a' - 2 * b * b') / 4 -
      ((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4 +
      ((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2| ≤ 6 * M1 := by
  have ha2 : |a ^ 2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) ha1 2
  have hb2 : |b ^ 2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hb1 2
  have hd2 : |d ^ 2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have hab1 : |a * b| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  constructor
  · have h1 := abs_add_le ((a ^ 2 - b ^ 2) / 4 - (a ^ 2 + b ^ 2) * d / 4) (a * b * d ^ 2 / 2)
    have h2 := abs_sub ((a ^ 2 - b ^ 2) / 4) ((a ^ 2 + b ^ 2) * d / 4)
    have h3 : |(a ^ 2 - b ^ 2) / 4| ≤ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_sub (a ^ 2) (b ^ 2)]
    have h4 : |(a ^ 2 + b ^ 2) * d / 4| ≤ 2 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      have := abs_add_le (a ^ 2) (b ^ 2)
      nlinarith [abs_nonneg (a ^ 2 + b ^ 2), abs_nonneg d]
    have h5 : |a * b * d ^ 2 / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      nlinarith [abs_nonneg (a * b), abs_nonneg (d ^ 2)]
    linarith
  · have haa' : |2 * a * a'| ≤ 2 * M1 := by
      rw [show 2 * a * a' = 2 * (a * a') by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg a']
    have hbb' : |2 * b * b'| ≤ 2 * M1 := by
      rw [show 2 * b * b' = 2 * (b * b') by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      nlinarith [abs_nonneg b, abs_nonneg b']
    have h1 := abs_add_le ((2 * a * a' - 2 * b * b') / 4 -
        ((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4)
      (((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2)
    have h2 := abs_sub ((2 * a * a' - 2 * b * b') / 4)
      (((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4)
    have h3 : |(2 * a * a' - 2 * b * b') / 4| ≤ M1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_sub (2 * a * a') (2 * b * b')]
    have h4 : |((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4| ≤ 3 * M1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hs := abs_add_le ((2 * a * a' + 2 * b * b') * d) ((a ^ 2 + b ^ 2) * d')
      have hp1 : |(2 * a * a' + 2 * b * b') * d| ≤ 4 * M1 := by
        rw [abs_mul]
        have := abs_add_le (2 * a * a') (2 * b * b')
        nlinarith [abs_nonneg (2 * a * a' + 2 * b * b'), abs_nonneg d]
      have hp2 : |(a ^ 2 + b ^ 2) * d'| ≤ 2 * M1 := by
        rw [abs_mul]
        have := abs_add_le (a ^ 2) (b ^ 2)
        nlinarith [abs_nonneg (a ^ 2 + b ^ 2), abs_nonneg d']
      linarith
    have h5 : |((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2| ≤ 2 * M1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs := abs_add_le ((a' * b + a * b') * d ^ 2) (a * b * (2 * d * d'))
      have hp1 : |(a' * b + a * b') * d ^ 2| ≤ 2 * M1 := by
        rw [abs_mul]
        have hadd := abs_add_le (a' * b) (a * b')
        have hm1 : |a' * b| ≤ M1 := by rw [abs_mul]; nlinarith [abs_nonneg a', abs_nonneg b]
        have hm2 : |a * b'| ≤ M1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b']
        nlinarith [abs_nonneg (a' * b + a * b'), abs_nonneg (d ^ 2)]
      have hp2 : |a * b * (2 * d * d')| ≤ 2 * M1 := by
        rw [abs_mul (a * b), show 2 * d * d' = 2 * (d * d') by ring, abs_mul (2 : ℝ),
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul d d']
        have hdd' : |d| * |d'| ≤ M1 := by nlinarith [abs_nonneg d, abs_nonneg d']
        nlinarith [abs_nonneg (a * b), mul_nonneg (abs_nonneg d) (abs_nonneg d')]
      linarith
    linarith [abs_nonneg a']

private theorem hc_tendsto_a2_sub_b2 {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ → Fin 4 → ℝ} (hx : IsReplicatorSolution (hypercycle k) x)
    (hsimp : ∀ t, 0 ≤ t → x t ∈ simplex (Fin 4))
    (hxpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i)
    (hd_lim : Tendsto (hcD k x) atTop (𝓝 0))
    (hab_lim : Tendsto (fun t => hcA k x t * hcB k x t) atTop (𝓝 0)) :
    Tendsto (fun t => hcA k x t ^ 2 - hcB k x t ^ 2) atTop (𝓝 0) := by
  obtain ⟨pmin, pmax, kmax, hpmin, hpmax, hkmax, hbd⟩ := hc_uniform_bounds hk
  have hc : 0 < hcC k := hcC_pos hk
  set M1 := 5 * hcC k / pmin
  set MR := hcC k / pmin ^ 2 + kmax / pmin
  set M3 := 2 * hcC k * MR + 6 * (hcC k / pmin) * M1
  have hM3 : 0 < M3 := by positivity
  let ab' : ℝ → ℝ := fun t => hcC k * hcR k (x t) *
    ((hcA k x t ^ 2 - hcB k x t ^ 2) / 4 - (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD k x t / 4 +
      hcA k x t * hcB k x t * hcD k x t ^ 2 / 2)
  have hab_deriv : ∀ t, 0 ≤ t → HasDerivAt (fun s => hcA k x s * hcB k x s) (ab' t) t := by
    intro t ht
    obtain ⟨_, ha, hb⟩ := hc_derivs_d_a_b hk hx hxpos ht
    have hmul := ha.fun_mul hb
    have hval : hcA' k x t * hcB k x t + hcA k x t * hcB' k x t = ab' t := by
      dsimp only [ab', hcA', hcB']
      ring
    rw [← hval]
    exact hmul
  let ab'' : ℝ → ℝ := fun t =>
    (hcC k * hcR' k x t) * ((hcA k x t ^ 2 - hcB k x t ^ 2) / 4 -
        (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD k x t / 4 +
        hcA k x t * hcB k x t * hcD k x t ^ 2 / 2) +
      (hcC k * hcR k (x t)) * ((2 * hcA k x t * hcA' k x t - 2 * hcB k x t * hcB' k x t) / 4 -
        ((2 * hcA k x t * hcA' k x t + 2 * hcB k x t * hcB' k x t) * hcD k x t +
          (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD' k x t) / 4 +
        ((hcA' k x t * hcB k x t + hcA k x t * hcB' k x t) * hcD k x t ^ 2 +
          hcA k x t * hcB k x t * (2 * hcD k x t * hcD' k x t)) / 2)
  have hab'_deriv : ∀ t, 0 ≤ t → HasDerivAt ab' (ab'' t) t := by
    intro t ht
    obtain ⟨hd, ha, hb⟩ := hc_derivs_d_a_b hk hx hxpos ht
    have h1 : HasDerivAt (fun s => hcC k * hcR k (x s)) (hcC k * hcR' k x t) t :=
      (hc_hasDerivAt_R_Y_W hk hx hxpos ht).1.const_mul (hcC k)
    have ha2 : HasDerivAt (fun s => hcA k x s ^ 2) (2 * hcA k x t * hcA' k x t) t := by
      have h := ha.fun_pow 2
      have hval : (↑(2 : ℕ) : ℝ) * hcA k x t ^ (2 - 1) * hcA' k x t =
          2 * hcA k x t * hcA' k x t := by push_cast; ring
      rw [← hval]; exact h
    have hb2 : HasDerivAt (fun s => hcB k x s ^ 2) (2 * hcB k x t * hcB' k x t) t := by
      have h := hb.fun_pow 2
      have hval : (↑(2 : ℕ) : ℝ) * hcB k x t ^ (2 - 1) * hcB' k x t =
          2 * hcB k x t * hcB' k x t := by push_cast; ring
      rw [← hval]; exact h
    have hd2 : HasDerivAt (fun s => hcD k x s ^ 2) (2 * hcD k x t * hcD' k x t) t := by
      have h := hd.fun_pow 2
      have hval : (↑(2 : ℕ) : ℝ) * hcD k x t ^ (2 - 1) * hcD' k x t =
          2 * hcD k x t * hcD' k x t := by push_cast; ring
      rw [← hval]; exact h
    have h2a := (ha2.fun_sub hb2).div_const 4
    have h2b := ((ha2.fun_add hb2).fun_mul hd).div_const 4
    have h2c := ((ha.fun_mul hb).fun_mul hd2).div_const 2
    exact h1.fun_mul ((h2a.fun_sub h2b).fun_add h2c)
  have hab''_bd : ∀ t, 0 ≤ t → |ab'' t| ≤ M3 := by
    intro t ht
    obtain ⟨hd1, ha1, hb1⟩ := hc_dab_bd hk (hxpos t ht)
    obtain ⟨hRlo, hRhi, hR'b, hd'b, ha'b, hb'b⟩ := hbd x hsimp hxpos t ht
    have hRnn : 0 ≤ hcR k (x t) := (div_pos one_pos hpmax).le.trans hRlo
    obtain ⟨hpoly1, hpoly2⟩ := hc_ab''_poly_bounds ha1 hb1 hd1 ha'b hb'b hd'b
    set a := hcA k x t
    set b := hcB k x t
    set d := hcD k x t
    set a' := hcA' k x t
    set b' := hcB' k x t
    set d' := hcD' k x t
    have hsum := abs_add_le
      ((hcC k * hcR' k x t) * ((a ^ 2 - b ^ 2) / 4 - (a ^ 2 + b ^ 2) * d / 4 + a * b * d ^ 2 / 2))
      ((hcC k * hcR k (x t)) * ((2 * a * a' - 2 * b * b') / 4 -
        ((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4 +
        ((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2))
    have hterm1 : |(hcC k * hcR' k x t) * ((a ^ 2 - b ^ 2) / 4 -
        (a ^ 2 + b ^ 2) * d / 4 + a * b * d ^ 2 / 2)| ≤ 2 * hcC k * MR := by
      rw [abs_mul, abs_mul, abs_of_pos hc]
      calc hcC k * |hcR' k x t| * |(a ^ 2 - b ^ 2) / 4 - (a ^ 2 + b ^ 2) * d / 4 +
            a * b * d ^ 2 / 2|
          ≤ hcC k * MR * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hR'b hc.le) hpoly1
            (abs_nonneg _) (by positivity)
        _ = 2 * hcC k * MR := by ring
    have hterm2 : |(hcC k * hcR k (x t)) * ((2 * a * a' - 2 * b * b') / 4 -
        ((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4 +
        ((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2)| ≤
        6 * (hcC k / pmin) * M1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le hRnn)]
      calc hcC k * hcR k (x t) * |(2 * a * a' - 2 * b * b') / 4 -
            ((2 * a * a' + 2 * b * b') * d + (a ^ 2 + b ^ 2) * d') / 4 +
            ((a' * b + a * b') * d ^ 2 + a * b * (2 * d * d')) / 2|
          ≤ hcC k * (1 / pmin) * (6 * M1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRhi hc.le) hpoly2 (abs_nonneg _) (by positivity)
        _ = 6 * (hcC k / pmin) * M1 := by ring
    dsimp only [ab'', M3] at hsum ⊢
    linarith
  have hab'_lim : Tendsto ab' atTop (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_zero hM3 hab_lim hab_deriv hab'_deriv hab''_bd
  have hq_lim := hc_tendsto_div_cR hk hpmax (fun t ht => (hbd x hsimp hxpos t ht).1) hab'_lim
  have herr_lim : Tendsto (fun t => (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD k x t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => 2 * |hcD k x t|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨_, ha1, hb1⟩ := hc_dab_bd hk (hxpos t ht)
      have ha2 : hcA k x t ^ 2 ≤ 1 := by
        rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) ha1 2
      have hb2 : hcB k x t ^ 2 ≤ 1 := by
        rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) hb1 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · simpa using (hd_lim.abs.const_mul 2)
  have heq_ev : (fun t => hcA k x t ^ 2 - hcB k x t ^ 2) =ᶠ[atTop]
      fun t => 4 * (ab' t / (hcC k * hcR k (x t))) +
        (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD k x t -
        2 * (hcA k x t * hcB k x t) * hcD k x t ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hcR_ne : hcC k * hcR k (x t) ≠ 0 :=
      (mul_pos hc ((div_pos one_pos hpmax).trans_le (hbd x hsimp hxpos t ht).1)).ne'
    dsimp only [ab']
    rw [mul_div_cancel_left₀ _ hcR_ne]
    ring
  have hlim_rhs : Tendsto (fun t => 4 * (ab' t / (hcC k * hcR k (x t))) +
      (hcA k x t ^ 2 + hcB k x t ^ 2) * hcD k x t -
      2 * (hcA k x t * hcB k x t) * hcD k x t ^ 2) atTop (𝓝 0) := by
    have h := ((hq_lim.const_mul 4).add herr_lim).sub
      ((hab_lim.const_mul 2).mul (hd_lim.pow 2))
    simpa using h
  exact hlim_rhs.congr' heq_ev.symm

private theorem hc_tendsto_equil {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i)
    {x : ℝ → Fin 4 → ℝ} (hx : IsReplicatorSolution (hypercycle k) x)
    (hsimp : ∀ t, 0 ≤ t → x t ∈ simplex (Fin 4))
    (hxpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i) :
    Tendsto x atTop (𝓝 (hypercycleEquil k)) := by
  obtain ⟨hd_lim, hab_lim⟩ := hc_tendsto_d_and_ab hk hx hsimp hxpos
  have ha2_sub_b2_lim := hc_tendsto_a2_sub_b2 hk hx hsimp hxpos hd_lim hab_lim
  have ha4_lim : Tendsto (fun t => (hcA k x t ^ 2 + hcB k x t ^ 2) ^ 2) atTop (𝓝 0) := by
    have h := (ha2_sub_b2_lim.pow 2).add ((hab_lim.pow 2).const_mul 4)
    have heq : (fun t => (hcA k x t ^ 2 + hcB k x t ^ 2) ^ 2) =
        fun t => (hcA k x t ^ 2 - hcB k x t ^ 2) ^ 2 + 4 * (hcA k x t * hcB k x t) ^ 2 := by
      funext t; ring
    rw [heq]
    simpa using h
  have hcomp_lim : ∀ (u v : ℝ → ℝ),
      Tendsto (fun t => (u t ^ 2 + v t ^ 2) ^ 2) atTop (𝓝 0) → Tendsto u atTop (𝓝 0) := by
    intro u v huv
    rw [Metric.tendsto_atTop] at huv ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := huv (ε ^ 4) (by positivity)
    refine ⟨T, fun t ht => ?_⟩
    have h4 : (u t ^ 2 + v t ^ 2) ^ 2 < ε ^ 4 := by
      have h := hT t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
      exact h
    rw [Real.dist_eq, sub_zero]
    by_contra hge
    push Not at hge
    have hpow : ε ^ 4 ≤ |u t| ^ 4 := pow_le_pow_left₀ hε.le hge 4
    have hsq : |u t| ^ 4 = (u t ^ 2) ^ 2 := by rw [← sq_abs (u t)]; ring
    have hle : (u t ^ 2) ^ 2 ≤ (u t ^ 2 + v t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg (v t)]) 2
    linarith
  have ha_lim : Tendsto (hcA k x) atTop (𝓝 0) := hcomp_lim _ _ ha4_lim
  have hb_lim : Tendsto (hcB k x) atTop (𝓝 0) := by
    refine hcomp_lim (hcB k x) (hcA k x) ?_
    simpa only [add_comm] using ha4_lim
  have hy_lim : ∀ i : Fin 4, Tendsto (fun t => hcY k (x t) i) atTop (𝓝 (1 / 4 : ℝ)) := by
    intro i
    fin_cases i
    · have hev : (fun t => hcY k (x t) 0) =ᶠ[atTop] fun t => 1 / 4 + hcD k x t / 4 + hcA k x t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hc_coords hk (hxpos t ht)).1
      have hlim : Tendsto (fun t => 1 / 4 + hcD k x t / 4 + hcA k x t) atTop (𝓝 (1 / 4 : ℝ)) := by
        simpa using (tendsto_const_nhds.add (hd_lim.div_const 4)).add ha_lim
      exact hlim.congr' hev.symm
    · have hev : (fun t => hcY k (x t) 1) =ᶠ[atTop] fun t => 1 / 4 - hcD k x t / 4 + hcB k x t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hc_coords hk (hxpos t ht)).2.2.1
      have hlim : Tendsto (fun t => 1 / 4 - hcD k x t / 4 + hcB k x t) atTop (𝓝 (1 / 4 : ℝ)) := by
        simpa using (tendsto_const_nhds.sub (hd_lim.div_const 4)).add hb_lim
      exact hlim.congr' hev.symm
    · have hev : (fun t => hcY k (x t) 2) =ᶠ[atTop] fun t => 1 / 4 + hcD k x t / 4 - hcA k x t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hc_coords hk (hxpos t ht)).2.1
      have hlim : Tendsto (fun t => 1 / 4 + hcD k x t / 4 - hcA k x t) atTop (𝓝 (1 / 4 : ℝ)) := by
        simpa using (tendsto_const_nhds.add (hd_lim.div_const 4)).sub ha_lim
      exact hlim.congr' hev.symm
    · have hev : (fun t => hcY k (x t) 3) =ᶠ[atTop] fun t => 1 / 4 - hcD k x t / 4 - hcB k x t := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (hc_coords hk (hxpos t ht)).2.2.2
      have hlim : Tendsto (fun t => 1 / 4 - hcD k x t / 4 - hcB k x t) atTop (𝓝 (1 / 4 : ℝ)) := by
        simpa using (tendsto_const_nhds.sub (hd_lim.div_const 4)).sub hb_lim
      exact hlim.congr' hev.symm
  rw [tendsto_pi_nhds]
  intro i
  have hden_lim : Tendsto (fun t => ∑ j : Fin 4, hypercycleEquil k j * hcY k (x t) j)
      atTop (𝓝 (1 / 4 : ℝ)) := by
    have h0 := (hy_lim 0).const_mul (hypercycleEquil k 0)
    have h1 := (hy_lim 1).const_mul (hypercycleEquil k 1)
    have h2 := (hy_lim 2).const_mul (hypercycleEquil k 2)
    have h3 := (hy_lim 3).const_mul (hypercycleEquil k 3)
    have hsum := ((h0.add h1).add h2).add h3
    have hval : hypercycleEquil k 0 * (1 / 4 : ℝ) + hypercycleEquil k 1 * (1 / 4 : ℝ) +
        hypercycleEquil k 2 * (1 / 4 : ℝ) + hypercycleEquil k 3 * (1 / 4 : ℝ) = 1 / 4 := by
      have hp := hypercycleEquil_sum hk
      simp only [Fin.sum_univ_four] at hp
      linarith
    rw [hval] at hsum
    exact hsum.congr fun t => by simp only [Fin.sum_univ_four]
  have hnum_lim : Tendsto (fun t => hypercycleEquil k i * hcY k (x t) i)
      atTop (𝓝 (hypercycleEquil k i * (1 / 4 : ℝ))) :=
    (hy_lim i).const_mul (hypercycleEquil k i)
  have hdiv_lim : Tendsto (fun t =>
      (hypercycleEquil k i * hcY k (x t) i) / ∑ j : Fin 4, hypercycleEquil k j * hcY k (x t) j)
      atTop (𝓝 (hypercycleEquil k i)) := by
    have h := hnum_lim.div hden_lim (by norm_num : (1 / 4 : ℝ) ≠ 0)
    rw [mul_div_cancel_right₀ _ (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h
    exact h.congr fun _ => rfl
  have hx_eq : (fun t => x t i) =ᶠ[atTop]
      fun t => (hypercycleEquil k i * hcY k (x t) i) /
        ∑ j : Fin 4, hypercycleEquil k j * hcY k (x t) j := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hRne : hcR k (x t) ≠ 0 := (hcR_pos hk (hxpos t ht)).ne'
    have hpy : ∀ j : Fin 4, hypercycleEquil k j * hcY k (x t) j = x t j / hcR k (x t) := fun j => by
      dsimp only [hcY]
      field_simp [(hypercycleEquil_pos hk j).ne', hRne]
    rw [Finset.sum_congr rfl fun j _ => hpy j]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, (hsimp t ht).2, one_mul, hpy i]
    field_simp [hRne]
  exact hdiv_lim.congr' hx_eq.symm

private theorem hypercycle_equil_isAsymptoticallyStable {k : Fin 4 → ℝ} (hk : ∀ i, 0 < k i) :
    IsAsymptoticallyStable (hypercycle k) (hypercycleEquil k) := by
  refine ⟨hypercycleEquil_mem hk, fun x₀ hx₀ => ?_, hypercycle_lyapunovStable hk, ?_⟩
  · obtain ⟨x, hx0, hsol⟩ := exists_isSolution_mulVec (hypercycle k) hx₀
    exact ⟨x, hx0, isReplicatorSolution_iff_isSolution_mulVec.mpr hsol⟩
  · obtain ⟨r₀, hr₀, hr₀p⟩ := exists_support_radius (hypercycleEquil_mem hk)
    refine ⟨r₀, hr₀, fun x hx hx0 hd => ?_⟩
    have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
    have hf := continuous_mulVec_fitness (hypercycle k)
    exact hc_tendsto_equil hk hx (fun t ht => hsol.mem_simplex hf hx0.1 hx0.2 ht)
      (fun t ht i => hsol.pos_of_pos hf (hr₀p (x 0) hd i (hypercycleEquil_pos hk i)) ht)

/-- **The converse fails** (Hofbauer, Schuster and Sigmund 1979, hypercycle example). For every
`k` with `k i > 0` for all `i`, the four-member hypercycle has a rest point `p` with `p i > 0`
for all `i` and `∑ p = 1` that is asymptotically stable for the replicator dynamics but is not
an ESS.

Source: Hofbauer, Schuster and Sigmund (1979), p. 611. -/
public theorem hypercycle_not_isESS (k : Fin 4 → ℝ) (hk : ∀ i, 0 < k i) :
    ∃ p : Fin 4 → ℝ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ replicatorField (hypercycle k) p = 0 ∧
      IsAsymptoticallyStable (hypercycle k) p ∧ ¬ IsESS (hypercycle k) p := by
  refine ⟨hypercycleEquil k, hypercycleEquil_pos hk, hypercycleEquil_sum hk, ?_,
    hypercycle_equil_isAsymptoticallyStable hk, hypercycle_not_isESS_at_equil hk⟩
  funext i
  rw [replicatorField_apply, Pi.zero_apply, hypercycleEquil_mulVec hk]
  have hdot : hypercycleEquil k ⬝ᵥ hypercycle k *ᵥ hypercycleEquil k =
      (∑ j : Fin 4, (k j)⁻¹)⁻¹ := by
    simp only [dotProduct, hypercycleEquil_mulVec hk, ← Finset.sum_mul, hypercycleEquil_sum hk,
      one_mul]
  rw [hdot, sub_self, mul_zero]

end Domains.Biology.Ecology.BoundaryESSStability
