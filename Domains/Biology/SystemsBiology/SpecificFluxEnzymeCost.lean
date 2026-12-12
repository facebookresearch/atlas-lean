/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ElementaryModes
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Bounds.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Specific flux and enzyme cost

Fix the external concentrations, and let `X` index the allowed internal concentration profiles.
At `x : X`, enzyme amounts `e` produce flux `e * f x` (pointwise multiplication). The steady
flux space is the kernel of the stoichiometric matrix; taking a line instead restricts the
problem to a single flux direction. These results concern attained optima, and do not assert
that arbitrary rate laws attain one. They allow reverse reactions and idle enzymes at equilibrium.
-/

@[expose] public section

namespace MetabolicNetwork.SpecificFlux

open Matrix

variable {R X : Type*} [Fintype R]

/-- A flux `v` is compatible with rates `k` if each used reaction has a nonzero rate and
strictly positive enzyme demand `vⱼ/kⱼ`. Unused reactions impose no condition on their rate.
Sources: Planqué et al., “Maintaining maximal metabolic flux by gene expression control”,
https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (6)–(7); support condition made explicit. -/
def Compatible (k v : R → ℝ) : Prop :=
  ∀ j, v j ≠ 0 → k j ≠ 0 ∧ 0 < v j / k j

/-- For a finite reaction set, the enzyme cost of `v` at rates `k` is `∑ j, vⱼ/kⱼ`.
On compatible profiles this sums the demands on used reactions: zero flux contributes zero,
including at zero rate. The cost is not a feasibility test.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (7)–(9). -/
noncomputable def enzymeCost (k v : R → ℝ) : ℝ := ∑ j, v j / k j

omit [Fintype R] in
private theorem compatible_realizes {k v : R → ℝ} (h : Compatible k v) :
    0 ≤ v / k ∧ (v / k) * k = v := by
  constructor
  · intro j
    by_cases hj : v j = 0
    · simp [Pi.div_apply, hj]
    · exact (h j hj).2.le
  · funext j
    by_cases hj : v j = 0
    · simp [Pi.div_apply, hj]
    · exact div_mul_cancel₀ _ (h j hj).1

omit [Fintype R] in
private theorem realized_compatible {k e : R → ℝ} (he : 0 ≤ e) : Compatible k (e * k) := by
  intro j h
  change e j * k j ≠ 0 at h
  obtain ⟨he', hk⟩ := mul_ne_zero_iff.mp h
  exact ⟨hk, by simpa [Pi.mul_apply, hk] using lt_of_le_of_ne (he j) (Ne.symm he')⟩

private theorem cost_le_total {k e : R → ℝ} (he : 0 ≤ e) :
    enzymeCost k (e * k) ≤ ∑ j, e j := by
  apply Finset.sum_le_sum
  intro j _
  by_cases h : k j = 0
  · simpa [Pi.mul_apply, h] using he j
  · simp [Pi.mul_apply, h]

/-- For finitely many reactions, if `v` is compatible with `k` (nonzero rate and positive
quotient on every used reaction), the least total of any nonnegative enzyme allocation
realizing `v` is `∑ j, vⱼ/kⱼ`. In particular it is attained even when some unused rates vanish.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (6)–(7), (10);
the minimum on the fiber, including zero rates, is derived here. -/
theorem isLeast_realizing_total {k v : R → ℝ} (h : Compatible k v) :
    IsLeast {c : ℝ | ∃ e : R → ℝ, 0 ≤ e ∧ e * k = v ∧ ∑ j, e j = c} (enzymeCost k v) := by
  obtain ⟨hn, hv⟩ := compatible_realizes h
  refine ⟨⟨v / k, hn, hv, rfl⟩, ?_⟩
  rintro c ⟨e, he, rfl, rfl⟩
  exact cost_le_total he

/-- With finitely many reactions, output index `r`, allowed flux space `K`, and rate laws `f`
at fixed external concentrations, the achievable specific fluxes at enzyme budget `B` are
`(e*f(x))ᵣ/B` for all internal profiles `x` and nonnegative allocations `e` summing to `B`
with `e*f(x) ∈ K` and `B > 0`. The feasible set is empty for a nonpositive budget.
For mass balance take `K = ker N`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (4). -/
def specificFluxes (K : Submodule ℝ (R → ℝ)) (r : R) (f : X → R → ℝ) (B : ℝ) : Set ℝ :=
  {q | 0 < B ∧ ∃ x e, 0 ≤ e ∧ ∑ j, e j = B ∧ e * f x ∈ K ∧ (e * f x) r / B = q}

/-- With finitely many reactions, output `r`, flux space `K`, and rates `f` at fixed external
concentrations, these are the totals `∑ j, eⱼ` for internal states `x` and nonnegative `e`
with `e*f(x) ∈ K` and `(e*f(x))ᵣ = 1`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (6). -/
def unitEnzymeCosts (K : Submodule ℝ (R → ℝ)) (r : R) (f : X → R → ℝ) : Set ℝ :=
  {c | ∃ x e, 0 ≤ e ∧ e * f x ∈ K ∧ (e * f x) r = 1 ∧ ∑ j, e j = c}

/-- With finitely many reactions, output `r`, flux space `K`, and rates `f` at fixed external
concentrations, the reduced costs are `∑ j, vⱼ/fⱼ(x)` over internal states `x` and fluxes
`v ∈ K` with `vᵣ = 1`, nonzero rate and positive demand on every used reaction.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (7),
with the sign and zero-rate constraints inherited from Eq. (6). -/
def reducedCosts (K : Submodule ℝ (R → ℝ)) (r : R) (f : X → R → ℝ) : Set ℝ :=
  {c | ∃ x v, v ∈ K ∧ v r = 1 ∧ Compatible (f x) v ∧ enzymeCost (f x) v = c}

variable {K : Submodule ℝ (R → ℝ)} {r : R} {f : X → R → ℝ} {c q B : ℝ}

private theorem reduced_subset_unit : reducedCosts K r f ⊆ unitEnzymeCosts K r f := by
  rintro c ⟨x, v, hv, hr, hc, rfl⟩
  obtain ⟨hn, he⟩ := compatible_realizes hc
  exact ⟨x, v / f x, hn, by rwa [he], by rwa [he], rfl⟩

private theorem exists_reduced_le (h : c ∈ unitEnzymeCosts K r f) :
    ∃ b ∈ reducedCosts K r f, b ≤ c := by
  obtain ⟨x, e, he, hv, hr, rfl⟩ := h
  exact ⟨_, ⟨x, e * f x, hv, hr, realized_compatible he, rfl⟩, cost_le_total he⟩

/-- For finite reactions, any internal state space, rates at fixed external concentrations,
output `r`, and flux space `K`, a value `c` is a minimum total enzyme for unit output exactly
when it is a minimum of the compatible sum of quotients over the normalized fluxes in `K`.
Neither minimum is assumed to exist; the feasible cost sets themselves need not be equal.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (6)–(7). -/
theorem isLeast_unitEnzymeCosts_iff :
    IsLeast (unitEnzymeCosts K r f) c ↔ IsLeast (reducedCosts K r f) c := by
  constructor
  · intro h
    obtain ⟨b, hb, hbc⟩ := exists_reduced_le h.1
    exact ⟨le_antisymm hbc (h.2 (reduced_subset_unit hb)) ▸ hb,
      fun _ hy => h.2 (reduced_subset_unit hy)⟩
  · intro h
    refine ⟨reduced_subset_unit h.1, fun _ hy => ?_⟩
    obtain ⟨b, hb, hby⟩ := exists_reduced_le hy
    exact (h.2 hb).trans hby

private theorem unitCost_pos (hc : c ∈ unitEnzymeCosts K r f) : 0 < c := by
  obtain ⟨x, e, he, _, hr, rfl⟩ := hc
  have hn : e r ≠ 0 := by
    intro hz
    simp [Pi.mul_apply, hz] at hr
  exact (lt_of_le_of_ne (he r) hn.symm).trans_le
    (Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ r))

private theorem specific_mem_iff_inv_mem (hB : 0 < B) (hq : 0 < q) :
    q ∈ specificFluxes K r f B ↔ q⁻¹ ∈ unitEnzymeCosts K r f := by
  constructor
  · rintro ⟨_, x, e, he, hsum, hv, hr⟩
    have hvr := (div_eq_iff hB.ne').mp hr
    let a := (q * B)⁻¹
    have ha : 0 ≤ a := (inv_pos.mpr (mul_pos hq hB)).le
    refine ⟨x, a • e, fun j => mul_nonneg ha (he j), ?_, ?_, ?_⟩
    · rw [smul_mul_assoc]; exact K.smul_mem a hv
    · rw [smul_mul_assoc, Pi.smul_apply, smul_eq_mul, hvr]
      exact inv_mul_cancel₀ (mul_ne_zero hq.ne' hB.ne')
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, a]
      field_simp
  · rintro ⟨x, e, he, hv, hr, hsum⟩
    let a := q * B
    refine ⟨hB, x, a • e, fun j => mul_nonneg (mul_pos hq hB).le (he j), ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, a]
      field_simp
    · rw [smul_mul_assoc]; exact K.smul_mem a hv
    · rw [smul_mul_assoc, Pi.smul_apply, smul_eq_mul, hr, mul_one]
      exact mul_div_cancel_right₀ _ hB.ne'

/-- **Specific flux maximization as enzyme cost minimization over metabolites.** For finitely
many reactions, fixed external conditions, arbitrary internal states and rate laws, a flux
space `K` (in particular the steady states `Nv = 0`), output index `r`, positive budget `B`
and positive candidate flux per enzyme `q`, `q` is the greatest achievable specific flux iff
`1/q` is the least compatible enzyme cost over all internal states and all `v ∈ K` with
`vᵣ = 1`. Nonpositive competitors are allowed in the maximization. No existence, uniqueness,
convexity or nonvanishing of unused rates is assumed.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (4)–(7). -/
theorem isGreatest_specificFluxes_iff_isLeast_reducedCosts (hB : 0 < B) (hq : 0 < q) :
    IsGreatest (specificFluxes K r f B) q ↔ IsLeast (reducedCosts K r f) q⁻¹ := by
  rw [← isLeast_unitEnzymeCosts_iff]
  constructor
  · intro h
    refine ⟨(specific_mem_iff_inv_mem hB hq).1 h.1, fun c hc => ?_⟩
    have hcpos := unitCost_pos hc
    have hm : c⁻¹ ∈ specificFluxes K r f B := (specific_mem_iff_inv_mem hB (inv_pos.mpr hcpos)).2
      (by simpa only [inv_inv] using hc)
    simpa only [inv_inv] using (inv_le_inv₀ hq (inv_pos.mpr hcpos)).2 (h.2 hm)
  · intro h
    refine ⟨(specific_mem_iff_inv_mem hB hq).2 h.1, fun p hp => ?_⟩
    by_cases hpos : 0 < p
    · exact (inv_le_inv₀ hq hpos).1 (h.2 ((specific_mem_iff_inv_mem hB hpos).1 hp))
    · exact (le_of_not_gt hpos).trans hq.le

/-- For a finite reaction set, output `r`, a fixed normalized flux direction `V` with `Vᵣ = 1`,
positive budget `B` and positive candidate `q`, the specific-flux maximum on the line of `V`
is `q` iff `1/q` minimizes `O(x) = ∑ j, Vⱼ/fⱼ(x)` over compatible internal states alone.
The external concentrations are fixed in `f`. In particular this applies within any normalized
elementary mode; it does not require the direction to be elementary.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (8)–(10). -/
theorem isGreatest_on_fluxLine_iff {V : R → ℝ} (hV : V r = 1) (hB : 0 < B) (hq : 0 < q) :
    IsGreatest (specificFluxes (ℝ ∙ V) r f B) q ↔
      IsLeast {c | ∃ x, Compatible (f x) V ∧ enzymeCost (f x) V = c} q⁻¹ := by
  rw [isGreatest_specificFluxes_iff_isLeast_reducedCosts hB hq]
  suffices reducedCosts (ℝ ∙ V) r f = {c | ∃ x, Compatible (f x) V ∧ enzymeCost (f x) V = c} by
    rw [this]
  ext c
  constructor
  · rintro ⟨x, v, hv, hr, hc, hcost⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have ha : a = 1 := by simpa [Pi.smul_apply, hV] using hr
    subst a
    simp only [one_smul] at hc hcost
    exact ⟨x, hc, hcost⟩
  · rintro ⟨x, hc, hcost⟩
    exact ⟨x, V, Submodule.mem_span_singleton_self V, hV, hc, hcost⟩

/-- In a finite reaction network, let `V` have unit output `Vᵣ = 1` and be compatible with
rates `k` (positive demand on its support). At positive enzyme budget `B`, the allocation
`e = (B/O) • (V/k)`, where `O = ∑ j, Vⱼ/kⱼ`, is nonnegative, spends exactly `B`, and
produces `(B/O) • V`. Thus the least-cost unit profile scales to the prescribed budget.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (8)–(10). -/
theorem unitDemand_at_budget {k V : R → ℝ} (hV : V r = 1) (hc : Compatible k V) (hB : 0 < B) :
    let e := (B / enzymeCost k V) • (V / k)
    0 ≤ e ∧ ∑ j, e j = B ∧ e * k = (B / enzymeCost k V) • V := by
  obtain ⟨hn, he⟩ := compatible_realizes hc
  have hr : 0 < V r / k r := (hc r (by rw [hV]; exact one_ne_zero)).2
  have hpos : 0 < enzymeCost k V := hr.trans_le
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ r))
  refine ⟨fun j => mul_nonneg (div_pos hB hpos).le (hn j), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact div_mul_cancel₀ B hpos.ne'
  · rw [smul_mul_assoc, he]

open WantedExt.Biology.ElementaryModesWanted
open MathlibExt.Analysis.Convex.LPBasic

private noncomputable def balanceOutput {M : Type*} (N : Matrix M R ℝ) (r : R) (k : R → ℝ) :
    (R → ℝ) →ₗ[ℝ] (M → ℝ) × ℝ :=
  (N.mulVecLin.prod (LinearMap.proj r)).comp (LinearMap.mulRight ℝ k)

private theorem elementary_of_basic {M : Type*} {N : Matrix M R ℝ} {k e : R → ℝ}
    (hN : N *ᵥ (e * k) = 0) (hr : (e * k) r = 1) (hb : IsBasicPt (balanceOutput N r k) e) :
    IsElementaryMode (fluxCone N ∅) (e * k) := by
  refine ⟨⟨hN, by simp⟩, fun hz => one_ne_zero (hr.symm.trans (congrFun hz r)), ?_⟩
  intro w hw hw0 hs
  have hzero (j : R) (hj : (e * k) j = 0) : w j = 0 := by
    by_contra hn
    exact (hs.1 (show j ∈ Function.support w from hn)) hj
  have hrecover : (w / k) * k = w := by
    funext j
    by_cases hj : k j = 0
    · have hz := hzero j (by simp [Pi.mul_apply, hj])
      simp [Pi.mul_apply, Pi.div_apply, hj, hz]
    · exact div_mul_cancel₀ _ hj
  let d := w / k - w r • e
  have hd : d * k = w - w r • (e * k) := by
    change (w / k - w r • e) * k = _
    rw [sub_mul, smul_mul_assoc, hrecover]
  have hd0 : d = 0 := hb d (by
    change (N *ᵥ (d * k), (d * k) r) = (0, 0)
    rw [hd, Matrix.mulVec_sub, Matrix.mulVec_smul, hw.1, hN, smul_zero, sub_zero]
    simp [Pi.smul_apply, hr]) (by
    intro j hj
    have hz := hzero j (by simp [Pi.mul_apply, hj])
    simp [d, Pi.div_apply, Pi.smul_apply, hz, hj])
  have hw_eq : w = w r • (e * k) := by
    apply sub_eq_zero.mp
    rw [← hd, hd0, zero_mul]
  have hwr : w r ≠ 0 := fun hz => hw0 (by simpa only [hz, zero_smul] using hw_eq)
  apply hs.2
  intro j hj
  change w j ≠ 0
  have hj' : (e * k) j ≠ 0 := hj
  exact (congrFun hw_eq j).symm ▸ mul_ne_zero hwr hj'

/-- For finitely many reactions with stoichiometric matrix `N`, fixed external conditions,
output `r` and arbitrary rate laws, if `c` is the attained minimum compatible enzyme cost
at unit output and mass balance, then at some internal state that same cost is attained by
an elementary mode: a nonzero steady-state flux with inclusion-minimal support among nonzero
steady-state fluxes. Its rates agree in sign with its used fluxes. Other optima can be tied.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Step 1 after Eq. (7);
Müller, Regensburger and Steuer, https://doi.org/10.1016/j.jtbi.2013.11.015 (their ref. 29). -/
theorem exists_elementaryMode_minimizer {M : Type*} {N : Matrix M R ℝ}
    (h : IsLeast (reducedCosts (LinearMap.ker N.mulVecLin) r f) c) :
    ∃ x V, IsElementaryMode (fluxCone N ∅) V ∧ V r = 1 ∧ Compatible (f x) V ∧
      enzymeCost (f x) V = c := by
  classical
  have hunit := isLeast_unitEnzymeCosts_iff.mpr h
  obtain ⟨x, e, he, hN, hr, hsum⟩ := hunit.1
  let L := balanceOutput N r (f x)
  let φ : (R → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hφ (z : R → ℝ) : φ z = ∑ j, z j := by simp [φ, LinearMap.sum_apply]
  have hL (z : R → ℝ) : L z = (0, 1) ↔ N *ᵥ (z * f x) = 0 ∧ (z * f x) r = 1 := by
    change (N *ᵥ (z * f x), (z * f x) r) = (0, 1) ↔ _
    rw [Prod.mk.injEq]
  obtain ⟨z, hz, hLz, hval, hb⟩ := exists_basic_optimal L φ (0, 1) he ((hL e).2 ⟨hN, hr⟩) (by
    intro z hz hLz
    rw [hφ, hφ, hsum]
    obtain ⟨hNz, hrz⟩ := (hL z).1 hLz
    exact hunit.2 ⟨x, z, hz, hNz, hrz, rfl⟩)
  obtain ⟨hNz, hrz⟩ := (hL z).1 hLz
  have hc := realized_compatible (k := f x) hz
  refine ⟨x, z * f x, elementary_of_basic hNz hrz hb, hrz, hc, le_antisymm ?_ ?_⟩
  · have hzsum : (∑ j, z j) = c := (hφ z).symm.trans (hval.trans ((hφ e).trans hsum))
    exact (cost_le_total (k := f x) hz).trans_eq hzsum
  · exact h.2 ⟨x, z * f x, hNz, hrz, hc, rfl⟩

end MetabolicNetwork.SpecificFlux
