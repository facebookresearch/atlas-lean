/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.MargMonoRand
public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.TailSelMPSplice

/-!
# The cross-term condition Cross41

The step-to-step recursion for the cross term of the adaptive coupling and the condition
`cvf_Cross41` that yields the tail conditional law.

## i. Overview

`cvf_cross_succ` expresses the cross term at step `t + 1` through step `t`. `cvf_Cross41` is a
hypothesis predicate; it follows from marginal monotonicity (`cvf_Cross41_of_margMono`) or from a
constant switch for monotonic measures (`cvf_Cross41_const_switch`). `cvf_tailCondLaw_of_cross41`
derives the tail conditional law from it. This file is one step of the OSSS chain for monotonic
measures: `AdaptMConditional` (OSSS from `AdaptStepCovBound`) ← `AdaptDisintegration`
(`AdaptCondBBB` ⇒ `AdaptStepCovBound`) ← `AdaptCondReduction` (`acp_TailCondLaw` ⇒ `AdaptCondBBB`) ←
`TailCondLawConstant` / `CrossMonotone` (`acp_TailCondLaw` for monotonic measures), assembled
unconditionally in `MonotoneOSSSAssembly.osss_monotone_sharp`.

## ii. Key results

- `cvf_tailCondLaw_of_cross41`: `cvf_Cross41` at every step ⇒ `acp_TailCondLaw`.
- `cvf_Cross41_const_switch`: `cvf_Cross41` for monotonic measures.

## iii. Table of contents

- A. Cross-term recursion
- B. Cross41 and the tail law

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset MeasureTheory


namespace StatMech

namespace OSSS

namespace AdaptDisintegration

open OSSS.Monotonic OSSS.Coding OSSS.GrandCoupling OSSS.GrandCouplingAssembly
open StatMech.Probability OSSS.AdaptiveTau OSSS.AdaptMConditional

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma cvf_coord_local (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E) (t : ℕ) (htn : t < n)
    (w w' : Fin n → ℝ) (h : ∀ i : Fin n, (i:ℕ) < t+1 → w i = w' i) :
    codeMap μ (σ : Fin n → E) w ((σ : Fin n → E) ⟨t, htn⟩)
      = codeMap μ (σ : Fin n → E) w' ((σ : Fin n → E) ⟨t, htn⟩) := by
  have hval : ∀ v : Fin n → ℝ,
      codeMap μ (σ : Fin n → E) v ((σ : Fin n → E) ⟨t, htn⟩)
        = codePrefix μ (σ : Fin n → E) v (t+1) ((σ : Fin n → E) ⟨t, htn⟩) := by
    intro v; unfold codeMap
    exact codePrefix_stable μ (σ : Fin n → E) σ.injective v (t+1) n htn ((σ : Fin n → E) ⟨t, htn⟩)
      (by rw [mem_prefixSet_iff]; exact ⟨⟨t, htn⟩, Nat.lt_succ_self t, rfl⟩)
  rw [hval w, hval w', codePrefix_congr_of_agree μ (σ : Fin n → E) w w' (t+1) htn h]

lemma cvf_coordMarg_const_succ (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E)
    (f : ConfigSpace E → ℝ) (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ)
    (B B' : {i : Fin n // ¬ (i : ℕ) < t} → ℝ) :
    atl_margRand μ σ f (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩)) t (t+1) A B
      = atl_margRand μ σ f (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩)) t (t+1) A B' := by
  unfold atl_margRand
  congr 1
  funext V
  have hcoord : codeMap μ (σ : Fin n → E)
        (adaptWt (acp_join t A B) V (stopVal μ σ f (acp_join t A B)) (t+1))
        ((σ : Fin n → E) ⟨t, htn⟩)
      = codeMap μ (σ : Fin n → E)
        (adaptWt (acp_join t A B') V (stopVal μ σ f (acp_join t A B')) (t+1))
        ((σ : Fin n → E) ⟨t, htn⟩) :=
    cvf_coord_local μ σ t htn _ _
      (fun i hi => by
        show adaptWt (acp_join t A B) V (stopVal μ σ f (acp_join t A B)) (t+1) i
          = adaptWt (acp_join t A B') V (stopVal μ σ f (acp_join t A B')) (t+1) i
        unfold adaptWt; simp only [hi, ite_true])
  unfold Lindeberg.coord
  rw [hcoord]

/-! ## A. Cross-term recursion -/

lemma cvf_cross_succ_eq (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {n : ℕ} (σ : Fin n ≃ E) {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1)
    (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    (∫ B, fiberCross μ σ f ((σ : Fin n → E) ⟨t, htn⟩) t (t+1) (acp_join t A B) ∂(ubfTail n t))
      = Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩)) := by
  classical
  set e := (σ : Fin n → E) ⟨t, htn⟩ with he
  set M₁ := atl_margRand μ σ f f t t A with hM₁
  set M₂ := atl_margRand μ σ f (Lindeberg.coord e) t (t+1) A with hM₂
  set B₀ : {i : Fin n // ¬ (i : ℕ) < t} → ℝ := fun _ => 0 with hB₀
  set c := M₂ B₀ with hc
  have hcross : (∫ B, fiberCross μ σ f e t (t+1) (acp_join t A B) ∂(ubfTail n t))
      = ∫ B, M₁ B * c ∂(ubfTail n t) := by
    apply integral_congr_ae; apply Filter.Eventually.of_forall; intro B
    change atl_margRand μ σ f f t t A B * atl_margRand μ σ f (Lindeberg.coord e) t (t+1) A B
      = M₁ B * c
    rw [hc]; congr 1
    exact cvf_coordMarg_const_succ μ σ f t htn A B B₀
  have hpull : (∫ B, M₁ B * c ∂(ubfTail n t)) = (∫ B, M₁ B ∂(ubfTail n t)) * c :=
    integral_mul_const _ _
  have hM₁mean : (∫ B, M₁ B ∂(ubfTail n t)) = Lindeberg.mean μ f :=
    atl_marg_of_MP μ hpos hμ1 σ f hfC t t A (tsc_tailSelMP_at_s_eq_t μ σ f t A)
  have hM₂const : (∫ B, M₂ B ∂(ubfTail n t)) = c := by
    rw [show (fun B => M₂ B) = (fun _ => c) from funext (fun B => by
      rw [hc]; exact cvf_coordMarg_const_succ μ σ f t htn A B B₀)]
    rw [integral_const, show (ubfTail n t).real Set.univ = 1 from probReal_univ, one_smul]
  have hM₂mean : (∫ B, M₂ B ∂(ubfTail n t)) = Lindeberg.mean μ (Lindeberg.coord e) :=
    atl_marg_of_MP μ hpos hμ1 σ (Lindeberg.coord e)
      (fun ω => GrandCoupling.abs_coord_le_one e ω) t (t+1) A (sp1_tailSelMP μ σ f t htn A)
  have hcμ : c = Lindeberg.mean μ (Lindeberg.coord e) := by rw [← hM₂const, hM₂mean]
  rw [hcross, hpull, hM₁mean, hcμ]

lemma cvf_cross_succ (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω) (hμ1 : ∑ ω, μ ω = 1)
    {n : ℕ} (σ : Fin n ≃ E) {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1)
    (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ) :
    Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩))
      ≤ ∫ B, fiberCross μ σ f ((σ : Fin n → E) ⟨t, htn⟩) t (t+1) (acp_join t A B) ∂(ubfTail n t) :=
  le_of_eq (cvf_cross_succ_eq μ hpos hμ1 σ hfC t htn A).symm

/-! ## B. Cross41 and the tail law -/

/-- The proposition that at step `t`, with the first `t` uniform labels fixed to `A` and the others
  averaged, the cross fiber term `fiberCross μ σ f e (t+1) t` of the coordinate `e = σ t` (the
  product of the fiber averages of `f` at step `t + 1` and of `ω_e` at step `t`) has average at
  least `M(f) M(ω_e)`, where `M(g) = ∑ ω, g ω * μ ω` (the expectation when `μ` is a probability
  mass function). -/
def cvf_Cross41 (μ : ConfigSpace E → ℝ) {n : ℕ} (σ : Fin n ≃ E) (f : ConfigSpace E → ℝ)
    (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ) : Prop :=
  Lindeberg.mean μ f * Lindeberg.mean μ (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩))
    ≤ ∫ B, fiberCross μ σ f ((σ : Fin n → E) ⟨t, htn⟩) (t+1) t (acp_join t A B) ∂(ubfTail n t)

lemma cvf_Cross41_of_margMono (μ : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {n : ℕ} (σ : Fin n ≃ E) {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1)
    (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ)
    (hmono1 : atl_MargMonoRand μ σ f f t (t + 1) A)
    (hmono2 : atl_MargMonoRand μ σ f (Lindeberg.coord ((σ : Fin n → E) ⟨t, htn⟩)) t t A) :
    cvf_Cross41 μ σ f t htn A :=
  atl_cross_of_MP_mono μ hpos hμ1 σ hfC ((σ : Fin n → E) ⟨t, htn⟩) t (t+1) t A
    (sp1_tailSelMP μ σ f t htn A) (tsc_tailSelMP_at_s_eq_t μ σ f t A) hmono1 hmono2

lemma cvf_Cross41_const_switch {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (hmono : IsMonotonicMeasure μ) {n : ℕ} (σ : Fin n ≃ E)
    {f : ConfigSpace E → ℝ} (hf : Monotone f) (hfC : ∀ ω, |f ω| ≤ 1)
    (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ) (m₀ : ℕ)
    (hconst : ∀ B : {i : Fin n // ¬ (i : ℕ) < t} → ℝ, stopVal μ σ f (acp_join t A B) = m₀) :
    cvf_Cross41 μ σ f t htn A :=
  cvf_Cross41_of_margMono μ hpos hμ1 σ hfC t htn A
    (atl_margMonoRand_of_const hpos hmono σ hf hfC t (t+1) A m₀ hconst)
    (atl_margMonoRand_of_const hpos hmono σ (Lindeberg.coord_mono _)
      (fun ω => GrandCoupling.abs_coord_le_one _ ω) t t A m₀ hconst)

lemma cvf_tailCondLaw_of_cross41 {μ : ConfigSpace E → ℝ} (hpos : ∀ ω, 0 < μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {n : ℕ} (σ : Fin n ≃ E) {f : ConfigSpace E → ℝ} (hfC : ∀ ω, |f ω| ≤ 1)
    (hCross41 : ∀ (t : ℕ) (htn : t < n) (A : {i : Fin n // (i : ℕ) < t} → ℝ),
        cvf_Cross41 μ σ f t htn A) :
    acp_TailCondLaw μ σ f := by
  intro t htn A
  set e := (σ : Fin n → E) ⟨t, htn⟩ with he
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact atl_diag_of_MP μ hpos hμ1 σ hfC e t t A (tsc_tailSelMP_at_s_eq_t μ σ f t A)
  · exact atl_diag_of_MP μ hpos hμ1 σ hfC e t (t+1) A (sp1_tailSelMP μ σ f t htn A)
  · exact cvf_cross_succ μ hpos hμ1 σ hfC t htn A
  · exact hCross41 t htn A

end AdaptDisintegration

end OSSS

end StatMech
