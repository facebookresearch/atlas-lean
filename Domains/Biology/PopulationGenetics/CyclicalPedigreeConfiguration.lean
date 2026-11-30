/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.CyclicalPedigree
public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram

/-!
# Directed configuration law of the cyclical pedigree

Blath, Kadow and Ortgiese (2014), preprint arXiv:1405.7276, Proposition 2.1. The incoming
half-edges are represented by an independent uniform allocation of the `2n` half-edge labels
to vertices. The allocation's histogram is the multinomial in-degree sequence. An independent
uniform bijection from the outgoing slots to the incoming labels is the configuration matching.
The resulting law equals the original pedigree law even before forgetting outgoing slot labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

variable (n : ℕ) [NeZero n]

/-- The configuration sampling law, with each allocation of incoming half-edges indexed by
`Fin n × Fin 2` and a uniform permutation matching outgoing slots to those labels. -/
noncomputable def configurationLaw : Measure (Pedigree n) :=
  ∑ σ : Equiv.Perm (Fin n × Fin 2),
    PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2)) σ • (law n).map (fun a => a ∘ σ)

/-- A fixed permutation of the labelled slots preserves the product of uniform target laws. -/
theorem law_map_perm (σ : Equiv.Perm (Fin n × Fin 2)) :
    (law n).map (fun a => a ∘ σ) = law n := by
  have heq : (fun a : Pedigree n => a ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ => Fin n) σ.symm := by
    funext a i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Fin n) σ.symm a (σ i)).symm
  rw [heq]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ => (PMF.uniformFintype (Fin n)).toMeasure)

/-- The uniformly matched configuration and the cyclical pedigree have the same law. -/
theorem configurationLaw_eq : configurationLaw n = law n := by
  rw [configurationLaw]
  simp only [law_map_perm, ← Finset.sum_smul]
  have h := PMF.tsum_coe (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2)))
  rw [tsum_fintype] at h
  rw [h, one_smul]

/-- The in-degree sequence has the multinomial law for `2n` trials in `n` equally likely
categories. -/
theorem inDegree_hasLaw_multinomial :
    HasLaw (Pedigree.inDegree (n := n))
      (multinomial (2 * n) (fun _ : Fin n => (n : ℝ)⁻¹) (fun _ => by positivity)
        (by simp [nsmul_eq_mul])).toMeasure (law n) := by
  let ν := (PMF.uniformFintype (Fin n)).toMeasure
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm
  have hν (w : Fin n) : ν.real {w} = (n : ℝ)⁻¹ := by
    simp [ν, Measure.real, ENNReal.toReal_inv]
  have hx (i : Fin (2 * n)) : HasLaw (fun p : Pedigree n => p (e i)) ν (law n) :=
    (measurePreserving_eval (fun _ : Fin n × Fin 2 => ν) (e i)).hasLaw
  have hind : iIndepFun (fun i (p : Pedigree n) => p (e i)) (law n) := by
    exact (iIndepFun_pi (μ := fun _ : Fin n × Fin 2 => ν) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)).precomp e.injective
  convert hind.hasLaw_fin_histogram hx using 1
  · funext p w
    simp only [Pedigree.inDegree, Finset.card_filter]
    exact (e.sum_comp (fun i => if p i = w then 1 else 0)).symm
  · simp only [hν]

end Domains.Biology.PopulationGenetics.CyclicalPedigree
