/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.IsAlgClosed.EmbedIntoComplex
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Sequences

/-!
# Embedding a completion of a number field into the complex numbers

Let `K` be a number field with an embedding `σ : K → ℂ` and `λ` a finite place of `K`. The
completion `K_λ` has cardinality at most the continuum: it is first countable, and `K` is a
countable dense subfield. Hence `σ` extends to an embedding `K_λ → ℂ`.

## Main results

* `NumberField.exists_ringHom_adicCompletion_complex`.
-/

public section

open IsDedekindDomain NumberField Cardinal Topology Filter

universe u

namespace NumberField.AdicCompletionEmbedComplex

variable (K : Type u) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

-- A number field is countable.
private lemma countable : Countable K :=
  Function.Injective.countable (Module.finBasis ℚ K).equivFun.injective

-- `K` is dense in its completion `K_λ`.
private lemma denseRange_algebraMap : DenseRange (algebraMap K (v.adicCompletion K)) := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion, Algebra.algebraMap_self, RingHom.coe_id,
    Function.comp_id]
  have hs : Function.Surjective (WithVal.toVal (v.valuation K)) := fun y => ⟨y.ofVal, by simp⟩
  have h1 := UniformSpace.Completion.denseRange_coe.comp hs.denseRange
    (UniformSpace.Completion.continuous_coe _)
  exact (HeightOneSpectrum.adicCompletion.ofCompletion_surjective K v).denseRange.comp h1
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v)

-- `#K_λ ≤ 𝔠`: every point of `K_λ` is the limit of a sequence in the countable field `K`.
private lemma mk_adicCompletion_le_continuum : #(v.adicCompletion K) ≤ 𝔠 := by
  have := countable K
  have hd := denseRange_algebraMap K v
  have hseq : ∀ x : v.adicCompletion K, ∃ w : ℕ → K,
      Tendsto (fun n => algebraMap K (v.adicCompletion K) (w n)) atTop (𝓝 x) := by
    intro x
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hd x)
    choose w hw using hy
    refine ⟨w, ?_⟩
    simpa only [hw] using hlim
  choose g hg using hseq
  have hinj : Function.Injective g := fun x y h => by
    have hy := hg y
    rw [← h] at hy
    exact tendsto_nhds_unique (hg x) hy
  calc #(v.adicCompletion K) ≤ #(ℕ → K) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{0} #K ^ Cardinal.lift.{u} #ℕ := Cardinal.mk_arrow _ _
    _ ≤ ℵ₀ ^ ℵ₀ := by
      rw [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.power_le_power_right Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.aleph0_power_aleph0

end NumberField.AdicCompletionEmbedComplex

open NumberField.AdicCompletionEmbedComplex in
/-- **Embedding a completion of a number field into the complex numbers.** Let `K ⊂ ℂ` be a number
field, given with its embedding `σ : K → ℂ`, let `λ` be a finite place of `K` (a height-one prime
`v` of `𝓞 K`), and let `K_λ` be the completion of `K` at `λ` (`v.adicCompletion K`), the fraction
field of the completion `Ô_λ` of the valuation ring of `λ` (`v.adicCompletionIntegers K`). Then
there is a field embedding `ι : K_λ → ℂ` whose restriction to `K` is the inclusion `σ`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, §8.6, p. 526. The proof here bounds `#K_λ ≤ 𝔠` and embeds `K_λ` into `ℂ` over
`K` through transcendence bases (`exists_ringHom_complex_comp_algebraMap_eq`). -/
theorem NumberField.exists_ringHom_adicCompletion_complex (K : Type u) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (σ : K →+* ℂ) :
    ∃ ι : v.adicCompletion K →+* ℂ, ι.comp (algebraMap K (v.adicCompletion K)) = σ :=
  have := countable K
  exists_ringHom_complex_comp_algebraMap_eq (mk_adicCompletion_le_continuum K v) σ
