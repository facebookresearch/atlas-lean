/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Field extensions stay irreducible under finite separable base change

* `PrimeSpectrum.irreducibleSpace_tensorProduct_of_isSeparable`: if `k` is algebraically closed in
  the field `K` and `k'/k` is finite separable, then the spectrum of `K ⊗[k] k'` is irreducible.

By the primitive element theorem, `k' ≅ k[T]/(P)` with `P` the minimal polynomial of a primitive
element, so `K ⊗[k] k' ≅ K[T]/(P)`. A monic factor of `P` in `K[T]` has coefficients integral over
`k`, hence in `k`; so `P` stays irreducible over `K`, and `K ⊗[k] k'` is a domain.

Reference: the Stacks project, Algebra, proof of Lemma 10.47.8 (Tag 037P) and Lemma 10.38.5
(Tag 00H6).
-/

@[expose] public section

open TensorProduct Polynomial

universe u v w

-- Over a field `K` in which `k` is integrally closed, the image of an irreducible monic
-- polynomial over `k` stays irreducible: a monic factor has coefficients integral over `k`, hence
-- in `k`.
private theorem irreducible_map_of_isIntegrallyClosedIn {k : Type u} {K : Type v} [Field k]
    [Field K] [Algebra k K] [IsIntegrallyClosedIn k K] {P : k[X]} (hm : P.Monic)
    (hP : Irreducible P) : Irreducible (P.map (algebraMap k K)) := by
  have hinj := (algebraMap k K).injective
  -- a monic factor of `P.map` is the image of a monic factor of `P`
  have key : ∀ f : K[X], f.Monic → f ∣ P.map (algebraMap k K) →
      ∃ Q : k[X], Q.Monic ∧ Q.map (algebraMap k K) = f ∧ Q ∣ P := by
    intro f hf hdvd
    have hlift : f ∈ Polynomial.lifts (algebraMap k K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.1
        (Polynomial.isIntegral_coeff_of_dvd P f hm hf hdvd n)
      exact ⟨y, hy⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hf
    refine ⟨Q, hQm, hQ, ?_⟩
    rw [← Polynomial.map_dvd_map (algebraMap k K) hinj hQm, hQ]
    exact hdvd
  rw [(hm.map (algebraMap k K)).irreducible_iff_natDegree]
  refine ⟨fun h => hP.not_isUnit ?_, fun f g hf hg hfg => ?_⟩
  · have h1 : P.map (algebraMap k K) = (1 : k[X]).map (algebraMap k K) := by
      rw [h, Polynomial.map_one]
    rw [Polynomial.map_injective _ hinj h1]
    exact isUnit_one
  · obtain ⟨Q, hQm, hQf, hQP⟩ := key f hf ⟨g, hfg.symm⟩
    obtain ⟨R, hR⟩ := hQP
    have hdeg : f.natDegree + g.natDegree = P.natDegree := by
      rw [← hf.natDegree_mul hg, hfg, Polynomial.natDegree_map]
    rcases hP.isUnit_or_isUnit hR with hu | hu
    · left
      rw [← hQf, Polynomial.natDegree_map]
      exact Polynomial.natDegree_eq_zero_of_isUnit hu
    · right
      have hR0 : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hQ0 : R ≠ 0 := hu.ne_zero
      have : P.natDegree = Q.natDegree := by
        rw [hR, Polynomial.natDegree_mul hQm.ne_zero hQ0, hR0, add_zero]
      have hfQ : f.natDegree = Q.natDegree := by rw [← hQf, Polynomial.natDegree_map]
      omega

-- The base change of a finite separable extension `k'/k` to a field `K` in which `k` is integrally
-- closed is a domain.
private theorem isDomain_tensorProduct {k : Type u} {K : Type v} {k' : Type w} [Field k] [Field K]
    [Field k'] [Algebra k K] [Algebra k k'] [IsIntegrallyClosedIn k K] [FiniteDimensional k k']
    [Algebra.IsSeparable k k'] : IsDomain (K ⊗[k] k') := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k k'
  have hαi : IsIntegral k α := .of_finite k α
  set P := minpoly k α
  let e₁ : AdjoinRoot P ≃ₐ[k] k' := (IntermediateField.adjoinRootEquivAdjoin k hαi).trans
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let q : (K ⊗[k] k)[X] := P.map (Algebra.TensorProduct.includeRight : k →ₐ[k] K ⊗[k] k).toRingHom
  let e₂ : K ⊗[k] k' ≃ₐ[K] AdjoinRoot q :=
    (Algebra.TensorProduct.congr AlgEquiv.refl e₁.symm).trans (AdjoinRoot.tensorAlgEquiv P q rfl)
  let φ : K ⊗[k] k ≃+* K := (Algebra.TensorProduct.rid k K K).toRingEquiv
  have hq : q.map (φ : K ⊗[k] k →+* K) = P.map (algebraMap k K) := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    change Algebra.TensorProduct.rid k K K (1 ⊗ₜ c) = algebraMap k K c
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  let e₃ : AdjoinRoot q ≃+* AdjoinRoot (P.map (algebraMap k K)) :=
    AdjoinRoot.mapRingEquiv φ q _ (hq ▸ Associated.refl _)
  have hprime : Prime (P.map (algebraMap k K)) :=
    (irreducible_map_of_isIntegrallyClosedIn (minpoly.monic hαi) (minpoly.irreducible hαi)).prime
  have := AdjoinRoot.isDomain_of_prime hprime
  exact MulEquiv.isDomain (AdjoinRoot (P.map (algebraMap k K)))
    (e₂.toRingEquiv.trans e₃).toMulEquiv

/-- **Field extensions stay irreducible under finite separable base change.** Let `K/k` be a field
extension in which `k` is algebraically closed (`IsIntegrallyClosedIn k K`), and `k'/k` a finite
separable field extension. Then the spectrum of `K ⊗[k] k'` is irreducible. -/
theorem PrimeSpectrum.irreducibleSpace_tensorProduct_of_isSeparable (k : Type u) (K : Type v)
    (k' : Type w) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k']
    [IsIntegrallyClosedIn k K] [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[k] k')) := by
  have := isDomain_tensorProduct (k := k) (K := K) (k' := k')
  infer_instance
