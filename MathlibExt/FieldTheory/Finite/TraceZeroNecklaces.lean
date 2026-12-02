/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Trace.Basic
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit

import MathlibExt.FieldTheory.Finite.NormalBasisTraceZero
import MathlibExt.FieldTheory.FiniteFieldNormalBasis
import MathlibExt.FieldTheory.NormalBasisFrobeniusRotation

/-!
# Trace-zero conjugacy classes and zero-sum necklaces

For a finite field extension `K / F` of finite fields, of degree `n`, normal-basis
coordinates identify the Galois orbits of trace-zero elements with the rotation
orbits of zero-sum `n`-tuples over `F`. Precomposition by `finRotate n` corresponds
to inverse Frobenius, which also generates the Galois group.

## References

- Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, pp. 1–31, §9.3, Corollary 31;
  the proof uses the normal-basis correspondence of §9.2 and the trace criterion of Theorem 30.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
- Christophe Reutenauer, *Free Lie Algebras*, London Mathematical Society Monographs,
  New Series 7, Clarendon Press, 1993, §7.6.2 (the normal-basis coordinate map).
-/

namespace MetaMathlibExt

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

-- Keep the finite-field hypotheses of the wanted statement.
set_option linter.unusedFintypeInType false in
/-- **Trace-zero Galois orbits and zero-sum necklaces.** Let $K$ be a finite field extension
of a finite field $F$ and $n = [K : F]$. For $z \in K$ let its Galois orbit be the set of all
$\sigma(z)$ with $\sigma$ an automorphism of $K$ fixing $F$, and for
$a = (a_0, \dots, a_{n-1}) \in F^n$ let its rotation orbit be the set of its cyclic rotations
$(a_m, a_{m+1}, \dots, a_{m+n-1})$, $m \ge 0$, with indices taken mod $n$. The number of Galois
orbits of elements $z \in K$ with $\operatorname{Tr}_{K/F}(z) = 0$ equals the number of rotation
orbits of tuples $a \in F^n$ with $a_0 + a_1 + \dots + a_{n-1} = 0$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Corollary 31
(`jis-2026-26.4.6-cor-31`). -/
public theorem card_traceZero_conjClasses (n : ℕ) (hn : Module.finrank F K = n) :
    Set.ncard {O : Set K | ∃ z, Algebra.trace F K z = 0 ∧
        O = Set.range (fun σ : K ≃ₐ[F] K => σ z)} =
      Set.ncard {O : Set (Fin n → F) | ∃ a, ∑ i, a i = 0 ∧ O = tupleRotationOrbit a} := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
  obtain ⟨β, hβ⟩ := exists_normalBasis_finiteField F K
  have hβ' : LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))) := by
    simpa only [Function.comp_def, AlgEquiv.coe_pow, σ,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using
      hβ.comp (fun i : Fin n => σ ^ (i : ℕ)) hσ.injective
  obtain ⟨hbij, hrot⟩ := normalBasisMap_bijective_frobenius F K n hn β hβ'
  let e : (Fin n → F) ≃ K := Equiv.ofBijective _ hbij
  have htrace (a : Fin n → F) : (∑ i, a i) = 0 ↔ Algebra.trace F K (e a) = 0 :=
    normalBasisMap_sum_eq_zero_iff_trace F K n hn β hβ' a
  -- Frobenius precomposes by the inverse rotation, so forward rotation uses inverse Frobenius.
  have hstep (a : Fin n → F) : e (a ∘ ⇑(finRotate n)) = σ⁻¹ (e a) := by
    apply σ.injective
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    change e (a ∘ ⇑(finRotate n)) ^ Fintype.card F = e a
    simpa only [e, Equiv.coe_ofBijective, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id] using hrot (a ∘ ⇑(finRotate n))
  have hiter (a : Fin n → F) (m : ℕ) :
      e (a ∘ ⇑(finRotate n ^ m)) = (σ⁻¹ ^ m) (e a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (finRotate n), Equiv.Perm.coe_mul, ← Function.comp_assoc, hstep, ih,
        pow_succ', AlgEquiv.mul_apply]
  have horbit (a : Fin n → F) :
      e '' tupleRotationOrbit a = Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨σ⁻¹ ^ m, (hiter a m).symm⟩
    · rintro ⟨τ, rfl⟩
      obtain ⟨i, hi⟩ := hσ.surjective τ⁻¹
      change σ ^ (i : ℕ) = τ⁻¹ at hi
      refine ⟨_, ⟨(i : ℕ), rfl⟩, ?_⟩
      rw [hiter, inv_pow, hi, inv_inv]
  symm
  refine Set.BijOn.ncard_eq (f := Set.image (⇑e))
    ⟨?_, (Set.image_injective.mpr e.injective).injOn, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨e a, (htrace a).mp ha, horbit a⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    exact ⟨tupleRotationOrbit a, ⟨a, (htrace a).mpr hz, rfl⟩, horbit a⟩

end MetaMathlibExt
