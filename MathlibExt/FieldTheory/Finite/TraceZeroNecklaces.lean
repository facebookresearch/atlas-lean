/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Trace.Basic
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Basic
import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbitPeriod
import MathlibExt.FieldTheory.Finite.NormalBasisTraceZero
import MathlibExt.FieldTheory.FiniteFieldNormalBasis
import MathlibExt.FieldTheory.NormalBasisFrobeniusRotation
import MathlibExt.Logic.Equiv.Fin.Rotate

/-!
# Trace-zero conjugacy classes and zero-sum necklaces

For a finite field extension `K / F` of finite fields, of degree `n`, normal-basis
coordinates identify the Galois orbits of trace-zero elements with the rotation
orbits of zero-sum `n`-tuples over `F`. On elements, the correspondence matches trace zero and
Galois orbit size `n` with zero sum and least rotation period `n`. Precomposition by `finRotate n`
corresponds to inverse Frobenius, which also generates the Galois group. For a normal basis given
by the powers of Frobenius on an element $\beta$ of $K$, two $n$-tuples are in the
same rotation orbit if and only if their normal-basis images have equal minimal
polynomials over $F$.

## References

- Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, pp. 1–31, §9.3, Corollary 31;
  the proof uses the normal-basis correspondence of §9.2 (Lemma 28 and Corollary 29,
  p. 24) and the trace criterion of Theorem 30. For the full-size element count, see Corollary 33
  (p. 26), with the trace-zero condition explicit in Corollary 9.9 (p. 29) of the arXiv version.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
  https://arxiv.org/abs/2405.08937
- Christophe Reutenauer, *Free Lie Algebras*, London Mathematical Society Monographs,
  New Series 7, Clarendon Press, 1993, §7.6.2 (the normal-basis coordinate map).
-/

namespace MetaMathlibExt

section OrbitTransport

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

-- Transport the whole tuple orbit using the inverse Frobenius generator.
private theorem image_tupleRotationOrbit_eq_range [Finite K] (n : ℕ) (hn : Module.finrank F K = n)
    (β : K) (hβ : LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))))
    (a : Fin n → F) :
    let e : (Fin n → F) → K := fun b => ∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))
    e '' tupleRotationOrbit a = Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) := by
  classical
  let := Fintype.ofFinite K
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
  let e : (Fin n → F) → K := fun b => ∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))
  have hrot := (normalBasisMap_bijective_frobenius F K n hn β hβ).2
  -- Frobenius precomposes by the inverse rotation, so forward rotation uses inverse Frobenius.
  have hstep (a : Fin n → F) : e (a ∘ ⇑(finRotate n)) = σ⁻¹ (e a) := by
    apply σ.injective
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    change e (a ∘ ⇑(finRotate n)) ^ Fintype.card F = e a
    simpa only [e, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id] using hrot (a ∘ ⇑(finRotate n))
  have hiter (a : Fin n → F) (m : ℕ) :
      e (a ∘ ⇑(finRotate n ^ m)) = (σ⁻¹ ^ m) (e a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (finRotate n), Equiv.Perm.coe_mul, ← Function.comp_assoc, hstep, ih,
        pow_succ', AlgEquiv.mul_apply]
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := mem_tupleRotationOrbit_iff.mp hb
    exact ⟨σ⁻¹ ^ m, (hiter a m).symm⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨i, hi⟩ := hσ.surjective τ⁻¹
    change σ ^ (i : ℕ) = τ⁻¹ at hi
    refine ⟨_, mem_tupleRotationOrbit_iff.mpr ⟨(i : ℕ), rfl⟩, ?_⟩
    change e (a ∘ ⇑(finRotate n ^ (i : ℕ))) = τ (e a)
    rw [hiter, inv_pow, hi, inv_inv]

end OrbitTransport

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

omit [Fintype K] in
private theorem exists_frobenius_normalBasis [Finite K] (n : ℕ) (hn : Module.finrank F K = n) :
    ∃ β : K, LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))) := by
  classical
  let := Fintype.ofFinite K
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
  obtain ⟨β, hβ⟩ := exists_normalBasis_finiteField F K
  refine ⟨β, ?_⟩
  simpa only [Function.comp_def, AlgEquiv.coe_pow, σ,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using
    hβ.comp (fun i : Fin n => σ ^ (i : ℕ)) hσ.injective

-- Keep the explicit finite-field hypotheses of the statement.
set_option linter.unusedFintypeInType false in
/-- **Rotation orbits correspond to conjugate elements.** Let $K$ be a finite field that is an
algebra over a finite field $F$, let $q = |F|$ and $n = [K : F]$, and let $\beta \in K$ be such
that $\beta, \beta^q, \dots, \beta^{q^{n-1}}$ are linearly independent over $F$. Define
$\Phi : F^n \to K$ by $\Phi(a_0, \dots, a_{n-1}) = \sum_{i=0}^{n-1} a_i \beta^{q^i}$. Then for all
$a, b \in F^n$, the tuple $b$ lies in the rotation orbit of $a$ if and only if $\Phi(a)$ and
$\Phi(b)$ have the same minimal polynomial over $F$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Corollary 29
(`jis-2026-26.4.6-cor-29`). -/
public theorem normalBasisMap_rotation_iff_conj (n : ℕ)
    (hn : Module.finrank F K = n) (β : K)
    (hβ : LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))))
    (a b : Fin n → F) :
    b ∈ tupleRotationOrbit a ↔
      minpoly F (∑ i, a i • β ^ (Fintype.card F ^ (i : ℕ))) =
        minpoly F (∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))) := by
  classical
  let e : (Fin n → F) → K := fun b => ∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))
  have hbij := (normalBasisMap_bijective_frobenius F K n hn β hβ).1
  change b ∈ tupleRotationOrbit a ↔ minpoly F (e a) = minpoly F (e b)
  have hrange : e b ∈ Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) ↔
      minpoly F (e a) = minpoly F (e b) := by
    rw [eq_comm, Normal.minpoly_eq_iff_mem_orbit]
    rfl
  rw [← hrange, ← image_tupleRotationOrbit_eq_range F K n hn β hβ a]
  exact ⟨Set.mem_image_of_mem e, fun ⟨c, hc, heq⟩ => hbij.injective heq ▸ hc⟩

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
  obtain ⟨β, hβ'⟩ := exists_frobenius_normalBasis F K n hn
  have hbij := (normalBasisMap_bijective_frobenius F K n hn β hβ').1
  let e : (Fin n → F) ≃ K := Equiv.ofBijective _ hbij
  have htrace (a : Fin n → F) : (∑ i, a i) = 0 ↔ Algebra.trace F K (e a) = 0 :=
    normalBasisMap_sum_eq_zero_iff_trace F K n hn β hβ' a
  have horbit (a : Fin n → F) :
      e '' tupleRotationOrbit a = Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) :=
    image_tupleRotationOrbit_eq_range F K n hn β hβ' a
  symm
  refine Set.BijOn.ncard_eq (f := Set.image (⇑e))
    ⟨?_, (Set.image_injective.mpr e.injective).injOn, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨e a, (htrace a).mp ha, horbit a⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    exact ⟨tupleRotationOrbit a, ⟨a, (htrace a).mpr hz, rfl⟩, horbit a⟩

-- Keep the finite-field hypotheses of the wanted statement.
set_option linter.unusedFintypeInType false in
/-- **Trace-zero elements with Galois orbits of full size.** Let $K$ be a finite field
extension of a finite field $F$ and $n = [K : F]$. The number of $z \in K$ with
$\operatorname{Tr}_{K/F}(z) = 0$ whose Galois orbit, the set of all $\sigma(z)$ with $\sigma$ an
automorphism of $K$ fixing $F$, has exactly $n$ elements equals the number of tuples
$a = (a_0, \dots, a_{n-1}) \in F^n$ with $a_0 + a_1 + \dots + a_{n-1} = 0$ for which there is no
$l$ with $0 < l < n$ such that $a_{i+l} = a_i$ for all $i$ (indices taken mod $n$).

The trace condition, present in Corollary 9.9 of the arXiv text, cannot be dropped: for
$F = \mathbb{F}_2$ and $n = 3$ there are $6$ elements with Galois orbits of size $3$ but only $3$
such tuples.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Corollary 33
(`jis-2026-26.4.6-cor-33`). -/
public theorem card_traceZero_size_eq (n : ℕ) (hn : Module.finrank F K = n) :
    Set.ncard {z : K | Algebra.trace F K z = 0 ∧
        (Set.range (fun σ : K ≃ₐ[F] K => σ z)).ncard = n} =
      Set.ncard {a : Fin n → F | ∑ i, a i = 0 ∧
        ∀ l, 0 < l → l < n → a ∘ ⇑((finRotate n) ^ l) ≠ a} := by
  classical
  obtain ⟨β, hβ⟩ := exists_frobenius_normalBasis F K n hn
  have hbij := (normalBasisMap_bijective_frobenius F K n hn β hβ).1
  let e : (Fin n → F) → K := fun a => ∑ i, a i • β ^ (Fintype.card F ^ (i : ℕ))
  have hnpos : 0 < n := hn ▸ Module.finrank_pos
  have hpow : finRotate n ^ n = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hnpos.ne'
    exact finRotate_pow_succ k
  let rotate (a : Fin n → F) := a ∘ finRotate n
  have hperiod (a : Fin n → F) (l : ℕ) :
      Function.IsPeriodicPt rotate l a ↔ a ∘ ⇑(finRotate n ^ l) = a := by
    change rotate^[l] a = a ↔ _
    have hiter : rotate^[l] a = a ∘ ⇑(finRotate n ^ l) :=
      iterate_comp_finRotate (entries := id) (fun _ => rfl) l a
    rw [hiter]
  have hfull (a : Fin n → F) :
      (tupleRotationOrbit a).ncard = n ↔ ∀ l, 0 < l → l < n → a ∘ ⇑(finRotate n ^ l) ≠ a := by
    have hnperiod : Function.IsPeriodicPt rotate n a := (hperiod a n).mpr (by simp [hpow])
    rw [ncard_tupleRotationOrbit_eq_minimalPeriod]
    constructor
    · intro h l hl hln heq
      exact hln.not_ge (h ▸ ((hperiod a l).mpr heq).minimalPeriod_le hl)
    · intro h
      refine le_antisymm (hnperiod.minimalPeriod_le hnpos) (le_of_not_gt fun hlt => ?_)
      exact h _ (hnperiod.minimalPeriod_pos hnpos) hlt
        ((hperiod a _).mp (Function.isPeriodicPt_minimalPeriod rotate a))
  have hmem (a : Fin n → F) :
      (Algebra.trace F K (e a) = 0 ∧ (Set.range (fun σ : K ≃ₐ[F] K => σ (e a))).ncard = n) ↔
        (∑ i, a i) = 0 ∧ ∀ l, 0 < l → l < n → a ∘ ⇑(finRotate n ^ l) ≠ a := by
    have horbit : e '' tupleRotationOrbit a = Set.range (fun σ : K ≃ₐ[F] K => σ (e a)) :=
      image_tupleRotationOrbit_eq_range F K n hn β hβ a
    rw [← horbit, Set.ncard_image_of_injective _ hbij.injective]
    exact (normalBasisMap_sum_eq_zero_iff_trace F K n hn β hβ a).symm.and (hfull a)
  symm
  refine Set.BijOn.ncard_eq (f := e) ⟨fun a ha => (hmem a).mpr ha, hbij.injective.injOn, ?_⟩
  intro z hz
  obtain ⟨a, rfl⟩ := hbij.surjective z
  exact ⟨a, (hmem a).mp hz, rfl⟩

end MetaMathlibExt
