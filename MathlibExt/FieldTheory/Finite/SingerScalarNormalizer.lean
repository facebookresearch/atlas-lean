/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The normalizer of field multiplications

A linear map normalizing the subgroup of multiplications by units becomes a field automorphism
after scaling its value at one to one. Over finite fields these automorphisms are exactly the
powers of the relative Frobenius.
-/

namespace FiniteField.SingerNormalizer

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private abbrev scalar (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  Units.mulLeftLinearEquiv K L
private abbrev H (K L : Type*) [Field K] [Field L] [Algebra K L] := (scalar K L).range
private abbrev N (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  Subgroup.normalizer (H K L : Set (L ≃ₗ[K] L))

private theorem conj_scalar (σ : L ≃ₐ[K] L) (u : Lˣ) :
    σ.toLinearEquiv * scalar K L u * σ.toLinearEquiv⁻¹ =
      scalar K L (Units.map σ.toMonoidHom u) := by
  ext x
  change σ (u.val * σ.symm x) = σ u.val * x
  rw [map_mul, σ.apply_symm_apply]

private theorem alg_mem (σ : L ≃ₐ[K] L) : σ.toLinearEquiv ∈ N K L := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro h; constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, (conj_scalar σ u).symm⟩
  · rintro ⟨u, hu⟩
    have he := congrArg (fun z => σ.toLinearEquiv⁻¹ * z * σ.toLinearEquiv) hu
    change σ.symm.toLinearEquiv * scalar K L u * σ.symm.toLinearEquiv⁻¹ = _ at he
    rw [conj_scalar] at he; exact ⟨_, by simpa [mul_assoc] using he⟩

/-- A normalizing map fixing one is multiplicative: evaluate the conjugated multiplication at
one to identify its scalar, then at an arbitrary vector. -/
private theorem map_mul_of_normalizes (s : L ≃ₗ[K] L) (hs : s ∈ N K L)
    (h1 : s 1 = 1) (x y : L) : s (x * y) = s x * s y := by
  by_cases hx : x = 0
  · simp [hx]
  let u := Units.mk0 x hx
  obtain ⟨v, hv⟩ := ((Subgroup.mem_normalizer_iff.mp hs) (scalar K L u)).mp ⟨u, rfl⟩
  have twist (z : L) : v.val * s z = s (x * z) := by
    have e := LinearEquiv.congr_fun hv (s z)
    change v.val * s z = s (x * s.symm (s z)) at e
    simpa using e
  have base : v.val = s x := by simpa [h1] using twist 1
  rw [← base]; exact (twist y).symm

private theorem decompose (g : L ≃ₗ[K] L) (hg : g ∈ N K L) :
    ∃ a : Lˣ, ∃ σ : L ≃ₐ[K] L, g = scalar K L a * σ.toLinearEquiv := by
  let a := Units.mk0 (g 1) (by simp)
  let s := scalar K L a⁻¹ * g
  have hs : s ∈ N K L := (N K L).mul_mem
    ((H K L).le_normalizer ⟨_, rfl⟩) hg
  have h1 : s 1 = 1 := by change (↑a⁻¹ : L) * a.val = 1; simp
  let σ := AlgEquiv.ofLinearEquiv s h1 (map_mul_of_normalizes s hs h1)
  refine ⟨a, σ, ?_⟩; change g = scalar K L a * (scalar K L a⁻¹ * g)
  rw [← mul_assoc, ← map_mul]; simp

variable [Fintype K] [FiniteDimensional K L]

private noncomputable abbrev Frob (i : Fin (Module.finrank K L)) : L ≃ₐ[K] L :=
  frobeniusAlgEquivOfAlgebraic K L ^ i.val

private theorem frob_eval (i : Fin (Module.finrank K L)) (x : L) :
    Frob i x = x ^ (Fintype.card K ^ i.val) := by
  simp only [Frob, AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]

private noncomputable def encode (t : Lˣ × Fin (Module.finrank K L)) : N K L :=
  ⟨scalar K L t.1 * (Frob t.2).toLinearEquiv, (N K L).mul_mem
    ((H K L).le_normalizer ⟨_, rfl⟩) (alg_mem _)⟩

private theorem encode_eval (t : Lˣ × Fin (Module.finrank K L)) (x : L) :
    (encode t).val x = (t.1 : L) * x ^ (Fintype.card K ^ t.2.val) := by
  change t.1.val * Frob t.2 x = _; rw [frob_eval]

private theorem encode_bijective : Function.Bijective (encode (K := K) (L := L)) := by
  let _ : Finite L := Module.finite_of_finite K
  have hf := bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  constructor
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    have point (x : L) := LinearEquiv.congr_fun (congrArg Subtype.val h) x
    have hab : a.val = b.val := by simpa only [encode_eval, one_pow, mul_one] using point 1
    obtain rfl : a = b := Units.ext hab
    have he : Frob i = Frob j := by
      ext x; apply mul_left_cancel₀ a.ne_zero
      exact point x
    exact congrArg (Prod.mk a) (hf.injective he)
  · rintro ⟨g, hg⟩
    obtain ⟨a, σ, he⟩ := decompose g hg
    obtain ⟨i, hi⟩ := hf.surjective σ
    change Frob i = σ at hi
    exact ⟨(a, i), Subtype.ext (by change scalar K L a * (Frob i).toLinearEquiv = g; rw [hi, ← he])⟩

end FiniteField.SingerNormalizer

namespace FiniteField

open Module SingerNormalizer

/-- **Unique scalar and Frobenius power in the Singer normalizer.** Let $L/K$ be a degree-$n$
extension of a finite field of order $q$. Write $H$ for the subgroup of $K$-linear automorphisms
of $L$ consisting of multiplications by elements of $L^\times$. A $K$-linear automorphism $g$
normalizes $H$ if and only if there is a unique pair $(a,i)$ with $a\in L^\times$ and $0\le i<n$
such that $g(x)=a x^{q^i}$ for every $x\in L$.

Source: S. R. Ghorpade, S. Ul Hasan and M. Kumari, *Primitive Polynomials, Singer Cycles, and
Word-Oriented Linear Feedback Shift Registers*, Designs, Codes and Cryptography 58 (2011), no. 2,
123–134, [DOI](https://doi.org/10.1007/s10623-010-9387-7), read in
[arXiv:0904.1331v2](https://arxiv.org/pdf/0904.1331v2#page=4), §3, Proposition 3.3, p. 4.
They recall from Huppert [9, II.§7] that the Singer normalizer is isomorphic to the semidirect
product of the Singer subgroup and the cyclic group generated by Frobenius. The explicit unique
form for the subgroup of field multiplications is derived here. -/
public theorem mem_singerNormalizer_iff (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (g : L ≃ₗ[K] L) :
    g ∈ Subgroup.normalizer ((Units.mulLeftLinearEquiv K L).range : Set (L ≃ₗ[K] L)) ↔
      ∃! t : Lˣ × Fin (finrank K L), ∀ x : L, g x = t.1.val * x ^ (Nat.card K ^ t.2.val) := by
  classical
  let _ := Fintype.ofFinite K
  simp_rw [Nat.card_eq_fintype_card (α := K), ← encode_eval]
  constructor
  · intro hg
    obtain ⟨t, ht⟩ := encode_bijective.surjective (⟨g, hg⟩ : N K L)
    have he : (encode t).val = g := congrArg Subtype.val ht
    refine ⟨t, fun x => by rw [he], fun u hu => encode_bijective.injective ?_⟩
    exact Subtype.ext (LinearEquiv.ext fun x => (hu x).symm.trans (LinearEquiv.congr_fun he x).symm)
  · rintro ⟨t, ht, _⟩
    have he : g = (encode t).val := LinearEquiv.ext ht
    exact he ▸ (encode t).prop

/-- **Order of the Singer normalizer.** For the multiplication action of $L^\times$ on a
finite field extension $L/K$ of degree $n$, with $|K|=q$, its normalizer in $\mathrm{GL}_K(L)$
has order $n(q^n-1)$.

Source: S. R. Ghorpade, S. Ul Hasan and M. Kumari, *Primitive Polynomials, Singer Cycles, and
Word-Oriented Linear Feedback Shift Registers*, Designs, Codes and Cryptography 58 (2011), no. 2,
123–134, [DOI](https://doi.org/10.1007/s10623-010-9387-7), read in
[arXiv:0904.1331v2](https://arxiv.org/pdf/0904.1331v2#page=4), §3, Proposition 3.3, p. 4.
They attribute the semidirect-product description to Huppert [9, II.§7], and explicitly give the
normalizer order in the proof of Theorem 7.1 on [p. 9](https://arxiv.org/pdf/0904.1331v2#page=9). -/
public theorem natCard_singerNormalizer (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Nat.card (Subgroup.normalizer ((Units.mulLeftLinearEquiv K L).range : Set (L ≃ₗ[K] L))) =
      finrank K L * (Nat.card K ^ finrank K L - 1) := by
  let _ := Fintype.ofFinite K
  rw [← Nat.card_congr (Equiv.ofBijective _ (encode_bijective (K := K) (L := L))), Nat.card_prod,
    Nat.card_units, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := L), Nat.mul_comm]

end FiniteField
