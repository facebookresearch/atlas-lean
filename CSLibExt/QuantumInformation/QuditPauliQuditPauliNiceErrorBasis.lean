/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.QuantumInformation.QuditPauli
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import CSLibExt.Coding.LinearCode


/-!
# Qudit Pauli operators form a nice error basis

For a prime `p` and a finite field `F` over `ZMod p`, the tensor products of the shift and clock
operators form a unitary basis of the complex matrix algebra. The proof uses the additive
character obtained from the field trace and its orthogonality relations.

## Main results

* `MathlibExt.QuantumInformation.QuditPauliWanted.qudit_pauli_nice_error_basis` proves unitarity,
  the identity and multiplication rules, trace orthogonality, linear independence, and spanning.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II, the definitions of `X(a)` and `Z(b)`, Lemma 1 with eq. (1), Lemma 3 and Corollary 4.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.QuantumInformation.QuditPauliWanted

open Cslib.CodingTheory MathlibExt.QuantumInformation.QuditPauli

private theorem omega_primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (omega p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

private noncomputable def character (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] : AddChar F ℂ :=
  (AddChar.zmodChar p (omega_primitive p).pow_eq_one).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom

private theorem pauli_entry (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b y x : Fin n → F) :
    quditPauli p a b y x = if y = x + a then character p F (b ⬝ᵥ x) else 0 := by
  simp only [quditPauli, Matrix.of_apply, quditZ, Matrix.mul_diagonal, quditX,
    ite_mul, one_mul, zero_mul]
  rw [Finset.prod_ite_zero]
  have hshift : (∀ i ∈ (Finset.univ : Finset (Fin n)), y i = x i + a i) ↔ y = x + a := by
    simp only [Finset.mem_univ, forall_true_left, funext_iff, Pi.add_apply]
  have hphase : character p F (b ⬝ᵥ x) = ∏ i, character p F (b i * x i) :=
    map_sum (character p F).toAddMonoidHom (fun i => b i * x i) Finset.univ
  simp only [hshift, character, AddChar.compAddMonoidHom_apply, AddChar.zmodChar_apply,
    LinearMap.toAddMonoidHom_coe] at hphase ⊢
  rw [← hphase]

private theorem pauli_one (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ) :
    quditPauli p (0 : Fin n → F) 0 = 1 := by
  ext y x
  simp [pauli_entry p F n, Matrix.one_apply]

private theorem pauli_mul (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b a' b' : Fin n → F) :
    quditPauli p a b * quditPauli p a' b' =
      character p F (b ⬝ᵥ a') • quditPauli p (a + a') (b + b') := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli_entry p F n]
  rw [Finset.sum_eq_single (x + a')]
  · have hshift : y = (x + a') + a ↔ y = x + (a + a') := by
      rw [add_assoc, add_comm a' a]
    simp only [hshift, ite_true]
    by_cases h : y = x + (a + a')
    · simp only [h, ite_true]
      have hsum : b ⬝ᵥ (x + a') + b' ⬝ᵥ x = b ⬝ᵥ a' + (b + b') ⬝ᵥ x := by
        rw [dotProduct_add, add_dotProduct]
        abel
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hsum]
    · simp [h]
  · intro z _ hz
    simp [hz]
  · simp

private theorem character_norm (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (x : F) : ‖character p F x‖ = 1 := by
  change ‖omega p ^ (Algebra.trace (ZMod p) F x).val‖ = 1
  rw [norm_pow, (omega_primitive p).norm'_eq_one (Fact.out : p.Prime).ne_zero, one_pow]

private theorem character_nontrivial (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] : character p F ≠ 1 := by
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) F 1
  apply AddChar.ne_one_iff.mpr
  refine ⟨x, ?_⟩
  change omega p ^ (Algebra.trace (ZMod p) F x).val ≠ 1
  rw [hx, ZMod.val_one, pow_one]
  exact (omega_primitive p).ne_one (Fact.out : p.Prime).one_lt

private noncomputable def vectorCharacter (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (n : ℕ) (b : Fin n → F) :
    AddChar (Fin n → F) ℂ :=
  (character p F).compAddMonoidHom
    { toFun := fun x => b ⬝ᵥ x
      map_zero' := dotProduct_zero b
      map_add' := dotProduct_add b }

private theorem vectorCharacter_nontrivial (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F]
    (n : ℕ) (b : Fin n → F) (hb : b ≠ 0) : vectorCharacter p F n b ≠ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp
    (AddChar.IsPrimitive.of_ne_one (character_nontrivial p F) hi)
  apply AddChar.ne_one_iff.mpr
  refine ⟨Pi.single i x, ?_⟩
  simpa [vectorCharacter, dotProduct, Pi.single_apply, mul_ite] using hx

private theorem character_star_mul (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (x : F) :
    star (character p F x) * character p F x = 1 := by
  change (starRingEnd ℂ) (character p F x) * character p F x = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, character_norm p F x]
  simp

private theorem character_star (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] (x : F) :
    star (character p F x) = character p F (-x) := by
  have hn : character p F x ≠ 0 := by
    intro h
    have := character_norm p F x
    simp [h] at this
  apply mul_right_cancel₀ hn
  rw [character_star_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private theorem pauli_pair_entry (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b a' b' y x : Fin n → F) :
    ((quditPauli p a b)ᴴ * quditPauli p a' b') y x =
      if y + a = x + a' then
        star (character p F (b ⬝ᵥ y)) * character p F (b' ⬝ᵥ x) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pauli_entry p F n]
  rw [Finset.sum_eq_single (x + a')]
  · by_cases h : y + a = x + a'
    · simp [h]
    · simp [h, Ne.symm h]
  · intro z _ hz
    simp [hz]
  · simp

private theorem pauli_unitary (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b : Fin n → F) :
    quditPauli p a b ∈ Matrix.unitaryGroup (Fin n → F) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext y x
  rw [pauli_pair_entry p F n, Matrix.one_apply]
  by_cases h : y = x
  · subst y
    simpa only [ite_true] using character_star_mul p F (b ⬝ᵥ x)
  · simp [h]

private theorem pauli_orthogonal (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
    (n : ℕ) (a b a' b' : Fin n → F) (hab : (a, b) ≠ (a', b')) :
    ((quditPauli p a b)ᴴ * quditPauli p a' b').trace = 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, pauli_pair_entry p F n, add_right_inj]
  by_cases ha : a = a'
  · subst a'
    have hb : b' - b ≠ 0 := by
      intro h
      exact hab (Prod.ext rfl (sub_eq_zero.mp h).symm)
    simp only [ite_true, character_star p F, ← AddChar.map_add_eq_mul]
    have hd : ∀ x : Fin n → F, -(b ⬝ᵥ x) + b' ⬝ᵥ x = (b' - b) ⬝ᵥ x := by
      intro x
      rw [sub_dotProduct]
      abel
    simp only [hd]
    exact AddChar.sum_eq_zero_of_ne_one (vectorCharacter_nontrivial p F n (b' - b) hb)
  · simp [ha]

private theorem pauli_independent (p : ℕ) [Fact p.Prime] (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ) :
    LinearIndependent ℂ (fun ab : (Fin n → F) × (Fin n → F) => quditPauli p ab.1 ab.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ab
  have hself : ((quditPauli p ab.1 ab.2)ᴴ * quditPauli p ab.1 ab.2).trace =
      (Fintype.card (Fin n → F) : ℂ) := by
    rw [← Matrix.star_eq_conjTranspose, (pauli_unitary p F n ab.1 ab.2).1, Matrix.trace_one]
  have hcoeff : c ab * (Fintype.card (Fin n → F) : ℂ) = 0 := by
    calc
      _ = ∑ i, c i * ((quditPauli p ab.1 ab.2)ᴴ * quditPauli p i.1 i.2).trace := by
        symm
        rw [Finset.sum_eq_single ab, hself]
        · intro i _ hi
          rw [pauli_orthogonal p F n ab.1 ab.2 i.1 i.2 (Ne.symm hi), mul_zero]
        · simp
      _ = ((quditPauli p ab.1 ab.2)ᴴ * ∑ i, c i • quditPauli p i.1 i.2).trace := by
        simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
      _ = 0 := by rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  exact (mul_eq_zero.mp hcoeff).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

/-- **Qudit Pauli operators form a nice error basis.**
Let `p` be a prime, `F` a finite field with `q = p ^ m` elements (an algebra over `ZMod p`),
`tr : F → ZMod p` its trace, `ω = e ^ (2 π i / p)`, and for `a, b ∈ F ^ n` let
`X(a) Z(b) = X(a₁) Z(b₁) ⊗ ⋯ ⊗ X(aₙ) Z(bₙ)` on `(ℂ ^ q) ^ ⊗ n` (`quditPauli`), where
`X(a) |x⟩ = |x + a⟩` and `Z(b) |x⟩ = ω ^ tr (b x) |x⟩`. Then the `q ^ (2 n)` operators
`X(a) Z(b)` form a nice error basis: each is unitary, `X(0) Z(0) = I`,
`X(a) Z(b) X(a') Z(b') = ω ^ tr (b · a') X(a + a') Z(b + b')`, and `Tr (A^* B) = 0` for distinct
`A = X(a) Z(b)`, `B = X(a') Z(b')`; hence they are linearly independent and span all
`q ^ n × q ^ n` matrices. Unitarity is part of the source's definition of a nice error basis.

Source: A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
Section II, the definitions of `X(a)` and `Z(b)`, Lemma 1 with eq. (1), Lemma 3 and Corollary 4. -/
public theorem qudit_pauli_nice_error_basis (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (n : ℕ) :
    (∀ a b : Fin n → F, quditPauli p a b ∈ Matrix.unitaryGroup (Fin n → F) ℂ) ∧
      quditPauli p (0 : Fin n → F) 0 = 1 ∧
      (∀ a b a' b' : Fin n → F, quditPauli p a b * quditPauli p a' b' =
        omega p ^ (Algebra.trace (ZMod p) F (b ⬝ᵥ a')).val • quditPauli p (a + a') (b + b')) ∧
      (∀ a b a' b' : Fin n → F, (a, b) ≠ (a', b') →
        ((quditPauli p a b)ᴴ * quditPauli p a' b').trace = 0) ∧
      LinearIndependent ℂ (fun ab : (Fin n → F) × (Fin n → F) => quditPauli p ab.1 ab.2) ∧
      Submodule.span ℂ
          (Set.range fun ab : (Fin n → F) × (Fin n → F) => quditPauli p ab.1 ab.2) = ⊤
    := by
  have hlin := pauli_independent p F n
  refine ⟨pauli_unitary p F n, pauli_one p F n, pauli_mul p F n,
    pauli_orthogonal p F n, hlin, ?_⟩
  apply hlin.span_eq_top_of_card_eq_finrank
  simp [Module.finrank_matrix]

end MathlibExt.QuantumInformation.QuditPauliWanted
