/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Justesen
public import Mathlib.Data.Nat.Size

/-!
# Individually evaluable binary Justesen generator entries

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.4(2)–(3), p. 196, and §10.3.1.
-/

public section

namespace Cslib.CodingTheory.Justesen

open LinearCode Polynomial Module Finset

variable {E : Type*} [Field E]

-- Process the least significant bit last; share the recursive value and its square.
private def powBits (a : E) : List Bool → E × ℕ
  | [] => (1, 0)
  | b :: bs =>
    let z := powBits a bs
    let sq := z.1 * z.1
    if b then (sq * a, z.2 + 2) else (sq, z.2 + 1)

private lemma powBits_spec (a : E) (n : ℕ) :
    (powBits a n.bits).1 = a ^ n ∧ (powBits a n.bits).2 ≤ 2 * n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [powBits]
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn, Nat.size_bit (Nat.bit_ne_zero_iff.mpr hn)]
    rcases ih with ⟨hv, hc⟩
    cases b <;> simp [powBits, hv, Nat.bit_val, two_mul n, pow_succ, pow_add] <;> omega

variable [Algebra (ZMod 2) E] {t k : ℕ}

/-- **Bit evaluator with a field-multiplication counter.**
Let $E$ be a field with a binary linear coordinate bijection $\phi:E\simeq\mathbb F_2^t$.
Given a natural degree $i$, a basis index $j<t$, a nonzero evaluation point $a\in E$, a side
bit $s$ and an output index $b<t$, compute bit $b$ of $\phi(\phi^{-1}(e_j)a^{i+s})$. Here
$e_j$ is one in position $j$ and zero elsewhere. The second result counts multiplications in
$E$, including squarings: one or two per exponent bit, one basis-factor product, and one extra
product on the second side. The two coordinate maps are supplied operations; their costs,
bit extraction, and index arithmetic are not charged to the field multiplication count.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.4(3), p. 196. The exercise asks for a
poly(t)-time indexed entry algorithm. Here an entry and its field-multiplication charge are
computed assuming the coordinate maps are supplied. -/
def generatorEntry (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (i : ℕ) (j : Fin t) (a : Eˣ)
    (side : Bool) (b : Fin t) : ZMod 2 × ℕ :=
  let z := powBits (a : E) i.bits
  let y := φ.symm (Pi.single j 1) * z.1
  if side then (φ (y * a) b, z.2 + 2) else (φ y b, z.2 + 1)

/-- **Entry formula and binary powering bound.**
For a binary linear coordinate bijection $\phi$ on a field $E$ of binary dimension $t$, let
$i$ be a nonnegative exponent, $j,b<t$ bit indices, $a$ a unit of $E$, and $s$ a Boolean side
interpreted as $0$ or $1$. The value is coordinate $b$ of $\phi(\phi^{-1}(e_j)a^{i+s})$.
The field multiplication count is at most twice the bit length of $i$ plus two (zero has bit
length zero). In particular, if $i<2^t$, it is at most $2t+2$. This count treats the coordinate
maps as given, not as field multiplication algorithms.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.4(3), p. 196. The requested bound is polynomial
time; the entry formula and the explicit bound of twice the exponent bit length plus two field
multiplications are proved here, without charging coordinate conversion. -/
theorem generatorEntry_spec (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (i : ℕ) (j : Fin t) (a : Eˣ)
    (s : Bool) (b : Fin t) :
    let z := generatorEntry φ i j a s b
    z.1 = φ (φ.symm (Pi.single j 1) * (a : E) ^ (i + s.toNat)) b ∧
      z.2 ≤ 2 * i.size + 2 ∧ (i < 2 ^ t → z.2 ≤ 2 * t + 2) := by
  obtain ⟨hv, hc⟩ := powBits_spec (a : E) i
  have ht (h : i < 2 ^ t) := Nat.size_le.mpr h
  cases s <;> simp [generatorEntry, hv, pow_succ, mul_assoc] <;> omega

/-- **Generator matrix indexed by monomials and binary coefficient coordinates.**
Fix a binary linear coordinate bijection $\phi$ on a field $E$ of binary dimension $t$ and a
natural outer dimension $k$. Row $(i,j)$, for $i<k$ and $j<t$, labels the monomial of degree
$i$ with coefficient $\phi^{-1}(e_j)$, the inverse image of the $j$th unit vector. A column is
a nonzero element $a$ and a position in its two consecutive $t$-bit blocks. Each matrix entry
is obtained from the single-entry evaluator at the indicated side and bit position.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.4(2)–(3), p. 196. The exercise asks for
linearity and an individually computable generator matrix. This matrix is constructed from
monomial rows and binary coefficient coordinates on the nonzero evaluation nodes. -/
@[expose] def generatorMatrix (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (k : ℕ) :
    Matrix (Fin k × Fin t) (Eˣ × Fin (t + t)) (ZMod 2) := fun r p ↦
  Fin.addCases (generatorEntry φ r.1 r.2 p.1 false · |>.1)
    (generatorEntry φ r.1 r.2 p.1 true · |>.1) p.2

private def rowMap (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (n : ℕ) :
    E →ₗ[ZMod 2] (Eˣ × Fin (t + t) → ZMod 2) := AddMonoidHom.toZModLinearMap 2 {
  toFun := fun x p ↦ wozencraftEncode φ.toAddEquiv p.1 (x * (p.1 : E) ^ n) p.2
  map_zero' := by funext p; simp
  map_add' := by intro x y; funext p; simp [add_mul] }

private lemma generator_row (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (r : Fin k × Fin t) :
    (generatorMatrix φ k).row r = rowMap φ r.1 (φ.symm (Pi.single r.2 1)) := by
  funext ⟨a, b⟩
  induction b using Fin.addCases with
  | left b =>
    simp [Matrix.row_apply, generatorMatrix, rowMap, (generatorEntry_spec φ _ _ _ false _).1]
  | right b =>
    simp only [Matrix.row_apply, generatorMatrix, Fin.addCases_right]
    simp [rowMap, Fin.natAdd_eq_addNat, (generatorEntry_spec φ _ _ _ true _).1,
      pow_succ, mul_assoc, mul_comm]

/-- **The entrywise matrix generates the binary Justesen code with full row rank.**
Let $E$ be a finite field with binary linear coordinates $\phi:E\simeq\mathbb F_2^t$, and let
$0\le k\le\max\{|E|-1,0\}$ be the outer dimension. The binary code generated by the displayed-entry
matrix equals the concatenation of degree-below-$k$ Reed–Solomon evaluations on all units with
the corresponding Wozencraft blocks. Its rank is $kt$, the full number of rows. The upper
bound counts the nonzero elements and is nonnegative since $E$ is a field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.4(2)–(3), p. 196. The exercise asks for a
generator in its binary Justesen setting. Here equality of the generated code and full rank kt
are proved on the nonzero evaluation set for every k≤|E|−1. -/
theorem ofGenerator_generatorMatrix [Finite E] (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2))
    (hk : k ≤ Nat.card E - 1) :
    ofGenerator (generatorMatrix φ k) = code φ.toAddEquiv k hk ∧
      finrank (ZMod 2) (ofGenerator (generatorMatrix φ k)) = k * t := by
  classical
  let G := generatorMatrix φ k
  let C := code φ.toAddEquiv k hk
  have eqn : ofGenerator G = C := by
    apply le_antisymm
    · intro w hw
      apply Submodule.span_le.mpr _ (mem_ofGenerator_iff_mem_span_rows.mp hw)
      rintro _ ⟨r, rfl⟩
      rw [show G.row r = _ from generator_row φ r]
      apply (mem_code_iff _ hk).mpr
      let coeff := φ.symm (Pi.single r.2 1)
      refine ⟨monomial r.1 coeff, (degree_monomial_le _ _).trans_lt ?_, fun a b ↦ ?_⟩
      · exact_mod_cast r.1.isLt
      · simp [rowMap, coeff, eval_monomial]
    · intro w hw
      obtain ⟨p, hp, hw⟩ := (mem_code_iff _ hk).mp hw
      let B := (Pi.basisFun (ZMod 2) (Fin t)).map φ.symm
      have hcoef (i : Fin k) (x : E) : rowMap φ i x ∈ ofGenerator G := by
        rw [← B.sum_repr x, map_sum]
        apply Submodule.sum_mem
        intro j _
        rw [map_smul, show B j = φ.symm (Pi.single j 1) by simp [B, Pi.basisFun_apply]]
        apply Submodule.smul_mem
        rw [← generator_row φ (i, j)]
        exact mem_ofGenerator_iff_mem_span_rows.mpr (Submodule.subset_span ⟨(i, j), rfl⟩)
      have eval_sum (a : E) : (∑ i : Fin k, p.coeff i * a ^ (i : ℕ)) = p.eval a := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * a ^ i)]
        by_cases h : p = 0
        · simp [h]
        · exact (eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).mpr hp) _).symm
      have he : (∑ i : Fin k, rowMap φ i (p.coeff i)) = w := by
        funext ⟨a, b⟩
        rw [Finset.sum_apply (a, b) univ (fun i : Fin k ↦ rowMap φ i (p.coeff i)), hw]
        change (∑ i : Fin k, wozencraftEncode _ a (p.coeff i * (a : E) ^ (i : ℕ)) b) = _
        rw [← eval_sum, map_sum, Finset.sum_apply]
      exact he ▸ Submodule.sum_mem _ (fun i _ ↦ hcoef i _)
  refine ⟨eqn, ?_⟩
  rw [eqn]
  apply Nat.pow_right_injective (a := 2) (by decide)
  have h := card_code_binary φ.toAddEquiv hk
  rwa [Nat.mul_comm, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h

end Cslib.CodingTheory.Justesen
