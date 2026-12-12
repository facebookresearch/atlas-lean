/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePolynomialDual.DividedPowers
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring

/-!
# The odd primitive generator and the Koszul sign

In the tensor square write $I=X\otimes1$ and $J=1\otimes X$. Its even-even block is a
polynomial tensor square in $I^2,J^2$. The other three blocks have the free basis $I,J,IJ$
over that block. The generalized quaternion algebra realizes exactly these multiplication
rules, including $JI=-IJ$, without inverting two.
-/

public noncomputable section

open Polynomial WithConv TensorProduct TrivSqZeroExt
open scoped TensorProduct PrimitivePolynomialDual

namespace PrimitivePolynomialDual.Odd

variable (R : Type*) [CommRing R]

abbrev Block := R[X] ⊗[R] R[X]
abbrev U : Block R := X ⊗ₜ[R] 1
abbrev V : Block R := 1 ⊗ₜ[R] X
abbrev Square := QuaternionAlgebra (Block R) (U R) 0 (V R)
abbrev left : Square R := ⟨0, 1, 0, 0⟩
abbrev right : Square R := ⟨0, 0, 1, 0⟩

lemma anticommute : right R * left R = -(left R * right R) := by
  apply QuaternionAlgebra.ext <;> simp [right, left]

/-- **Primitive substitution for an odd polynomial generator.** With the Koszul sign the
left and right copies of the generator anticommute. The coproduct substitutes their sum;
its square is the sum of their squares, even when two is not invertible.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Examples 3C.1 and 3C.11, printed pp. 284 and 290.
The four parity blocks here give coordinates on the signed tensor square. -/
def signedDiagonal : R[X] →ₐ[R] Square R := aeval (left R + right R)

private lemma primitive_sq : (left R + right R) ^ 2 = algebraMap (Block R) (Square R)
    (diagonal R X) := by
  rw [diagonal, aeval_X, pow_two]; apply QuaternionAlgebra.ext <;>
    simp [left, right, QuaternionAlgebra.algebraMap_eq, U, V]

lemma even_power (n : ℕ) : signedDiagonal R (X ^ (2 * n)) =
    algebraMap (Block R) (Square R) (diagonal R (X ^ n)) := by
  rw [map_pow, signedDiagonal, aeval_X, pow_mul, primitive_sq, map_pow, map_pow]

lemma odd_power (n : ℕ) : signedDiagonal R (X ^ (2 * n + 1)) =
    ⟨0, diagonal R (X ^ n), diagonal R (X ^ n), 0⟩ := by
  rw [pow_succ, map_mul, even_power, signedDiagonal, aeval_X]
  apply QuaternionAlgebra.ext <;> simp [QuaternionAlgebra.algebraMap_eq, left, right]

abbrev Model := DualNumber (finiteDual R)

private def fromValues (a : ℕ → R) : Module.Dual R R[X] :=
  Polynomial.lsum fun n => LinearMap.toSpanSingleton R R (a n)

private lemma fromValues_X (a : ℕ → R) (n : ℕ) : fromValues R a (X ^ n) = a n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow]; simp [fromValues, Polynomial.lsum_apply,
    Polynomial.sum_monomial_index]

/-- **Interleaving the two halves of the graded dual.** An even functional and an odd
functional on the squared generator give a single functional on the polynomial algebra:
their values on the $n$th power are read in degrees $2n$ and $2n+1$, respectively.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290, for the odd-degree splitting.
The evaluation on arbitrary polynomials extends the marked monomial formula by linearity. -/
def functional (z : Model R) : Module.Dual R R[X] := fromValues R fun n =>
  if n % 2 = 0 then z.fst.val (X ^ (n / 2)) else z.snd.val (X ^ (n / 2))

lemma functional_even (z : Model R) (n : ℕ) : functional R z (X ^ (2 * n)) = z.fst.val (X ^ n) := by
  rw [functional, fromValues_X]; simp

lemma functional_odd (z : Model R) (n : ℕ) :
    functional R z (X ^ (2 * n + 1)) = z.snd.val (X ^ n) := by
  rw [functional, fromValues_X]; simp [Nat.add_div]

lemma functional_injective : Function.Injective (functional R) := by
  intro a b h; apply TrivSqZeroExt.ext <;> apply Subtype.ext <;> apply dual_ext R <;> intro n
  · rw [← functional_even, ← functional_even, h]
  · rw [← functional_odd, ← functional_odd, h]

private def part (f : Module.Dual R R[X]) (k : ℕ) : Full R :=
  toConv (fromValues R fun n => f (X ^ (2 * n + k)))

/-- **The odd-coordinate description captures exactly the graded dual.** Interleaving is
injective and its image consists of exactly the linear functionals vanishing on every power
of sufficiently high degree. No completed product of degreewise duals is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed pp. 290–291. The image test spells
out the finite-support convention in the graded dual. -/
theorem range_functional (f : Module.Dual R R[X]) :
    (∃ z, functional R z = f) ↔ ∃ N : ℕ, ∀ n, N < n → f (X ^ n) = 0 := by
  constructor
  · rintro ⟨z, rfl⟩; obtain ⟨a, ha⟩ := z.fst.property; obtain ⟨b, hb⟩ := z.snd.property
    refine ⟨2 * max a b + 1, fun n hn => ?_⟩; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [functional_even]; apply ha; omega
    · rw [functional_odd]; apply hb; omega
  · rintro ⟨N, hN⟩
    have hm (k : ℕ) : part R f k ∈ finiteDual R :=
      ⟨N, fun n hn => (fromValues_X ..).trans (hN (2 * n + k) (by omega))⟩
    let z : Model R := ⟨⟨_, hm 0⟩, ⟨_, hm 1⟩⟩
    refine ⟨z, ?_⟩; apply WithConv.toConv_injective (A := Module.Dual R R[X])
    apply dual_ext R; intro n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (functional_even R z k).trans (fromValues_X ..)
    · exact (functional_odd R z k).trans (fromValues_X ..)

private abbrev blockPair (f g : Full R) : Block R →ₗ[R] R :=
  (LinearMap.mul' R R).comp (TensorProduct.map f.ofConv g.ofConv)

def tensorRead (f g : Model R) : Square R →ₗ[R] R where
  toFun v := blockPair R f.fst g.fst v.re + blockPair R f.snd g.fst v.imI +
    blockPair R f.fst g.snd v.imJ + blockPair R f.snd g.snd v.imK
  map_add' a b := by simp [blockPair]; abel
  map_smul' r v := by simp [blockPair, mul_add]

lemma left_even (m : ℕ) : left R ^ (2 * m) =
    algebraMap (Block R) (Square R) ((X ^ m : R[X]) ⊗ₜ[R] 1) := by
  have h : left R ^ 2 = algebraMap (Block R) (Square R) (U R) := by
    rw [pow_two]; apply QuaternionAlgebra.ext <;> simp [left, U, QuaternionAlgebra.algebraMap_eq]
  rw [pow_mul, h, ← map_pow]; simp [U, Algebra.TensorProduct.tmul_pow]

lemma right_even (m : ℕ) : right R ^ (2 * m) =
    algebraMap (Block R) (Square R) (1 ⊗ₜ[R] (X ^ m : R[X])) := by
  have h : right R ^ 2 = algebraMap (Block R) (Square R) (V R) := by
    rw [pow_two]; apply QuaternionAlgebra.ext <;> simp [right, V, QuaternionAlgebra.algebraMap_eq]
  rw [pow_mul, h, ← map_pow]; simp [V, Algebra.TensorProduct.tmul_pow]

lemma koszul_swap (i j : ℕ) : right R ^ j * left R ^ i =
    if i % 2 = 1 ∧ j % 2 = 1 then -(left R ^ i * right R ^ j) else left R ^ i * right R ^ j := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp only [pow_succ (left R), pow_succ (right R), left_even, right_even] <;>
    apply QuaternionAlgebra.ext <;>
    simp [QuaternionAlgebra.algebraMap_eq, left, right, Algebra.TensorProduct.tmul_mul_tmul,
      Nat.add_mod, mul_comm]

lemma tensorRead_pure (f g : Model R) (i j : ℕ) :
    tensorRead R f g (left R ^ i * right R ^ j) =
      functional R f (X ^ i) * functional R g (X ^ j) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' j <;>
    simp only [pow_succ (left R), pow_succ (right R), left_even, right_even, functional_even,
      functional_odd] <;> simp [QuaternionAlgebra.algebraMap_eq, left, right, tensorRead, blockPair,
        Algebra.TensorProduct.tmul_mul_tmul]

theorem product_power (f g : Model R) (n : ℕ) : functional R (f * g) (X ^ n) =
    tensorRead R f g (signedDiagonal R (X ^ n)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [functional_even, even_power]
    simp only [tensorRead, LinearMap.coe_mk, AddHom.coe_mk, QuaternionAlgebra.algebraMap_eq,
      map_zero, add_zero]; rfl
  · rw [functional_odd, odd_power]
    simp only [tensorRead, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, add_zero]
    exact add_comm ((f.fst.val * g.snd.val) (X ^ k)) ((f.snd.val * g.fst.val) (X ^ k))

/-- **Transposing the odd primitive coproduct gives dual-number multiplication.**
Pairing two interleaved functionals against the signed coproduct of any polynomial gives
exactly the functional of their product as dual numbers. Two odd parts consequently have
zero product, while an even and an odd part multiply by ordinary divided power convolution.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290. -/
theorem product_functional (f g : Model R) : functional R (f * g) =
    (tensorRead R f g).comp (signedDiagonal R).toLinearMap := by
  apply WithConv.toConv_injective (A := Module.Dual R R[X]); apply dual_ext R
  exact product_power R f g

private def collect (f : Model R) : finiteDual R :=
  ⟨toConv (functional R f), (range_functional R _).mp ⟨f, rfl⟩⟩

private def collectLinear : Model R →ₗ[R] finiteDual R where
  toFun := collect R
  map_add' a b := by
    apply Subtype.ext; apply dual_ext R; intro n
    change functional R (a + b) (X ^ n) = functional R a (X ^ n) + functional R b (X ^ n)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp only [functional_even, functional_odd] <;> rfl
  map_smul' c a := by
    apply Subtype.ext; apply dual_ext R; intro n
    change functional R (c • a) (X ^ n) = c • functional R a (X ^ n)
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp only [functional_even, functional_odd] <;> rfl

private def collectEquiv : Model R ≃ₗ[R] finiteDual R := LinearEquiv.ofBijective (collectLinear R)
  ⟨fun a b h => functional_injective R (congrArg (fun z : finiteDual R => z.val.ofConv) h), by
    intro z; obtain ⟨f, h⟩ := (range_functional R z.val.ofConv).mpr z.property
    exact ⟨f, Subtype.ext (congrArg toConv h)⟩⟩

/-- **When two vanishes, odd and even primitive convolution agree.** If $2=0$ in the
coefficient ring, collecting the even and odd components gives an algebra isomorphism to
the ordinary primitive polynomial's restricted dual. On the underlying functionals it
preserves every value, not only the value on the primitive generator.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.11, printed p. 290. -/
def characteristicTwo (h : (2 : R) = 0) : Model R ≃ₐ[R] finiteDual R :=
  AlgEquiv.ofLinearEquiv (collectEquiv R) (by
    apply Subtype.ext; apply dual_ext R; intro n
    change functional R 1 (X ^ n) = (1 : Full R) (X ^ n)
    rw [← reader_zero, reader_power]; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [functional_even]; change (1 : Full R) (X ^ k) = _; rw [← reader_zero, reader_power]; simp
    · rw [functional_odd]; change (0 : R) = _; simp) (by
    intro a b; apply Subtype.ext; apply dual_ext R; intro n
    change functional R (a * b) (X ^ n) = ((collect R a).val * (collect R b).val) (X ^ n)
    rw [product_power, signedDiagonal, aeval_X_pow, conv_power]
    have ht : (2 : Block R) = 0 := (map_ofNat (algebraMap R (Block R)) 2).symm.trans
      ((congrArg (algebraMap R (Block R)) h).trans (map_zero _))
    have neg : (-1 : Block R) = 1 := neg_eq_iff_add_eq_zero.mpr ((one_add_one_eq_two).trans ht)
    have commute : Commute (left R) (right R) := by
      change left R * right R = right R * left R
      apply QuaternionAlgebra.ext <;> simp [left, right, neg]
    rw [commute.add_pow', map_sum]; apply Finset.sum_congr rfl; intro ij _
    rw [map_nsmul, tensorRead_pure]; rfl)

lemma characteristicTwo_apply (h : (2 : R) = 0) (a : Model R) (p : R[X]) :
    (characteristicTwo R h a).val p = functional R a p := by rfl

end PrimitivePolynomialDual.Odd
