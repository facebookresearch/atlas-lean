/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Haar energies on binary prefixes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3, Proposition 7.16, pp. 227–228. Vadhan uses prefix hybrids to relate computational
indistinguishability to next-bit prediction. The quadratic decomposition and its finite
information projections are separate, unconditional statements proved here.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace PrefixEnergyDecomposition

variable {n k t : ℕ}
local notation "Word" n => Fin n → Bool
local notation "Mass" n => (Fin n → Bool) → ℝ

/-- **Sum the two children.** For a real mass table on `n+1` bits this gives its marginal on
its first `n` bits. Signed tables are allowed for bilinear identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, pp. 227–228, uses prefix marginals. This is their finite sum. -/
noncomputable def parent (p : Mass(n + 1)) (x : Word n) : ℝ :=
  p (Fin.snoc x false) + p (Fin.snoc x true)

/-- **Haar increment at one node.** Subtract the false-child mass from the true-child mass;
this is a signed mass, not a conditional bit bias divided by the probability of its prefix.
In particular a zero-mass prefix of a probability law requires no special convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Proposition 7.16, pp. 227–228, uses prefix hybrids. This unnormalized detail coefficient
and its use for quadratic energy are introduced here. -/
noncomputable def detail (p : Mass(n + 1)) (x : Word n) : ℝ :=
  p (Fin.snoc x true) - p (Fin.snoc x false)

/-- **Prefix mass after removing a suffix.** Starting with `k+t` bits, sum over the final `t`
successive binary choices, leaving the `k`-bit prefix table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, p. 228, uses the true marginal on the retained prefix. This recursion implements
summation over the discarded bits. -/
noncomputable def marginal (k : ℕ) : (t : ℕ) → (Mass(k + t)) → Mass k
  | 0, p => p
  | t + 1, p => marginal k t (parent p)

/-- **Real-prefix, uniform-suffix hybrid.** Spread the marginal mass of each `k`-bit prefix
uniformly over its `2^t` descendants. This operates on masses, not likelihood ratios.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Proposition 7.16, p. 228, uses exactly this hybrid on a law. Here it is extended linearly
to test mass tables as well. -/
noncomputable def hybrid (k t : ℕ) (p : Mass(k + t)) (x : Word(k + t)) : ℝ :=
  marginal k t p (x ∘ Fin.castAdd t) / 2 ^ t

/-- **Uniform likelihood pairing.** For real masses `p,q` on `n` bits, pair their likelihood
ratios relative to uniform: the resulting inner product is `2^n` times the sum of `p(x)q(x)`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, pp. 227–228, motivates the hybrids; this Hilbert-space pairing and its Haar decomposition
are finite algebraic results proved here. -/
noncomputable def pair (p q : Mass n) : ℝ := 2 ^ n * ∑ x, p x * q x

private theorem split_sum (F : (Word(n + 1)) → ℝ) :
    (∑ x, F x) = ∑ x : Word n, (F (Fin.snoc x false) + F (Fin.snoc x true)) := by
  let E := (Equiv.prodComm (Word n) Bool).trans (Fin.snocEquiv fun _ => Bool)
  rw [← E.sum_comp F, Fintype.sum_prod_type]; simp only [E, Fintype.sum_bool]
  apply sum_congr rfl; intro x _; exact add_comm ..

private theorem total (p : Mass(k + t)) : (∑ x, marginal k t p x) = ∑ x, p x := by
  induction t with
  | zero => rfl
  | succ t ih => exact (ih (parent p)).trans (split_sum p).symm

/-- **One-step polarized Pythagorean identity.** The full pairing on `n+1` bits is the pairing
at depth `n` plus the sum of the products of the two signed child imbalances, weighted by
`2^n`. Setting `q=p` makes every added term nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, p. 228, telescopes acceptance differences. The quadratic and bilinear refinement is
proved here by splitting each parent into its two children. -/
theorem pairing_step (p q : Mass(n + 1)) : pair p q =
    pair (parent p) (parent q) + pair (detail p) (detail q) := by
  unfold pair
  rw [split_sum (F := fun x => p x * q x), ← mul_add, ← sum_add_distrib, pow_succ, mul_assoc,
    mul_sum]
  congr 1
  apply sum_congr rfl; intro x _; unfold parent detail; ring

/-- **Detail pairing past depth `k`.** For masses on `k+t` bits this is the sum over the last
`t` levels. A node of depth `j` contributes `2^j` times the product of the two child imbalances
of the prefix marginals there. When the two arguments agree this is a sum of squares.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Proposition 7.16, pp. 227–228. This Haar detail sum is not a bound on prediction
advantage from the book. -/
noncomputable def tail (k : ℕ) : (t : ℕ) → (Mass(k + t)) → (Mass(k + t)) → ℝ
  | 0, _, _ => 0
  | t + 1, p, q => tail k t (parent p) (parent q) + pair (detail p) (detail q)

/-- **Exact energy remaining at a cutoff.** At depth `k`, the full pairing of two length-`k+t`
mass tables is its prefix pairing plus the entire tail detail sum. For a probability law paired
with itself, the tail is exactly the increase in chi-square divergence from this cutoff.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, p. 228, uses cutoff hybrids. This identity is exact rather than a triangle bound on
successive hybrids. -/
theorem decomposition (p q : Mass(k + t)) :
    pair p q = pair (marginal k t p) (marginal k t q) + tail k t p q := by
  induction t with
  | zero => simp [marginal, tail]
  | succ t ih => rw [pairing_step, ih]; simp [marginal, tail, add_assoc]

private theorem hybrid_children (p : Mass(k + (t + 1))) (x : Word(k + t)) (b : Bool) :
    hybrid k (t + 1) p (Fin.snoc x b) = hybrid k t (parent p) x / 2 := by
  simp only [hybrid, marginal, Fin.snoc_comp_castAdd, pow_succ]; ring

private theorem residual (p q : Mass(k + t)) :
    pair (p - hybrid k t p) (q - hybrid k t q) = tail k t p q := by
  induction t with
  | zero => simp [hybrid, marginal, tail, pair, Pi.sub_apply]
  | succ t ih =>
    have par (a : Mass(k + (t + 1))) : parent (a - hybrid k (t + 1) a) =
        parent a - hybrid k t (parent a) := by
      funext x; simp only [parent, Pi.sub_apply, hybrid_children]; ring
    have det (a : Mass(k + (t + 1))) : detail (a - hybrid k (t + 1) a) = detail a := by
      funext x; simp only [detail, Pi.sub_apply, hybrid_children]; ring
    rw [pairing_step, par, par, det, det, ih, tail]

private theorem root (p : Mass(0 + t)) (x : Word 0) : marginal 0 t p x = ∑ y, p y := by
  have e := total (k := 0) (t := t) p
  rw [Fintype.sum_unique] at e
  exact (congrArg (marginal 0 t p) (Subsingleton.elim x _)).trans e

/-- **Chi-square as binary Haar energy.**
For a normalized nonnegative mass table on `t` bits, the uniform mean of `(2^t p−1)^2` is exactly
its full sum of squared prefix imbalances. The root (constant likelihood) contributes zero and
zero-probability branches need no division. Nonnegativity of $p$ is not used by the proof; the
identity holds for every real table of total mass one, and it is kept because $p$ is a
probability law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, pp. 227–228, supplies the real-prefix hybrids. The chi-square identity here is not stated
by Proposition 7.16. -/
theorem chi_square (p : Mass(0 + t)) (_hp : ∀ x, 0 ≤ p x) (h : ∑ x, p x = 1) :
    (𝔼 x, ((2 : ℝ) ^ t * p x - 1) ^ 2) = tail 0 t p p := by
  rw [← residual]; unfold pair
  have hh (x : Word(0 + t)) : hybrid 0 t p x = 1 / 2 ^ t := by simp [hybrid, root, h]
  simp only [Pi.sub_apply, hh, Nat.zero_add]
  rw [expect]; simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.zero_add, Nat.cast_pow, Nat.cast_ofNat, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_pow,
    NNRat.cast_ofNat, mul_sum]
  apply sum_congr rfl; intro x _
  field_simp

private theorem dual (p q : Mass(k + t)) : tail k t p q ^ 2 ≤ tail k t p p * tail k t q q := by
  let u := p - hybrid k t p; let v := q - hybrid k t q
  rw [← residual, ← residual, ← residual]
  change ((2 : ℝ) ^ (k + t) * ∑ x, u x * v x) ^ 2 ≤ _
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  simp only [sq] at h
  unfold pair
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ((2 : ℝ) ^ (k + t)))]

private theorem projection (p q : Mass(k + t)) :
    pair (hybrid k t p) q = pair (marginal k t p) (marginal k t q) := by
  induction t with
  | zero => simp [hybrid, marginal, pair]
  | succ t ih =>
    have hpar : parent (hybrid k (t + 1) p) = hybrid k t (parent p) := by
      funext x; simp only [parent, hybrid_children]; ring
    have hdet : detail (hybrid k (t + 1) p) = 0 := by
      funext x; simp [detail, hybrid_children]
    rw [pairing_step, hpar, hdet, ih]; simp [pair, marginal]

private theorem same (p : Mass(k + t)) : marginal k t (hybrid k t p) = marginal k t p := by
  induction t with
  | zero => funext x; simp [hybrid, marginal]
  | succ t ih =>
    have hp : parent (hybrid k (t + 1) p) = hybrid k t (parent p) := by
      funext x; simp only [parent, hybrid_children]; ring
    simp only [marginal, hp]; exact ih (parent p)

/-- **Orthogonal projection.** Under the uniform likelihood inner product, the real-prefix,
uniform-suffix hybrid of one mass is orthogonal to all discarded detail of another. Its
pairing against the full second table depends only on the two retained prefix marginals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Proposition 7.16, p. 228, uses the prefix hybrid. Its exact orthogonality in the finite
uniform L² geometry is established here. -/
theorem orthogonal (p q : Mass(k + t)) : pair (hybrid k t p) (q - hybrid k t q) = 0 ∧
    pair (hybrid k t p) q = pair (marginal k t p) (marginal k t q) := by
  have hcomm {a : ℕ} (f g : Mass a) : pair f g = pair g f := by simp [pair, mul_comm]
  refine ⟨?_, projection p q⟩
  have hsub (a b c : Mass(k + t)) : pair a (b - c) = pair a b - pair a c := by
    simp [pair, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [hsub, projection p q, hcomm (hybrid k t p) (hybrid k t q), projection q (hybrid k t p)]
  rw [same, hcomm]; ring

/-- **Test bias and its exact signed details after stopping.** For any statistic `T` on the full
word, put `q(x)=T(x)/2^(k+t)`. Replacing a law `p` by its depth-`k` hybrid changes the test
expectation by exactly the sum of products of their matching discarded Haar details. The square
of this signed bias is bounded by the product of the two discarded energies. Tests need not be
Boolean; disjoint or cancelling details can give zero bias despite positive energy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Proposition 7.16, pp. 227–228, bounds distinguishing advantage via a next-bit predictor.
The signed inner-product identity and the energy bound are local. -/
theorem test_tail (p T : Mass(k + t)) :
    let q x := T x / (2 : ℝ) ^ (k + t)
    let bias := (∑ x, p x * T x) - ∑ x, hybrid k t p x * T x
    bias = tail k t p q ∧ bias ^ 2 ≤ tail k t p p * tail k t q q := by
  intro q bias
  have eq (a : Mass(k + t)) : pair a q = ∑ x, a x * T x := by
    simp only [pair, mul_sum, q]; apply sum_congr rfl; intro x _; field_simp
  have hb : bias = tail k t p q := by
    dsimp only [bias]; rw [← eq, ← eq, projection, decomposition p q]; ring
  exact ⟨hb, hb ▸ dual p q⟩

/-- **A genuine prefix marginal.** For a full signed mass table and a particular `k`-bit
prefix, the recursive marginal sums exactly the leaves extending that prefix. Thus `hybrid`
uses the original prefix law, without an independence assumption on the bits of the true law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, p. 228, retains the actual prefix. The fiber sum identifies that marginal in the finite
energy construction here. -/
theorem marginal_eq (p : Mass(k + t)) (v : Word k) : marginal k t p v =
    ∑ w : Word(k + t), if w ∘ Fin.castAdd t = v then p w else 0 := by
  classical
  induction t with
  | zero => simp [marginal]
  | succ t ih =>
    rw [marginal, ih]
    refine Eq.trans ?_ (split_sum (n := k + t)
      (fun w => if w ∘ Fin.castAdd (t + 1) = v then p w else 0)).symm
    apply sum_congr rfl; intro x _
    by_cases h : x ∘ Fin.castAdd t = v <;> simp [parent, h]

/-- **Chi-square gained between two prefix depths.** For a normalized mass `p`, compute Pearson's
chi-square as the uniform mean squared difference of its likelihood from one. Its value at
full length `k+t` minus its value for the `k`-bit marginal equals the sum of the omitted detail
energies. The bound holds with equality also for `k=0` or `t=0`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, pp. 227–228, contrasts adjacent hybrids for tests. This is a quadratic identity for true
prefix marginals, not a computational advantage claim. -/
theorem chi_gain (p : Mass(k + t)) (h : ∑ x, p x = 1) :
    (𝔼 x, ((2 : ℝ) ^ (k + t) * p x - 1) ^ 2) -
      (𝔼 v, ((2 : ℝ) ^ k * marginal k t p v - 1) ^ 2) = tail k t p p := by
  have expand {a : ℕ} (q : Mass a) (hq : ∑ x, q x = 1) :
      (𝔼 x, ((2 : ℝ) ^ a * q x - 1) ^ 2) = pair q q - 1 := by
    have ep (x : Word a) : ((2 : ℝ) ^ a * q x - 1) ^ 2 =
        (2 ^ a) ^ 2 * (q x * q x) - (2 * 2 ^ a) * q x + 1 := by ring
    simp only [expect, ep, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, mul_one, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat, pair]
    field_simp; ring
  rw [expand p h, expand _ ((total p).trans h), decomposition (k := k) (t := t) p p]; ring

end PrefixEnergyDecomposition
