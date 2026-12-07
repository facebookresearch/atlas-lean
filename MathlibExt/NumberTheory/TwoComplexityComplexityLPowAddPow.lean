/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexity
import MathlibExt.NumberTheory.TwoComplexityMax

/-!
# The complexity of a sum of two powers

The theorem `complexityL_pow_add_pow` computes the complexity of a sum of two positive
powers of the base.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive Integers", *INTEGERS* 24 (2024),
Article A109 (<https://math.colgate.edu/~integers/vol24.html>), Corollary 1.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

private theorem canBuild_mul_pow {l k n : ℕ} (h : CanBuild l k n) (d : ℕ) :
    CanBuild l (k + d) (n * l ^ d) := by
  induction d with
  | zero => simpa using h
  | succ d ih => simpa only [pow_succ, ← mul_assoc, Nat.add_succ] using ih.mul CanBuild.base

/-- For $l > 1$, if $n$ can be built from $k + 1$ copies of $l$ and $l^k < n$, then the
$l$-complexity of $n$ is exactly $k + 1$: fewer copies only build numbers at most $l^k$. -/
private theorem complexityL_eq_of_pow_lt {l k n : ℕ} (hl : 1 < l) (hb : CanBuild l (k + 1) n)
    (hlt : l ^ k < n) : complexityL l n = k + 1 := by
  apply Nat.le_antisymm (complexityL_min_le hb)
  have hspec := complexityL_spec ⟨k + 1, hb⟩
  have hmax := (canBuild_max l _ hl hspec.one_le).2 _ hspec
  exact Nat.succ_le_of_lt ((pow_lt_pow_iff_right₀ hl).mp (hlt.trans_le hmax))

/-- **The $l$-complexity of $l^m + l^{m'}$.** Write $\|n\|_l$ for the $l$-complexity of $n$.
For natural numbers $l > 1$ and $m \ge m' \ge 1$, $\|l^m + l^{m'}\|_l = m + 1$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Corollary 1. -/
public theorem complexityL_pow_add_pow (l m m' : ℕ)
    (hl : 1 < l) (h : m' ≤ m) (hm' : 1 ≤ m') :
    complexityL l (l ^ m + l ^ m') = m + 1 := by
  have hbuild := canBuild_mul_pow
    ((canBuild_max l (m - m' + 1) hl (by omega)).1.add CanBuild.base) (m' - 1)
  have hb : CanBuild l (m + 1) (l ^ m + l ^ m') := by
    convert hbuild using 1
    · omega
    · rw [add_mul, ← pow_add, ← pow_succ']
      congr 1 <;> congr 1 <;> omega
  exact complexityL_eq_of_pow_lt hl hb (Nat.lt_add_of_pos_right (pow_pos (by omega) m'))

/-- **The 2-complexity of a power of two and of a sum of two powers of two.** Write
$\|n\|_2$ for the $2$-complexity of $n$. For all natural numbers $m_1$ and $m_2$ with
$m_1 > m_2 \ge 1$, one has $\|2^{m_1}\|_2 = m_1$ and $\|2^{m_1} + 2^{m_2}\|_2 = m_1 + 1$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Lemma 3. -/
public theorem complexityL_two_pow_and_add (m1 m2 : ℕ)
    (h : m2 < m1) (hm2 : 1 ≤ m2) :
    complexityL 2 (2 ^ m1) = m1 ∧
      complexityL 2 (2 ^ m1 + 2 ^ m2) = m1 + 1 := by
  have htwo : 1 < (2 : ℕ) := by decide
  refine ⟨?_, complexityL_pow_add_pow 2 m1 m2 htwo h.le hm2⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m1 ≠ 0)
  exact complexityL_eq_of_pow_lt htwo (canBuild_max 2 (k + 1) htwo (by omega)).1
    (Nat.pow_lt_pow_succ htwo)

end MathlibExt.NumberTheory.TwoComplexityWanted
