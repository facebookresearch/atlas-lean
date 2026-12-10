/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import MathlibExt.Analysis.Series.BaseAdicMultiples

/-!
# Parametric 3-adic multisection of a series

For a complex parameter $q$ and a sequence of complex coefficients, the base-three identity
assumes summability of the two nonmultiple families with weights $q^j$ and the multiple family
with weights $q^j(q-1)$, all over $j \ge 0$ and $n \ge 1$. These hypotheses make the
summability in the paper's sum form explicit. Combining the two nonzero residues into one
finite index gives the summability hypothesis of the general base theorem.

## References

* Christophe Vignat and Michael Milgram, *Curious Multisection Identities by Index Factorization*,
  Journal of Integer Sequences 27 (2024), Article 24.5.5, pp. 1–37. Corollary 6, equation (40),
  in the sum form of Section 2, equation (24).
* `MathlibExt.Analysis.Series.BaseAdicMultiples`,
  `MetaMathlibExt.tsum_baseAdic_parametric_multisection`.
-/

namespace MetaMathlibExt

/-- **Parametric 3-adic multisection of a series.** Let $q$ be a complex number and let
$(b_m)_{m \ge 1}$ be a sequence of complex numbers such that the three families
$q^j b_{(3n-1) 3^j}$, $q^j b_{(3n-2) 3^j}$ and $q^j (q - 1) b_{3n \cdot 3^j}$, each indexed by
the pairs $(j, n)$ with $j \ge 0$ and $n \ge 1$, are summable. Then
$$\sum_{j \ge 0,\, n \ge 1} \Bigl( q^j \bigl( b_{(3n-1) 3^j} + b_{(3n-2) 3^j} \bigr) -
q^j (q - 1) b_{3n \cdot 3^j} \Bigr) = \sum_{m \ge 1} b_m.$$

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Corollary 6, first display in sum form (`jis-2024-24.5.5-cor-6`). -/
public theorem tsum_threeAdic_parametric_multisection (q : ℂ) (b : ℕ → ℂ)
    (h₂ : Summable fun x : ℕ × ℕ => q ^ x.1 * b ((3 * x.2 + 2) * 3 ^ x.1))
    (h₁ : Summable fun x : ℕ × ℕ => q ^ x.1 * b ((3 * x.2 + 1) * 3 ^ x.1))
    (h₃ : Summable fun x : ℕ × ℕ => q ^ x.1 * (q - 1) * b ((3 * x.2 + 3) * 3 ^ x.1)) :
    ∑' x : ℕ × ℕ, (q ^ x.1 * (b ((3 * x.2 + 2) * 3 ^ x.1) + b ((3 * x.2 + 1) * 3 ^ x.1))
        - q ^ x.1 * (q - 1) * b ((3 * x.2 + 3) * 3 ^ x.1))
      = ∑' m : ℕ, b (m + 1) := by
  have hres₂ (n : ℕ) : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  have hres₁ (n : ℕ) : 3 * (n + 1) - 2 = 3 * n + 1 := by omega
  have hmul (n : ℕ) : 3 * (n + 1) = 3 * n + 3 := Nat.mul_succ 3 n
  let f (x : ℕ × ℕ × Fin 2) :=
    q ^ x.1 * b ((3 * (x.2.1 + 1) - (x.2.2 + 1)) * 3 ^ x.1)
  -- The two nonzero residues are two disjoint copies of the exponent/block index.
  let e : (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ ℕ × ℕ × Fin 2 :=
    (Equiv.sumCongr (Equiv.prodUnique (ℕ × ℕ) (Fin 1)).symm
        (Equiv.prodUnique (ℕ × ℕ) (Fin 1)).symm).trans <|
      (Equiv.prodSumDistrib (ℕ × ℕ) (Fin 1) (Fin 1)).symm.trans <|
        ((Equiv.refl (ℕ × ℕ)).prodCongr finSumFinEquiv).trans (Equiv.prodAssoc ℕ ℕ (Fin 2))
  have hlow : Summable f := by
    refine e.summable_iff.mp (Summable.sum (f ∘ e) ?_ ?_)
    · change Summable fun x : ℕ × ℕ => q ^ x.1 * b ((3 * (x.2 + 1) - 1) * 3 ^ x.1)
      simpa only [hres₂] using h₂
    · change Summable fun x : ℕ × ℕ => q ^ x.1 * b ((3 * (x.2 + 1) - 2) * 3 ^ x.1)
      simpa only [hres₁] using h₁
  have htop : Summable fun x : ℕ × ℕ =>
      q ^ x.1 * (q - 1) * b (3 * (x.2 + 1) * 3 ^ x.1) := by
    simpa only [hmul] using h₃
  calc
    _ = ∑' x : ℕ × ℕ, (q ^ x.1 * ∑ i : Fin 2, b ((3 * (x.2 + 1) - (i + 1)) * 3 ^ x.1)
          - q ^ x.1 * (q - 1) * b (3 * (x.2 + 1) * 3 ^ x.1)) := by
      refine tsum_congr fun x => ?_
      rw [Fin.sum_univ_two]
      change _ = q ^ x.1 *
        (b ((3 * (x.2 + 1) - 1) * 3 ^ x.1) + b ((3 * (x.2 + 1) - 2) * 3 ^ x.1))
        - q ^ x.1 * (q - 1) * b (3 * (x.2 + 1) * 3 ^ x.1)
      rw [hres₂, hres₁, hmul]
    _ = _ := tsum_baseAdic_parametric_multisection 3 (by decide) q b hlow htop

end MetaMathlibExt
