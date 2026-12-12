/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Generalized Frobenius partitions with bounded repetitions

A generalized Frobenius partition of `n` has two nonincreasing rows of nonnegative integers,
with the same length. The weight `n` is the length plus the sum of the two rows. For `k : ℕ`,
the count in this module bounds the multiplicity of each entry by `k` in each row.

## References

* Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4 Repetitions*,
  INTEGERS 25 (2025), Article A17, pp. 1–17, Section 1 (definition of `φ_k(n)`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Frobenius partitions with at most $k$ repetitions.** For natural numbers $k$ and $n$,
$\varphi_k(n)$ is the number of generalized Frobenius partitions of $n$ in which each integer
appears at most $k$ times in each row. Concretely, $\varphi_k(n)$ is the number of pairs of
functions $m_1, m_2 \colon \{0, 1, \dots, n\} \to \{0, 1, \dots, k\}$ with
$\sum_i m_1(i) = \sum_i m_2(i)$ and $\sum_i (i + 1)\, m_1(i) + \sum_i i\, m_2(i) = n$.

Here a generalized Frobenius partition of $n$ is a two-rowed array of nonnegative integers with
$r$ columns, both rows nonincreasing, whose entries sum to $n - r$; its entries are at most $n$,
and $m_1(i)$, $m_2(i)$ count how often $i$ appears in the top and bottom rows.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Section 1 (definition of `φ_k(n)`, after
Andrews). -/
public def frobeniusPartitionRepCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin (n + 1) → Fin (k + 1)) × (Fin (n + 1) → Fin (k + 1)))).filter
    fun p => ∑ i : Fin (n + 1), (p.1 i : ℕ) = ∑ i : Fin (n + 1), (p.2 i : ℕ) ∧
      ∑ i : Fin (n + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (n + 1), (p.2 i : ℕ) * (i : ℕ) = n).card

end

end MetaMathlibExt
