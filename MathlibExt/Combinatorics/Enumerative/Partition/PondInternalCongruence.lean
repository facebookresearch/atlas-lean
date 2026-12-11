/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
-- The coefficient identity was proved privately as a step towards the infinite family.
import all MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountInfiniteFamily

/-! # An internal congruence for partitions with no singly occurring odd part

The generating-series proof for the infinite family already identifies these two residue
classes coefficient by coefficient. This is the separate statement of
[Sellers, Theorem 3, p. 3, proved on pp. 8–9](https://cs.uwaterloo.ca/journals/JIS/VOL27/Sellers/sellers21.pdf#page=3).
-/

namespace MetaMathlibExt

/-- **Internal congruence modulo 3 for POND partitions.** Let $\mathrm{pond}(m)$ be the number
of POND partitions of $m$. For every natural number $n$,
$\mathrm{pond}(27n + 17) \equiv \mathrm{pond}(3n + 2) \pmod{3}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 3 (`jis-2024-24.4.7-thm-3`). -/
public theorem pondCount_internal_congruence (n : ℕ) :
    pondCount (27 * n + 17) ≡ pondCount (3 * n + 2) [MOD 3] :=
  pondCount_infinite_family.internal_congruence n

end MetaMathlibExt
