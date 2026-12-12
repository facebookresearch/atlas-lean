/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlder

/-!
# Natural residue representatives for fixed-perimeter partition counts

## References

- Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of Alder-Type
  Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024), Article A102,
  p. 4, Equation (7). https://doi.org/10.5281/zenodo.14339765
-/

namespace MetaMathlibExt

/-- **Counting via nonnegative remainders.** If $0 < a$ and $2a < d+3$, the count of partitions
of perimeter $n$ into parts congruent to $\pm a$ modulo $d+3$ can be computed by keeping just
those partitions whose parts have natural remainders $a$ or $d+3-a$. -/
public theorem perimeterPMResidueCount_eq_card_filter_mod {d a n : ℕ}
    (ha : 0 < a) (had : 2 * a < d + 3) :
    perimeterPMResidueCount d a n =
      ((fixedPerimeterPartitions n).filter fun s =>
        ∀ x ∈ s, x % (d + 3) = a ∨ x % (d + 3) = d + 3 - a).card := by
  unfold perimeterPMResidueCount
  congr 1
  ext s
  have han : a ≤ d + 3 := by omega
  have hpos : (a : ℤ) % (d + 3) = a := Int.emod_eq_of_lt (by omega) (by omega)
  have hneg : -(a : ℤ) % (d + 3) = ((d + 3 - a : ℕ) : ℤ) := by
    rw [← Int.sub_emod_left, Int.emod_eq_of_lt (by omega) (by omega), Int.natCast_sub han]
    rfl
  have hmod (x : ℕ) : (x : ℤ) % (d + 3) = ((x % (d + 3) : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_add]
    rfl
  simp only [Finset.mem_filter, Int.ModEq, hpos, hneg, hmod, Int.natCast_inj]

end MetaMathlibExt
