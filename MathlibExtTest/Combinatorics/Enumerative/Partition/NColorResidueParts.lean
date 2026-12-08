/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.NColorResidueParts

namespace MetaMathlibExt

open PowerSeries
open scoped PowerSeries.WithPiTopology

-- The empty partition has no marked parts, even for the predicate selecting every size.
example : (∑ s ∈ nColorPartitions 0, (s.filter fun _ => True).card) = 0 := by
  decide

-- At weight four, sizes one and four are marked. The four ones in one partition count four times.
example : (∑ s ∈ nColorPartitions 4, (s.filter fun p => p.1 % 3 = 1).card) = 15 := by
  decide +kernel

-- The three colored multisets of shape 2+2 contribute six; 2+1+1 contributes two more.
example : (∑ s ∈ nColorPartitions 4, (s.filter fun p => p.1 % 3 = 2).card) = 8 := by
  decide +kernel

-- The odd-part count includes odd parts in mixed-parity partitions.
example : (∑ s ∈ nColorPartitions 4, (s.filter fun p => Odd p.1).card) = 14 := by
  decide +kernel

example (r k : ℕ) (hk : 0 < k) (hkr : k < r) :
    ∑' m : ℕ, ((r * m + k : ℕ) : ℚ⟦X⟧) * X ^ (r * m + k) * (1 - X ^ (r * m + k))⁻¹ =
      (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ nColorPartitions n, (s.filter fun p => p.1 % r = k).card : ℕ) : ℚ) :=
  nColor_partsModEq_generatingFunction r k hk hkr

example :
    ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹ =
      (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n =>
          ((∑ s ∈ nColorPartitions n, (s.filter fun p => Odd p.1).card : ℕ) : ℚ) :=
  nColor_oddParts_generatingFunction

end MetaMathlibExt
