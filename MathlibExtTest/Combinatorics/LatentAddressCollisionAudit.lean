/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LatentAddressCollisionAudit
import Mathlib.Tactic

/-! # Auditing a shared latent bucket law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and collisions, pp. 64, 66–67; §6.1.1, Definition 6.2, p. 169. Vadhan defines pairwise independent address functions and statistical difference. The latent-environment model and collision audit are proved here. -/

open MathlibExt.Combinatorics.LatentAddressCollisionAudit
namespace LatentAddressCollisionAuditTest
-- A shared fair environment sending each key to its own bit never generates opposite addresses.
example : batch (fun _ : Bool ↦ 1/2) (fun s b ↦ if s=b then 1 else 0) 2
    (fun i ↦ decide (i.val=0)) = 0 := by norm_num [batch,Fintype.sum_bool,Fin.prod_univ_succ]
end LatentAddressCollisionAuditTest
