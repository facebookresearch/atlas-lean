/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MaximumRegisterOverlapLaw
import Mathlib.Tactic.NormNum

/-!
# Exhaustive shared-table checks with two-bit words

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.3, pp. 66–67, motivates finite hashing. These examples concern
maximum registers rather than the hash-table collision analysis or signed frequency counters.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MaximumRegisterOverlapLawTest

open Finset MathlibExt.Probability.MaximumRegisterOverlapLaw

/-- **One shared key changes the law.** With three keys and two-bit words, the two streams
have distinct sets $\{0,1\}$ and $\{1,2\}$. On a shared table the respective cutoff events
at zero and one occur together on twelve of sixty-four tables. On two independent tables
the mass is only $9/64$. Extra occurrences in either stream do not affect its maximum.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 3.6, pp. 75–76, studies a different stream statistic. These
shared-versus-independent table counts are finite diagnostics of the maximum operation. -/
theorem three_keys :
    let W := Fin 2 → Bool
    let T := Fin 3 → W
    let U := fun h : T ↦ reg (leading 2) ({0,1} : Finset (Fin 3)) h ≤ 0
    let V := fun h : T ↦ reg (leading 2) ({1,2} : Finset (Fin 3)) h ≤ 1
    #{h : T | U h ∧ V h} = 12 ∧ prob (fun h : T ↦ U h ∧ V h) = 3/16 ∧
      prob (fun z : T × T ↦ U z.1 ∧ V z.2) = 9/64 ∧
      ∀ h : T, reg (leading 2) ([1,0,1,0] : List (Fin 3)).toFinset h =
        reg (leading 2) ([0,1] : List (Fin 3)).toFinset h := by
  intro W T U V
  have huv : #{h : T | U h ∧ V h} = 12 := by decide +kernel
  have hu : #{h : T | U h} = 16 := by decide +kernel
  have hv : #{h : T | V h} = 36 := by decide +kernel
  have ht : Fintype.card T = 64 := by decide +kernel
  refine ⟨huv,?_,?_,?_⟩
  · rw [prob,huv,ht]; norm_num
  · have he : univ.filter (fun z : T × T ↦ U z.1 ∧ V z.2) =
        (univ.filter U) ×ˢ (univ.filter V) := by ext; simp
    rw [prob,he,card_product,hu,hv,Fintype.card_prod,ht]; norm_num
  · intro h; apply (stream ..).2; decide

/-- **Saturation and empty register.** For two bits, the all-zero word has rank two and
the CDF jumps from $3/4$ to one there. No key gives register zero, not an undefined maximum.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.3, pp. 66–67, considers finite hash outputs. This check fixes
the finite-word saturation and empty-stream convention used here. -/
theorem endpoints : leading 2 (fun _ ↦ false) = 2 ∧
    prob (fun x ↦ leading 2 x ≤ 1) = 3/4 ∧ prob (fun x ↦ leading 2 x ≤ 2) = 1 ∧
      ∀ h : Fin 3 → Fin 2 → Bool, reg (leading 2) ∅ h = 0 := by
  refine ⟨by decide,?_,?_,fun _ ↦ rfl⟩ <;> norm_num [leading_cdf]

end MaximumRegisterOverlapLawTest
