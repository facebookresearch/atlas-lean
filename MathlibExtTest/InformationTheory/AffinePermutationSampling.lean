/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.AffinePermutationSampling
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Bucket and triple checks for nonzero slopes

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65, give the
all-slope pair law. The small fields and without-replacement diagnostics are computed here.
-/

open Finset MathlibExt.InformationTheory.AffinePermutationSampling

namespace MathlibExtTest.AffinePermutationSampling

/-- **Two buckets and two competing triples over five elements.** The small bucket is
$\{0,1\}$. At distinct inputs the small-small probability is $2/20$ rather than $4/25$
with replacement; the small-large probability is $6/20$ rather than $6/25$. Of the twenty affine
seeds, exactly one maps $(0,1,2)$
to $(1,3,0)$ and none maps it to $(1,3,2)$. Two full permutations realize the latter triple.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.2, Proposition 3.24, p. 65, deals with all slopes at two
inputs. These finite counts for the nonzero-slope subfamily are checked here. -/
public theorem five_elements :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F := ZMod 5
    let g (x : F) := decide (x = 0 ∨ x = 1)
    (univ.filter fun s : Fˣ × F ↦ g (perm s 0) ∧ g (perm s 1)).card = 2 ∧
    (univ.filter fun s : Fˣ × F ↦ g (perm s 0) ∧ ¬g (perm s 1)).card = 6 ∧
    (univ.filter fun s : Fˣ × F ↦ perm s 0 = 1 ∧ perm s 1 = 3 ∧ perm s 2 = 0).card = 1 ∧
    (univ.filter fun s : Fˣ × F ↦ perm s 0 = 1 ∧ perm s 1 = 3 ∧ perm s 2 = 2).card = 0 ∧
    (univ.filter fun f : Equiv.Perm F ↦ f 0 = 1 ∧ f 1 = 3 ∧ f 2 = 2).card = 2 := by
  intro _ F g
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simpa [F, ZMod.card] using (triple_comparison (F := F) (x := 0) (y := 1) (z := 2)
    (u := 1) (v := 3) (w := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).1

example : Function.Bijective (@perm (ZMod 2) _) := small_fields.mpr (by rw [ZMod.card]; decide)

end MathlibExtTest.AffinePermutationSampling
