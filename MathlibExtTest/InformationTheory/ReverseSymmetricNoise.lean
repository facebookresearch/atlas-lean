/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ReverseSymmetricNoise

/-!
# Binary and ternary diagnostics for replacement noise

Binary replacement is deterministic, while two all-error ternary steps still leave crossover
one half. At ternary crossover two thirds, each of the three letters is equally likely.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace ReverseSymmetricNoiseTest

open MathlibExt.InformationTheory.ReverseSymmetricNoise
open scoped ENNReal

/-- **Binary postprocessing is deterministic complementation.**
On the Boolean alphabet, replacing an input letter $x$ uniformly by a different letter gives
the point mass at its complement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.1, pp. 128–129, asks for the reduction from
$p\le1/2$ to $p\prime>1/2$, retaining deterministic polynomial-time decoding. This diagnostic
verifies that different-letter replacement on two letters is the deterministic bit flip; it
does not establish a time bound. -/
theorem binary_flip (x : Bool) : replace (by decide) x = PMF.pure (!x) := by
  apply PMF.ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  cases x <;> cases y <;> norm_num [replace, qsc_apply, PMF.pure_apply]

example (p : Set.Icc (0 : ℝ) 1) : (reverseParam (q := 2) (by decide) p).val = 1 - p.val := by
  norm_num [reverseParam]

private abbrev full : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩

example : (reverseParam (q := 3) (by decide) full).val = 1 / 2 := by norm_num [reverseParam]

example (x y : Fin 3) : (((qsc (by decide) full x).bind (replace (by decide))) y).toReal =
    if y = x then 1 / 2 else 1 / 4 := by
  rw [bind_replace, qsc_apply]; split <;> norm_num [reverseParam]

example (x y : Fin 3) : (qsc (by decide) ⟨2 / 3, by constructor <;> norm_num⟩ x y).toReal =
    1 / 3 := by
  rw [uniform_at_threshold (hp := by norm_num)]
  norm_num

end ReverseSymmetricNoiseTest
