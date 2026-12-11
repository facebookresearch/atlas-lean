/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasureOrderInformationArea
import Mathlib.Tactic

/-! # Bit ambiguity averaged over erasure patterns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161. Vadhan asks about ordinary minimum weight, dimension and systematic coordinate projections. The incremental ambiguity criterion and area identity are derived here. -/

open MathlibExt.InformationTheory.ErasureOrderInformationArea Finset Submodule Module
namespace ErasureOrderInformationAreaTest

-- A systematic pair (a,b) plus the redundant symbol a+b. Any two reveal the remaining one.
private abbrev V := Fin 2 → ℚ
private def columns : Fin 3 → V := ![![1,0],![0,1],![1,1]]
example : ¬ Ambiguous (K := ℚ) columns {0,1} 2 := by
  rintro ⟨f,h,e,ne⟩
  have H : columns 2 = columns 0 + columns 1 := by funext i; fin_cases i <;> norm_num [columns]
  exact ne (by rw [H,f.map_add,h.map_add,e 0 (by simp),e 1 (by simp)])

-- Given just the first symbol, the other two are genuinely ambiguous: choosing the second
-- coordinate as functional gives an explicit competitor to the zero functional.
example : Ambiguous (K := ℚ) columns {0} 2 := by
  refine ⟨LinearMap.proj 1,0,?_,?_⟩
  · intro j hj; obtain rfl := mem_singleton.mp hj; norm_num [columns]
  · norm_num [columns]

end ErasureOrderInformationAreaTest
