/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianThreeCutDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory

example (t : ℝ) (pos : 0<t) :
    let F := fun x => cdf (gaussianReal 0 1) x
    let w := fun x => (gaussianPDFReal 0 1 x)^2/(F x*(1-F x))
    let E := fun a b : ℝ => (a*w (-t)+(1-a-b)*w 0+b*w t)*((a*w (-t)+b*w t)*t^2)-
      ((b*w t-a*w (-t))*t)^2
    ∃ a b : ℝ,0<a ∧ a=b ∧ a+b≤1 ∧ 0<E a b := by
  intro F w E; obtain ⟨_,pg,budget,opt⟩ := gaussian_three_cut_design t pos
  let g := if w 0≤2*w t then 1 else w 0/(2*(w 0-w t))
  change 0<g at pg; change g≤1 at budget
  obtain ⟨le,eq⟩ := opt 0 0 le_rfl le_rfl (by norm_num)
  change E 0 0≤E (g/2) (g/2) at le
  change E 0 0=E (g/2) (g/2) ↔ 0=g/2 ∧ 0=g/2 at eq
  refine ⟨g/2,g/2,half_pos pg,rfl,by linarith only [budget],?_⟩
  have lt := le.lt_of_ne (fun z => (half_pos pg).ne ((eq.mp z).1))
  simpa [E] using lt
