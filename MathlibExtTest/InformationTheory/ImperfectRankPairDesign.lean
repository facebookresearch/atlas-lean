/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ImperfectRankPairDesign
import Mathlib.Tactic

open Finset InformationTheory

-- For ordered sign pairs with half-unit rank means and unit second moments,
-- advantages 1/4 and 1 make the adjusted unbiased estimator worse than two ordinary draws.
example {ι : Type*} [Fintype ι] (p l h : ι → ℝ)
    (ml : ∑ i,p i*l i= -(1/2:ℝ)) (mh : ∑ i,p i*h i=1/2)
    (sl : ∑ i,p i*l i^2=1) (sh : ∑ i,p i*h i^2=1) :
    let M := fun (a : ℝ) (x y : ι → ℝ) (j : ℕ) => ∑ i,p i*((1+a)/2*(x i)^j+(1-a)/2*(y i)^j)
    let t := (1:ℝ)/(1/4+1)
    1/2<t^2*M (1/4) l h 2+(1-t)^2*M 1 h l 2+2*t*(1-t)*M (1/4) l h 1*M 1 h l 1 := by
  intro M t
  have e := (imperfect_rank_pair_design p l h (1/4) 1 (1/2) 1 0 (by norm_num) (by norm_num)
    (by norm_num) ml mh (by simpa using sl) (by simpa using sh)).2.1
  change (1/2-(t^2*M (1/4) l h 2+(1-t)^2*M 1 h l 2+2*t*(1-t)*M (1/4) l h 1*M 1 h l 1))*_= _ at e
  linarith only [e]
