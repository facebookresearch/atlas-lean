/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CensoredRankSplitAmbiguity
import Mathlib.Tactic

open InformationTheory

-- A gap of one half is hardest off center: a centered pair cannot attain 7/52.
example (a b : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) :
    let F:=fun (n : ℕ) (p a : ℝ)=>a*(1-(1-p)^n)+(1-a)*p^n
    7/52<max |F 2 (3/4) b-F 2 (1/4) a| |F 3 (3/4) b-F 3 (1/4) a| := by
  intro F; dsimp only [F]
  have pair:=(censored_rank_split_ambiguity (1/2) (by constructor <;> norm_num)).2
    (1/4) (by constructor <;> norm_num) a ha b hb
  have z:=pair.1; have strict : ¬(_=_) := fun e=>by have j:=pair.2 e; norm_num at j
  apply lt_of_le_of_ne
  · convert z using 1 <;> norm_num
  · intro e; apply strict; convert e.symm using 1 <;> norm_num
