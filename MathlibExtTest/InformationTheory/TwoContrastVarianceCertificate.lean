/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoContrastVarianceCertificate
import Mathlib.Tactic

open InformationTheory Finset

-- Correlated contrasts (1,-1,0) and (1,0,-1) on three equiprobable atoms.
-- Opposite shifts of magnitude 1/3 force variance 2/3, versus 1/6 from either alone.
example (f : Fin 3 → ℝ) : let m := (f 0+f 1+f 2)/3
    f 0-f 1 = -1 → f 0-f 2 = 1 →
      2/3 ≤ ∑ i, (1/3:ℝ)*(f i-m)^2 := by
  intro m h1 h2
  let u : Fin 3 → ℝ := ![1,-1,0]; let v : Fin 3 → ℝ := ![1,0,-1]
  have h := two_contrast_variance_certificate (fun _ : Fin 3 => (1/3:ℝ)) f u v
    (by intro; norm_num) (by norm_num [u,Fin.sum_univ_three]) (by norm_num [v,Fin.sum_univ_three])
  have pos : 0 < (∑ i, (1/3:ℝ)*(u i)^2)*(∑ i, (1/3:ℝ)*(v i)^2) -
      (∑ i, (1/3:ℝ)*(u i*v i))^2 := by norm_num [u,v,Fin.sum_univ_three]
  have lower := (h pos).2.1
  norm_num [u,v,Fin.sum_univ_three] at lower
  norm_num [m,Fin.sum_univ_three]; nlinarith [lower,h1,h2]
