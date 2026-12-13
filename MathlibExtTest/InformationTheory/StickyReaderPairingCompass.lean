/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StickyReaderPairingCompass
import Mathlib.Tactic

open InformationTheory

-- The two equal-class covariances match, but the cross-class covariances cannot.
example : let C := fun (x y t : ℝ) => let u := (3/8)*y-(1/8)*x
      let v := u+(3/20)*(1/8+y-3/8-x); let k := t/((3/8+x)*(1/8+y)); (k*u^2,k*u*v,k*v^2)
    let p := C (5/16) (3/16) 1; let q := C (3/16) (5/16) (7/55)
    p.1=q.1 ∧ p.2.2=q.2.2 ∧ p.2.1≠q.2.1 := by
  intro C p q
  have f := sticky_reader_pairing_compass (3/8) (1/8) (5/16) (3/16) (3/20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) false true 1 (7/55) (by norm_num) (by norm_num)
  have a : p.1=q.1 := by norm_num [p,q,C]
  have b : p.2.2=q.2.2 := by norm_num [p,q,C]
  refine ⟨a,b,?_⟩; intro same
  have eq : p=q := Prod.ext a (Prod.ext same b)
  exact Bool.false_ne_true (f.mp eq).1
