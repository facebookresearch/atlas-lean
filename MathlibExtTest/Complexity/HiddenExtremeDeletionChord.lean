/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenExtremeDeletionChord
import Mathlib.Tactic

-- Explicit non-mirror prevalences 2/5 and 1/2. Count all ordered triples
-- with replacement using polynomial weights for the Bernoulli tickets,
-- then actually remove a smallest or a largest bit from each outcome.
example :
    let bits := [0,1]; let weight := fun (p : ℚ) (i : ℕ) => if i=0 then 1-p else p
    let read := fun (p r : ℚ) (k : ℕ) => (bits.flatMap fun i => bits.flatMap fun j =>
      bits.map fun l => weight p i*weight p j*weight p l*
        ((if i+j+l-min i (min j l)=k then r else 0)+
          (if i+j+l-max i (max j l)=k then 1-r else 0))).sum
    (∀ k : Fin 3,read (2/5) (29/48) k=read (1/2) (113/375) k) ∧
      read (2/5) (29/48) 0=387/1000 ∧ read (2/5) (29/48) 2=119/500 := by
  intro bits weight read; refine ⟨?_,by norm_num [read,bits,weight],by norm_num [read,bits,weight]⟩
  intro k; fin_cases k <;> norm_num [read,bits,weight]
