/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformFrickeSignSquarefree

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformFrickeSignSquarefree`. -/

open CongruenceSubgroup ModularForm ModularFormClass

namespace MathlibExtTest.NewformFrickeSignSquarefree

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- The page statement: the Fricke sign for squarefree level.
example (hf : f.IsGamma0Newform) (hN : Squarefree N) (ε : ℂ) (hε1 : ε = 1 ∨ ε = -1)
    (hε : CuspForm.fricke N 2 f = -ε • f) :
    ε = -∏ p ∈ N.primeFactors, -qCoeff ⇑f p :=
  hf.fricke_sign_of_squarefree hN ε hε1 hε

-- For a normalized newform `g` of prime level `p`, `ε = a_p`.
example {p : ℕ} [NeZero p] (hp : p.Prime) {g : CuspForm (Gamma0 p) 2} (hg : g.IsGamma0Newform)
    (ε : ℂ) (hε1 : ε = 1 ∨ ε = -1) (hε : CuspForm.fricke p 2 g = -ε • g) :
    ε = qCoeff ⇑g p := by
  have h := hg.fricke_sign_of_squarefree hp.squarefree ε hε1 hε
  rwa [Nat.Prime.primeFactors hp, Finset.prod_singleton, neg_neg] at h

-- Sanity check (comment only): the newform of level 11 attached to the elliptic curve 11a has
-- a_11 = 1, so ε = -(-a_11) = 1; the L-function of 11a, a curve of rank 0, has root number +1.

-- The four statements in one conjunction; items 2 and 4 share the sign `ε`.
example (hf : f.IsGamma0Newform) :
    ((∀ p, p.Prime → ∀ hpN : p ∣ N, CuspForm.heckeULin 2 hpN f = qCoeff ⇑f p • f) ∧
        f.IsNormalizedEigenform) ∧
      ∃ ε : ℂ, ((ε = 1 ∨ ε = -1) ∧ CuspForm.fricke N 2 f = -ε • f) ∧
        ((∀ p, p.Prime → p ^ 2 ∣ N → qCoeff ⇑f p = 0) ∧
          ∀ p, p.Prime → p ∣ N → ¬ p ^ 2 ∣ N → qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1) ∧
        (Squarefree N → ε = -∏ p ∈ N.primeFactors, -qCoeff ⇑f p) :=
  hf.atkinLehner_properties

end MathlibExtTest.NewformFrickeSignSquarefree
