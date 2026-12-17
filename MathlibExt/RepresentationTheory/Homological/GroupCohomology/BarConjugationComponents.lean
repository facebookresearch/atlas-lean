/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# **The actual bar components of inner conjugation**

For \(t\in G\), the degree-\(n\) free bar module has the given endomorphism
\([g_1,\ldots,g_n]\mapsto t^{-1}[tg_1t^{-1},\ldots,tg_nt^{-1}]\).
It is the original free lift, with the original inverse coefficient.
These components are the inputs to the bar-chain and augmentation comparison.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep Finsupp
open scoped MonoidAlgebra BigOperators

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The bar component is the original free lift of the conjugated basis.**
For \(g:\{1,\ldots,n\}\to G\),
\(q^n_t([g])=t^{-1}[c_t\circ g]\), where \(c_t(g)=tgt^{-1}\).

Source: derived here.
-/
def barConjugationComponent (t : G) (n : ℕ) :
    (barComplex k G).X n ⟶ (barComplex k G).X n :=
  freeLift k G _ (fun g : Fin n → G =>
    single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1))

/-- **The given component reads the unit bar generator.** For \(g:G^n\),
\(q^n_t(1[g])=t^{-1}[c_t\circ g]\).

Source: derived here.
-/
@[simp]
theorem barConjugationComponent_generator (t : G) (n : ℕ) (g : Fin n → G) :
    (barConjugationComponent (k := k) t n).hom (single g (.single (1 : G) 1)) =
      single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1) := by
  change Representation.freeLift ((barComplex k G).X n).ρ
    (fun g : Fin n → G => single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1))
    (single g (.single (1 : G) 1)) = _
  rw [Representation.freeLift_single_single, one_smul, map_one]
  rfl

/-- **The free component retains every coefficient and group action.**
For \(h\in G\) and \(r\in k\), \(q^n_t(rh[g])=rh\,q^n_t([g])\).

Source: derived here.
-/
theorem barConjugationComponent_single (t : G) (n : ℕ) (g : Fin n → G)
    (h : G) (r : k) :
    (barConjugationComponent (k := k) t n).hom (single g (.single h r)) =
      r • ((barComplex k G).X n).ρ h
        (single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1)) := by
  change Representation.freeLift ((barComplex k G).X n).ρ
    (fun g : Fin n → G => single (fun i => t * g i * t⁻¹) (.single t⁻¹ 1))
    (single g (.single h r)) = _
  exact Representation.freeLift_single_single _ _ _ _ _

/-- **Conjugation preserves every adjacent bar product.** For an adjacent
contraction \(j\), \(c_t\circ\operatorname{contract}_j(g)
=\operatorname{contract}_j(c_t\circ g)\).

Source: derived here.
-/
theorem barConjugation_contract (t : G) (n : ℕ) (g : Fin (n + 1) → G)
    (j : Fin (n + 1)) :
    (fun i => t * (j.contractNth (· * ·) g) i * t⁻¹) =
      j.contractNth (· * ·) (fun i => t * g i * t⁻¹) := by
  exact Fin.comp_contractNth _ _ (fun _ _ => (MulAut.conj t).map_mul _ _) j g

end groupCohomology
