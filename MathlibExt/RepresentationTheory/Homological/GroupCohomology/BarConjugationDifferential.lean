/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.BarConjugationComponents

/-!
# **The original bar differential commutes with inner conjugation**

The component \(q_t^n\) preserves the actual bar differential. Its leading
term uses \(t^{-1}(tg_0t^{-1})=g_0t^{-1}\); every contracted term uses
the multiplication homomorphism \(c_t\). All signs and coefficient
actions remain the original bar-resolution data.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep Finsupp
open scoped MonoidAlgebra BigOperators

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The component is the original inverse action on the conjugated generator.**
For \(g\in G^n\), \(q_t^n(1[g])=\rho(t^{-1})(1[c_t\circ g])\).

Source: derived here.
-/
theorem barConjugationComponent_generator_action (t : G) (n : ℕ) (g : Fin n → G) :
    (barConjugationComponent (k := k) t n).hom (single g (.single (1 : G) 1)) =
      ((barComplex k G).X n).ρ t⁻¹
        (single (fun i => t * g i * t⁻¹) (.single (1 : G) 1)) := by
  rw [barConjugationComponent_generator]
  change _ = Representation.free k G (Fin n → G) t⁻¹ _
  rw [Representation.free_single_single, mul_one]

/-- **The actual differential has its original action-and-contraction reader.**
For \(g\in G^{n+1}\),
\(d(1[g])=\rho(g_0)(1[g_{>0}])+\sum_j(-1)^{j+1}(1[\operatorname{contract}_j g])\).

Source: derived here.
-/
theorem barDifferential_generator_action (n : ℕ) (g : Fin (n + 1) → G) :
    ((barComplex k G).d (n + 1) n).hom (single g (.single (1 : G) 1)) =
      ((barComplex k G).X n).ρ (g 0) (single (fun i => g i.succ) (.single (1 : G) 1)) +
        ∑ j : Fin (n + 1), ((-1 : k) ^ (j.val + 1)) •
          single (j.contractNth (· * ·) g) (.single (1 : G) 1) := by
  rw [barComplex.d_def, barComplex.d_single]
  change _ = Representation.free k G (Fin n → G) (g 0) _ + _
  simp only [Representation.free_single_single, mul_one, Finsupp.smul_single,
    smul_eq_mul]

/-- **Every actual bar differential square commutes with the original components.**
For \(n\ge0\), \(q_t^{n+1};d_n=d_n;q_t^n\).

Source: derived here.
-/
theorem barConjugationComponent_comm (t : G) (n : ℕ) :
    barConjugationComponent (k := k) t (n + 1) ≫ (barComplex k G).d (n + 1) n =
      (barComplex k G).d (n + 1) n ≫ barConjugationComponent (k := k) t n := by
  apply free_ext k G _ _ _
  intro g
  change ((barComplex k G).d (n + 1) n).hom
      ((barConjugationComponent (k := k) t (n + 1)).hom (single g (.single (1 : G) 1))) =
    (barConjugationComponent (k := k) t n).hom
      (((barComplex k G).d (n + 1) n).hom (single g (.single (1 : G) 1)))
  rw [barConjugationComponent_generator_action,
    hom_comm_apply ((barComplex k G).d (n + 1) n),
    barDifferential_generator_action, barDifferential_generator_action]
  simp only [map_add, map_sum, map_smul]
  rw [hom_comm_apply (barConjugationComponent (k := k) t n)]
  simp_rw [barConjugationComponent_generator_action]
  simp only [← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel_left]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← barConjugation_contract]

end groupCohomology
