/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixDegree
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public meta import Lean.Elab.Tactic.Omega

/-!
# Product totals as limits of finite-prefix quotients

Let \(C\) be abelian and \(K\) an integer chain bicomplex in \(C^{\mathrm{op}}\), with zero cells in negative
resolution degrees. Write \(T(K)=(K.\mathrm{total})^{\mathrm{unop}}\), and assume this total exists. The projection
\(\pi_{p,n}\) records the cells of degree \(n\) whose resolution index is less than \(p\). Let \(P_p\) be the
resulting finite-prefix quotient complex, with transitions \(P_q\to P_p\) for \(p\le q\).

A compatible family in these quotients determines resolution coordinate \(r\) from \(P_{r+1}\). The product
universal property therefore identifies \(T(K)\) with the inverse limit of the \(P_p\), preserving every quotient
projection. This cone is a limit in each degree and in cochain complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂.ProductTotalPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (π : ∀ p n, K.oppositeTotalComplex.X n ⟶ terms K p n)
  (hπ : ∀ p n (r : Fin p), π p n ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
    K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
  (hz : ∀ q r : ℤ, r < 0 → IsZero ((K.X q).X r))

/--
For \(p\le q\), the transition \(P_q\to P_p\) preserves each coordinate with resolution index less than \(p\).
-/
@[reassoc]
theorem transition_coordinate_of_le {p q : ℕ} (hpq : p ≤ q) (n : ℤ) (r : Fin p) :
    (transition K π hπ hz hpq).f n ≫ coordinate K π hπ hz p n r =
      coordinate K π hπ hz q n (Fin.castLE hpq r) := by
  let Q := quotientProjection K π hπ hz q
  letI : Epi Q := inferInstance
  letI : Epi (Q.f n) := inferInstance
  apply (cancel_epi (Q.f n)).1
  have h := congrArg (fun f => f.f n) (transition_projection K π hπ hz hpq)
  simp only [HomologicalComplex.comp_f] at h
  calc
    Q.f n ≫ ((transition K π hπ hz hpq).f n ≫ coordinate K π hπ hz p n r) =
        (quotientProjection K π hπ hz p).f n ≫ coordinate K π hπ hz p n r := by
          rw [← Category.assoc, h]
    _ = K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) :=
      quotientProjection_coordinate K π hπ hz p n r
    _ = Q.f n ≫ coordinate K π hπ hz q n (Fin.castLE hpq r) :=
      (quotientProjection_coordinate K π hπ hz q n (Fin.castLE hpq r)).symm

/--
The quotient projections \(T(K)\to P_p\) form a cone on the inverse tower \(p\mapsto P_p\).
-/
def totalCone : Cone (tower K π hπ hz) where
  pt := K.oppositeTotalComplex
  π :=
    { app := fun p => quotientProjection K π hπ hz p.unop
      naturality i j f := by
        change 𝟙 K.oppositeTotalComplex ≫ quotientProjection K π hπ hz j.unop =
          quotientProjection K π hπ hz i.unop ≫
            transition K π hπ hz (leOfHom f.unop)
        rw [Category.id_comp]
        exact (transition_projection K π hπ hz (leOfHom f.unop)).symm }

private def cellFan (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n)) : Fan (cell K n) :=
  Fan.mk t.pt (fun r : ℕ => t.π.app (op (r + 1)) ≫
    coordinate K π hπ hz (r + 1) n (Fin.last r))

private theorem cellFan_compat (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n))
    (p : ℕ) (r : Fin p) :
    (cellFan K π hπ hz n t).π.app (Discrete.mk (r : ℕ)) =
      t.π.app (op p) ≫ coordinate K π hπ hz p n r := by
  have hp : (r : ℕ) + 1 ≤ p := Nat.succ_le_of_lt r.isLt
  have ht := t.w (homOfLE hp).op
  change t.π.app (op p) ≫ (transition K π hπ hz hp).f n =
    t.π.app (op ((r : ℕ) + 1)) at ht
  have hr : Fin.castLE hp (Fin.last (r : ℕ)) = r := Fin.ext rfl
  change t.π.app (op ((r : ℕ) + 1)) ≫
    coordinate K π hπ hz ((r : ℕ) + 1) n (Fin.last (r : ℕ)) = _
  rw [← ht, Category.assoc, transition_coordinate_of_le, hr]

private def degreeConeLift (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n)) :
    t.pt ⟶ K.oppositeTotalComplex.X n :=
  (K.oppositeTotalPositiveFanIsLimit hz n).lift (cellFan K π hπ hz n t)

private theorem degreeConeLift_coordinate (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n)) (r : ℕ) :
    degreeConeLift K π hπ hz n t ≫
        K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) =
      (cellFan K π hπ hz n t).π.app (Discrete.mk r) :=
  (K.oppositeTotalPositiveFanIsLimit hz n).fac _ (Discrete.mk r)

private theorem degreeConeLift_fac (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n)) (p : ℕ) :
    degreeConeLift K π hπ hz n t ≫ (quotientProjection K π hπ hz p).f n = t.π.app (op p) := by
  apply (cancel_mono (degreeIso K π hπ hz p n).hom).1
  apply Pi.hom_ext
  intro r
  calc
    ((degreeConeLift K π hπ hz n t ≫ (quotientProjection K π hπ hz p).f n) ≫
        (degreeIso K π hπ hz p n).hom) ≫ Pi.π (fun s : Fin p => cell K n (s : ℕ)) r =
      degreeConeLift K π hπ hz n t ≫
        K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) := by
          simpa only [coordinate, Category.assoc] using
            congrArg (fun f => degreeConeLift K π hπ hz n t ≫ f)
              (quotientProjection_coordinate K π hπ hz p n r)
    _ = (cellFan K π hπ hz n t).π.app (Discrete.mk (r : ℕ)) :=
      degreeConeLift_coordinate K π hπ hz n t r
    _ = t.π.app (op p) ≫ coordinate K π hπ hz p n r := cellFan_compat K π hπ hz n t p r
    _ = (t.π.app (op p) ≫ (degreeIso K π hπ hz p n).hom) ≫
        Pi.π (fun s : Fin p => cell K n (s : ℕ)) r := by
          simp only [coordinate, Category.assoc]

private theorem degreeConeLift_unique (n : ℤ)
    (t : Cone (tower K π hπ hz ⋙ HomologicalComplex.eval C (.up ℤ) n))
    (m : t.pt ⟶ K.oppositeTotalComplex.X n)
    (hm : ∀ p : ℕ, m ≫ (quotientProjection K π hπ hz p).f n = t.π.app (op p)) :
    m = degreeConeLift K π hπ hz n t := by
  apply (K.oppositeTotalPositiveFanIsLimit hz n).hom_ext
  rintro ⟨r⟩
  calc
    m ≫ K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) =
        (m ≫ (quotientProjection K π hπ hz (r + 1)).f n) ≫
          coordinate K π hπ hz (r + 1) n (Fin.last r) := by
            rw [Category.assoc, quotientProjection_coordinate]
    _ = t.π.app (op (r + 1)) ≫ coordinate K π hπ hz (r + 1) n (Fin.last r) := by rw [hm]
    _ = degreeConeLift K π hπ hz n t ≫
        K.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) :=
      (degreeConeLift_coordinate K π hπ hz n t r).symm

/--
For every integer \(n\), the evaluated cone with point \(T(K)_n\) is a limit of the finite-prefix terms
\((P_p)_n\).
-/
def degreeConeIsLimit (n : ℤ) :
    IsLimit ((HomologicalComplex.eval C (.up ℤ) n).mapCone (totalCone K π hπ hz)) := by
  exact
    { lift := degreeConeLift K π hπ hz n
      fac := fun t p => degreeConeLift_fac K π hπ hz n t p.unop
      uniq := fun t m hm => degreeConeLift_unique K π hπ hz n t m (fun p => hm (op p)) }

/--
The cone of quotient projections is a limit in the category of integer cochain complexes.
-/
def totalConeIsLimit : IsLimit (totalCone K π hπ hz) := by
  exact HomologicalComplex.isLimitOfEval _ _ (degreeConeIsLimit K π hπ hz)

end HomologicalComplex₂.ProductTotalPrefix
