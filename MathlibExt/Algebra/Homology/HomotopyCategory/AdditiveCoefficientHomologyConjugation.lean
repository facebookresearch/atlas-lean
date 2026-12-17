/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.AdditiveCoefficientEquivComposition
public import Mathlib.CategoryTheory.Conj

/-!
# Homology conjugation under additive coefficient transport

Fix a complex shape $c$, a preadditive category $\mathcal C$, an abelian category
$\mathcal D$, and an additive functor $F:\mathcal C\to\mathcal D$. An actual homotopy
equivalence $e:K\simeq L$ induces a homology isomorphism $\eta_i:H_i(F_*K)\cong H_i(F_*L)$.
For an original chain endomorphism $u$ of $K$, conjugation by $\eta_i$ is represented
by the original composite $e^{-1}ue$ after mapping by $F$.

This operation retains multiplication and every natural power on homology even though
the original comparison maps need only be homotopy inverses. The coefficient functor
needs only additivity; no exactness or homology-preservation hypothesis is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' uι

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {ι : Type uι} (c : ComplexShape ι)
variable (F : C ⥤ D) [F.Additive]
variable {K L : HomologicalComplex C c} (e : HomotopyEquiv K L) (i : ι)

/-- **The original homology conjugation formula.** For an additive coefficient functor
$F$ to an abelian category, an actual homotopy equivalence $e:K\simeq L$ and a chain
endomorphism $u$ of $K$, the induced homology isomorphism conjugates $H_i(F_*u)$ to
$H_i(F_*(e^{-1}ue))$.

Source: derived here.
-/
theorem mappedHomologyEnd_conjugation (u : End K) :
    ((F.mapHomotopyEquiv e).toHomologyIso i).conj
        ((F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd u) =
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
        (End.of (e.inv ≫ u.asHom ≫ e.hom)) := by
  apply End.ext
  rw [Iso.conj_apply_asHom]
  change (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).map e.inv ≫
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).map u.asHom ≫
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).map e.hom =
    (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).map (e.inv ≫ u.asHom ≫ e.hom)
  rw [Functor.map_comp, Functor.map_comp]

/-- **Multiplication after actual homotopy comparison.** For an additive coefficient
functor $F$ to an abelian category, an actual homotopy equivalence $e:K\simeq L$ and
chain endomorphisms $u,v$ of $K$, the original representatives $e^{-1}ue$ and
$e^{-1}ve$ multiply to the representative of $uv$ on every mapped homology group.

Source: derived here.
-/
theorem mappedHomologyEnd_conjugation_mul (u v : End K) :
    (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
        (End.of (e.inv ≫ (u * v).asHom ≫ e.hom)) =
      (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
          (End.of (e.inv ≫ u.asHom ≫ e.hom)) *
        (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
          (End.of (e.inv ≫ v.asHom ≫ e.hom)) := by
  let A := F.mapHomologicalComplex c ⋙ homologyFunctor D c i
  let η := (F.mapHomotopyEquiv e).toHomologyIso i
  change A.mapEnd (End.of (e.inv ≫ (u * v).asHom ≫ e.hom)) =
    A.mapEnd (End.of (e.inv ≫ u.asHom ≫ e.hom)) *
      A.mapEnd (End.of (e.inv ≫ v.asHom ≫ e.hom))
  calc
    _ = η.conj (A.mapEnd (u * v)) := (mappedHomologyEnd_conjugation c F e i (u * v)).symm
    _ = η.conj (A.mapEnd u * A.mapEnd v) := congrArg η.conj (A.mapEnd.map_mul u v)
    _ = η.conj (A.mapEnd u) * η.conj (A.mapEnd v) := η.conj.map_mul _ _
    _ = _ := by rw [mappedHomologyEnd_conjugation, mappedHomologyEnd_conjugation]

/-- **Powers after actual homotopy comparison.** For an additive coefficient functor
$F$ to an abelian category and an actual homotopy equivalence $e:K\simeq L$, every
natural power of an original chain endomorphism has the same conjugated homology
action as the corresponding power of its transported representative.

Source: derived here.
-/
theorem mappedHomologyEnd_conjugation_pow (u : End K) (n : ℕ) :
    (F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
        (End.of (e.inv ≫ (u ^ n).asHom ≫ e.hom)) =
      ((F.mapHomologicalComplex c ⋙ homologyFunctor D c i).mapEnd
        (End.of (e.inv ≫ u.asHom ≫ e.hom))) ^ n := by
  let A := F.mapHomologicalComplex c ⋙ homologyFunctor D c i
  let η := (F.mapHomotopyEquiv e).toHomologyIso i
  change A.mapEnd (End.of (e.inv ≫ (u ^ n).asHom ≫ e.hom)) =
    (A.mapEnd (End.of (e.inv ≫ u.asHom ≫ e.hom))) ^ n
  calc
    _ = η.conj (A.mapEnd (u ^ n)) := (mappedHomologyEnd_conjugation c F e i (u ^ n)).symm
    _ = η.conj ((A.mapEnd u) ^ n) := congrArg η.conj (A.mapEnd.map_pow u n)
    _ = (η.conj (A.mapEnd u)) ^ n := η.conj.map_pow _ _
    _ = _ := by rw [mappedHomologyEnd_conjugation]

end HomologicalComplex
