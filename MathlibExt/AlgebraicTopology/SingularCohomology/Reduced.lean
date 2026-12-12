/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Reduced singular cohomology and functions on path components

Insert the augmentation in the integral singular chain complex and dualize with abelian
coefficients. Index zero in this implementation corresponds to topological degree $-1$.
In topological degree zero, cocycles are arbitrary functions on the set of path components, and
two such functions define the same reduced class precisely when they differ by a single constant.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1, p. 199,
  “Reduced Groups”. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u

namespace AlgebraicTopology

variable (G : AddCommGrpCat.{u}) (X : TopCat.{u})

private abbrev T := TopCat.toSSet.obj X
private abbrev Z := singularIntegralCoefficients.{u}
private abbrev p := SSet.π₀.fromChainComplexXZero (T X) Z.{u}
private abbrev fold := Sigma.desc (fun _ : (T X).π₀ => 𝟙 Z.{u})

/-- **Reduced singular cochains from the augmented chain complex.** Let $X$ be a topological
space and $G$ an abelian group. Dualizing the augmented integral singular chains of $X$ with
values in $G$ gives the reduced cochain complex. Index zero is $\operatorname{Hom}(\mathbb Z,G)$,
in topological degree $-1$, and index $n+1$ is the group of ordinary singular $n$-cochains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199. -/
@[expose] def reducedSingularCochains (G : AddCommGrpCat.{u}) (X : TopCat.{u}) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  let S := TopCat.toSSet.obj X
  let R := singularIntegralCoefficients.{u}
  let ε := SSet.π₀.fromChainComplexXZero S R ≫ Sigma.desc (fun _ : S.π₀ => 𝟙 R)
  let K := S.chainComplex R
  let A := K.augment ε (by
    dsimp only [ε, K]
    rw [← Category.assoc, SSet.π₀.d_fromChainComplexXZero, zero_comp])
  (homCochainComplexFunctor AddCommGrpCat G).obj (op A)

/-- **Reduced and ordinary singular cohomology agree in positive degrees.** For every topological
space $X$, abelian group $G$, and integer $n>0$, there is an isomorphism
$\widetilde H^n(X;G)\cong H^n(X;G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199. -/
def reducedSingularCohomologyPositiveIso (n : ℕ) :
    (reducedSingularCochains G X).homology (n + 2) ≅
      ((homCochainComplexFunctor _ G).obj (op (singularIntegralChainFunctor.obj X))).homology
        (n + 1) := by
  let L := (homCochainComplexFunctor _ G).obj (op (singularIntegralChainFunctor.obj X))
  let A := reducedSingularCochains G X
  exact A.homologyIsoSc' (n + 1) (n + 2) (n + 3) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp)) ≪≫
    (L.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).symm

private abbrev row := (reducedSingularCochains G X).sc' 0 1 2
private abbrev ev := AddCommGrpCat.uliftZMultiplesAddEquiv G

private def assemble (v : ZerothHomotopy X → G) : (row G X).g.hom.ker :=
  let g := Sigma.desc fun q : (T X).π₀ => (ev G).symm (v (TopCat.zerothHomotopyEquiv.symm q))
  ⟨p X ≫ g, by
    change ((T X).chainComplex Z).d 1 0 ≫ (p X ≫ g) = 0
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) (SSet.π₀.d_fromChainComplexXZero (T X) Z 1)).trans zero_comp)⟩

private theorem assemble_eval (v : ZerothHomotopy X → G) (x : X) :
    (ev G) ((T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫ (assemble G X v).val) =
      v (.mk x) := by
  let s := TopCat.toSSetObj₀Equiv.symm x
  let legs := fun q : (T X).π₀ => (ev G).symm (v (TopCat.zerothHomotopyEquiv.symm q))
  have e := (SSet.π₀.comp_fromChainComplexXZero_assoc (T X) Z s (Sigma.desc legs)).trans
    (Sigma.ι_comp_desc legs (SSet.π₀.mk s))
  exact (congrArg (ev G) e).trans ((ev G).apply_symm_apply _)

private theorem cocycle_ext {a b : (row G X).g.hom.ker}
    (h : ∀ x : X, (ev G) ((T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫ a.val) =
      (ev G) ((T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫ b.val)) : a = b := by
  apply Subtype.ext
  apply (T X).chainComplex_hom_ext
  intro s
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective s
  exact (ev G).injective (h x)

/-- **Closed singular zero-cochains are functions on path components.** Let $X$ be a topological
space and $G$ an abelian group. Evaluating a closed $G$-valued singular zero-cochain at points
of $X$ gives an additive bijection with all functions $\pi_0(X)\to G$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 198–199. -/
def singularZeroCocyclesEquivComponents :
    ((reducedSingularCochains G X).sc' 0 1 2).g.hom.ker ≃+ (ZerothHomotopy X → G) := by
  let a : (ZerothHomotopy X → G) →+ (row G X).g.hom.ker := AddMonoidHom.mk' (assemble G X) (by
    intro v w
    apply cocycle_ext G X
    intro x
    rw [assemble_eval]
    let t : Z ⟶ ((T X).chainComplex Z).X 0 := (T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x)
    let l : (((T X).chainComplex Z).X 0 ⟶ G) →+ G :=
      (ev G).toAddMonoidHom.comp ((preadditiveYoneda.obj G).map t.op).hom
    exact ((congrArg₂ (· + ·) (assemble_eval G X v x) (assemble_eval G X w x)).symm.trans
      (l.map_add (assemble G X v).val (assemble G X w).val).symm))
  refine (AddEquiv.ofBijective a ⟨?_, ?_⟩).symm
  · intro v w h
    funext q
    induction q using Quotient.inductionOn with
    | _ x => exact (assemble_eval G X v x).symm.trans ((congrArg (fun c : (row G X).g.hom.ker =>
        (ev G) ((T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫ c.val)) h).trans
          (assemble_eval G X w x))
  · intro c
    have hc : ((T X).chainComplex Z).d 1 0 ≫ c.val = 0 := c.property
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc'
      ((T X).isColimitCokernelCoforkChainComplexDOneZero Z) c.val hc
    let v (q : ZerothHomotopy X) :=
      (ev G) (Sigma.ι (fun _ : (T X).π₀ => Z) (TopCat.zerothHomotopyEquiv q) ≫ g)
    refine ⟨v, cocycle_ext G X fun x => (assemble_eval G X v x).trans ?_⟩
    let s := TopCat.toSSetObj₀Equiv.symm x
    change p X ≫ g = c.val at hg
    exact congrArg (ev G) ((SSet.π₀.comp_fromChainComplexXZero_assoc (T X) Z s g).symm.trans
      (congrArg ((T X).ιChainComplex (R := Z) s ≫ ·) hg))

@[simp]
theorem singularZeroCocyclesEquivComponents_mk
    (c : ((reducedSingularCochains G X).sc' 0 1 2).g.hom.ker) (x : X) :
    singularZeroCocyclesEquivComponents G X c (.mk x) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := singularIntegralCoefficients)
        (TopCat.toSSetObj₀Equiv.symm x) ≫ c.val) (ULift.up (1 : ℤ)) := by
  let e := singularZeroCocyclesEquivComponents G X
  have hc : assemble G X (e c) = c := e.symm_apply_apply c
  exact (assemble_eval G X (e c) x).symm.trans (congrArg (fun z : (row G X).g.hom.ker =>
    (ev G) ((T X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫ z.val)) hc)

/-- **Ordinary zeroth singular cohomology is the full group of component functions.** For any
space $X$ and abelian group $G$, there is an isomorphism $H^0(X;G)\cong(\pi_0(X)\to G)$, with
no finite-support condition and no quotient by constants.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 198–199. -/
def singularCohomologyZeroIsoComponents :
    let L := (homCochainComplexFunctor _ G).obj (op (singularIntegralChainFunctor.obj X))
    L.homology 0 ≅ AddCommGrpCat.of (ZerothHomotopy X → G) := by
  intro L
  exact L.isoHomologyπ₀.symm ≪≫ L.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (L.sc' 0 0 1).abCyclesIso ≪≫ (singularZeroCocyclesEquivComponents G X).toAddCommGrpIso

theorem singularZeroCocyclesEquivComponents_boundary (θ : singularIntegralCoefficients.{u} ⟶ G) :
    singularZeroCocyclesEquivComponents G X
      (((reducedSingularCochains G X).sc' 0 1 2).abToCycles θ) =
      Function.const (ZerothHomotopy X) (θ (ULift.up (1 : ℤ))) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine (singularZeroCocyclesEquivComponents_mk G X ((row G X).abToCycles θ) x).trans ?_
    let s := TopCat.toSSetObj₀Equiv.symm x
    let ι := (T X).ιChainComplex (R := Z) s
    have h : ι ≫ p X ≫ fold X = 𝟙 Z :=
      (SSet.π₀.comp_fromChainComplexXZero_assoc (T X) Z s (fold X)).trans
        (Sigma.ι_comp_desc (fun _ : (T X).π₀ => 𝟙 Z) (SSet.π₀.mk s))
    have hθ : ι ≫ (p X ≫ fold X) ≫ θ = θ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ) h).trans (Category.id_comp θ))
    exact congrArg (ev G) hθ

private theorem boundary_range :
    (row G X).abToCycles.range.map (singularZeroCocyclesEquivComponents G X).toAddMonoidHom =
      (Pi.constAddMonoidHom (ZerothHomotopy X) G).range := by
  ext f
  constructor
  · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
    exact ⟨ev G θ, (singularZeroCocyclesEquivComponents_boundary G X θ).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨θ, rfl⟩ := (ev G).surjective g
    exact ⟨_, ⟨θ, rfl⟩, singularZeroCocyclesEquivComponents_boundary G X θ⟩

/-- **Reduced zeroth singular cohomology is component functions modulo constants.** For a
space $X$ and an abelian group $G$, the reduced group $\widetilde H^0(X;G)$ is isomorphic to
all functions $\pi_0(X)\to G$ modulo the subgroup of constant functions. No basepoint or
nonemptiness assumption is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 199. -/
def reducedSingularCohomologyZeroIso :
    (reducedSingularCochains G X).homology 1 ≅
      AddCommGrpCat.of
        ((ZerothHomotopy X → G) ⧸ (Pi.constAddMonoidHom (ZerothHomotopy X) G).range) :=
  (reducedSingularCochains G X).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (row G X).abHomologyIso ≪≫ (QuotientAddGroup.congr _ _
      (singularZeroCocyclesEquivComponents G X) (boundary_range G X)).toAddCommGrpIso

@[simp]
theorem reducedSingularCohomologyZeroIso_class :
    let A := reducedSingularCochains G X
    let S := A.sc' 0 1 2
    ∀ c : S.g.hom.ker, (reducedSingularCohomologyZeroIso G X).hom
      ((S.abCyclesIso.inv ≫ S.homologyπ ≫ (A.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv) c) =
        QuotientAddGroup.mk (singularZeroCocyclesEquivComponents G X c) := by
  intro A S c
  let d := S.abLeftHomologyData
  let e := A.homologyIsoSc' 0 1 2 (by simp) (by simp)
  let q : d.H ≅ AddCommGrpCat.of
      ((ZerothHomotopy X → G) ⧸ (Pi.constAddMonoidHom (ZerothHomotopy X) G).range) :=
    (QuotientAddGroup.congr _ _ (singularZeroCocyclesEquivComponents G X)
      (boundary_range G X)).toAddCommGrpIso
  have h : (S.abCyclesIso.inv ≫ S.homologyπ ≫ e.inv) ≫ (e ≪≫ S.abHomologyIso ≪≫ q).hom =
      d.π ≫ q.hom := by
    simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    change d.cyclesIso.inv ≫ S.homologyπ ≫ d.homologyIso.hom ≫ q.hom = _
    rw [d.homologyπ_comp_homologyIso_hom_assoc, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h c

end AlgebraicTopology
