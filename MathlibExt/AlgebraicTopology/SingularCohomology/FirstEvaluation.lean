/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Evaluation of first singular cohomology on first homology

Restriction to integral one-cycles identifies first singular cohomology with homomorphisms
out of first integral homology. The map requires no choice of basepoint and makes sense with
any abelian coefficient group, not just divisible groups. Splittings are used only to show
that the evaluation map, which itself does not use them, is an isomorphism.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1, p. 191
  (evaluation on cycles), p. 198 (first singular cohomology), and pp. 196, 201 (naturality).
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite

universe u

namespace AlgebraicTopology

private theorem innerInverse {A B : AddCommGrpCat.{u}} (d : A ⟶ B) [Projective B]
    [Projective (cokernel d)] : ∃ s : B ⟶ A, d ≫ s ≫ d = d := by
  let p := cokernel.π d
  let t := Projective.factorThru (𝟙 _) p
  have ht : t ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let r : B ⟶ Abelian.image d := kernel.lift p (𝟙 _ - p ≫ t) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, Category.comp_id, sub_self])
  let s := Projective.factorThru r (Abelian.factorThruImage d)
  have hs : s ≫ d = 𝟙 _ - p ≫ t := by
    calc
      s ≫ d = (s ≫ Abelian.factorThruImage d) ≫ Abelian.image.ι d :=
        (congrArg (s ≫ ·) (Abelian.image.fac d).symm).trans (Category.assoc ..).symm
      _ = r ≫ Abelian.image.ι d := by rw [Projective.factorThru_comp]
      _ = _ := kernel.lift_ι ..
  exact ⟨s, by rw [hs, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    show d ≫ p = 0 from cokernel.condition d, zero_comp, sub_zero]⟩

private abbrev dual (S : ShortComplex AddCommGrpCat.{u}) (G : AddCommGrpCat.{u}) :=
  S.op.map ((linearYoneda ℤ AddCommGrpCat).obj G ⋙ forget₂ (ModuleCat ℤ) AddCommGrpCat)

private def evaluate (S : ShortComplex AddCommGrpCat.{u}) (G : AddCommGrpCat.{u}) :
    (dual S G).g.hom.ker →+ (S.homology ⟶ G) := by
  let extend (φ : (dual S G).g.hom.ker) := S.descOpcycles φ.val (show S.f ≫ φ.val = 0 from φ.2)
  refine AddMonoidHom.mk' (fun φ => S.homologyι ≫ extend φ) fun φ ψ => ?_
  rw [← Preadditive.comp_add]
  congr 1
  apply (cancel_epi S.pOpcycles).mp
  have hp (α : (dual S G).g.hom.ker) : S.pOpcycles ≫ extend α = α.val := S.p_descOpcycles _ _
  rw [Preadditive.comp_add, hp, hp, hp]
  rfl

private theorem evaluate_eq (S : ShortComplex AddCommGrpCat.{u}) (G : AddCommGrpCat.{u})
    (φ : (dual S G).g.hom.ker) : evaluate S G φ = S.homologyι ≫ S.descOpcycles φ.val φ.2 := rfl

private def dualHomologyEquiv (S : ShortComplex AddCommGrpCat.{u}) (G : AddCommGrpCat.{u})
    (s : S.X₃ ⟶ S.X₂) (hs : S.g ≫ s ≫ S.g = S.g) :
    ((dual S G).g.hom.ker ⧸ (dual S G).abToCycles.range) ≃+ (S.homology ⟶ G) := by
  let b := S.fromOpcycles
  let p := S.pOpcycles
  have hpb : p ≫ b = S.g := S.p_fromOpcycles
  have hb : b ≫ s ≫ S.g = b := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hpb, hs]
  -- Modulo boundaries, r projects onto homology and kills the chosen lifts of boundaries.
  let r := S.liftHomology (𝟙 _ - b ≫ s ≫ p) (by
    change (𝟙 _ - b ≫ s ≫ p) ≫ b = 0
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, hpb, hb, sub_self])
  have hr : r ≫ S.homologyι = 𝟙 _ - b ≫ s ≫ p := S.liftHomology_ι _ _
  have hi : S.homologyι ≫ r = 𝟙 _ := by
    apply (cancel_mono S.homologyι).mp
    rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      show S.homologyι ≫ b = 0 from S.homologyι_comp_fromOpcycles, zero_comp, sub_zero,
      Category.id_comp]
  have range_eq : (dual S G).abToCycles.range = (evaluate S G).ker := by
    ext φ
    constructor
    · rintro ⟨η, rfl⟩
      rw [AddMonoidHom.mem_ker, evaluate_eq]
      have hh : S.descOpcycles ((dual S G).abToCycles η).val ((dual S G).abToCycles η).2 =
          b ≫ η := by
        apply (cancel_epi p).mp
        exact (S.p_descOpcycles _ _).trans ((congrArg (· ≫ η) hpb).symm.trans (Category.assoc ..))
      rw [hh]
      exact (Category.assoc S.homologyι b (show S.X₃ ⟶ G from η)).symm.trans
        ((congrArg (· ≫ (show S.X₃ ⟶ G from η)) S.homologyι_comp_fromOpcycles).trans zero_comp)
    · intro hφ
      let a := S.descOpcycles φ.val (show S.f ≫ φ.val = 0 from φ.2)
      have ha : S.homologyι ≫ a = 0 := hφ
      have hp : p ≫ a = φ.val := S.p_descOpcycles _ _
      have hz : (𝟙 _ - b ≫ s ≫ p) ≫ a = 0 := by rw [← hr, Category.assoc, ha, comp_zero]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, hp,
        sub_eq_zero] at hz
      refine ⟨s ≫ φ.val, Subtype.ext ?_⟩
      change S.g ≫ s ≫ φ.val = φ.val
      exact ((congrArg (· ≫ s ≫ (show S.X₂ ⟶ G from φ.val)) hpb).symm.trans
        (Category.assoc ..)).trans ((congrArg (p ≫ ·) hz.symm).trans hp)
  have onto : Function.Surjective (evaluate S G) := by
    intro f
    let φ : (dual S G).g.hom.ker := ⟨p ≫ r ≫ f, by
      change S.f ≫ p ≫ r ≫ f = 0
      rw [← Category.assoc, show S.f ≫ p = 0 from S.f_pOpcycles, zero_comp]⟩
    have hh : S.descOpcycles φ.val φ.2 = r ≫ f := (cancel_epi p).mp (S.p_descOpcycles _ _)
    exact ⟨φ, (congrArg (S.homologyι ≫ ·) hh).trans
      ((Category.assoc ..).symm.trans ((congrArg (· ≫ f) hi).trans (Category.id_comp _)))⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq range_eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ onto)

private theorem eval_cycles (S : ShortComplex AddCommGrpCat.{u}) (G : AddCommGrpCat.{u})
    (s : S.X₃ ⟶ S.X₂) (hs : S.g ≫ s ≫ S.g = S.g)
    (φ : (dual S G).cycles) (z : S.cycles) :
    dualHomologyEquiv S G s hs ((dual S G).abHomologyIso.hom ((dual S G).homologyπ φ))
      (S.homologyπ z) = (show S.X₂ ⟶ G from (dual S G).iCycles φ) (S.iCycles z) := by
  let T := dual S G
  let a := T.abCyclesIso.hom φ
  have hφ : a.val = T.iCycles φ := ConcreteCategory.congr_hom
    T.abLeftHomologyData.cyclesIso_hom_comp_i φ
  have hπ : T.abHomologyIso.hom (T.homologyπ φ) = QuotientAddGroup.mk a :=
    ConcreteCategory.congr_hom
      (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom T T.abLeftHomologyData) φ
  change dualHomologyEquiv S G s hs (T.abHomologyIso.hom (T.homologyπ φ)) _ = _
  rw [hπ]
  have he : dualHomologyEquiv S G s hs (QuotientAddGroup.mk a) = evaluate S G a := rfl
  rw [he, evaluate_eq]
  let b := S.descOpcycles a.val (show S.f ≫ a.val = 0 from a.property)
  have eq : S.homologyπ ≫ S.homologyι ≫ b = S.iCycles ≫ a.val := by
    rw [← Category.assoc, S.homology_π_ι, Category.assoc, show S.pOpcycles ≫ b = a.val from
      S.p_descOpcycles _ _]
  exact (ConcreteCategory.congr_hom eq z).trans (congrArg (fun f : S.X₂ ⟶ G => f (S.iCycles z)) hφ)

private abbrev cochains (K : ChainComplex AddCommGrpCat.{u} ℕ) (G : AddCommGrpCat.{u}) :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
    ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G).obj (op K))

private def dualShort (K : ChainComplex AddCommGrpCat.{u} ℕ) (G : AddCommGrpCat.{u}) :
    (cochains K G).sc 1 ≅ dual (K.sc' 2 1 0) G :=
  (cochains K G).isoSc' 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by ext; rfl) (by ext; rfl)

private theorem degreeOneSplit (X : TopCat.{u}) :
    let K := singularIntegralChainFunctor.obj X
    ∃ s : K.X 0 ⟶ K.X 1, K.d 1 0 ≫ s ≫ K.d 1 0 = K.d 1 0 := by
  intro K
  have : Projective (K.X 0) := inferInstanceAs
    (Projective (∐ fun _ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0)) =>
      singularIntegralCoefficients.{u}))
  have h₀ : Projective (K.homology 0) := Projective.of_iso
    (X.singularHomology₀Iso singularIntegralCoefficients).symm inferInstance
  have e : K.homology 0 ≅ cokernel (K.d 1 0) :=
    K.isoHomologyι₀ ≪≫ (K.opcyclesIsCokernel 1 0 (by simp)).coconePointUniqueUpToIso
      (colimit.isColimit _)
  have : Projective (cokernel (K.d 1 0)) := Projective.of_iso e h₀
  exact innerInverse (K.d 1 0)

/-- **First singular cohomology is the dual of first integral homology.** For any topological
space $X$ and abelian group $G$, evaluating a singular one-cocycle on integral one-cycles
induces an isomorphism $H^1(X;G)\cong\operatorname{Hom}(H_1(X;\mathbb Z),G)$. No
connectedness assumption or choice of a basepoint is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198 (degree one) and p. 191 (evaluation). -/
def singularFirstCohomologyEvaluationIso (X : TopCat.{u}) (G : AddCommGrpCat.{u}) :
    let K := singularIntegralChainFunctor.obj X
    let L := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G).obj (op K))
    L.homology 1 ≅ AddCommGrpCat.of (singularIntegralHomology 1 X ⟶ G) := by
  let K := singularIntegralChainFunctor.obj X
  let S := K.sc' 2 1 0
  let hs := degreeOneSplit X
  let e := ShortComplex.homologyMapIso (K.isoSc' 2 1 0 (by simp) (by simp))
  let a : AddCommGrpCat.of ((dual S G).g.hom.ker ⧸ (dual S G).abToCycles.range) ≅
      AddCommGrpCat.of (S.homology ⟶ G) :=
    (dualHomologyEquiv S G hs.choose hs.choose_spec).toAddCommGrpIso
  exact ShortComplex.homologyMapIso (dualShort K G) ≪≫ (dual S G).abHomologyIso ≪≫ a ≪≫
    (preadditiveYoneda.obj G).mapIso e.op

/-- **Evaluation of a cohomology class on a homology class.** If $\phi$ is a singular
one-cocycle on a space $X$ with coefficients in an abelian group $G$ and $z$ is an integral
singular one-cycle, the functional associated to $[\phi]$ takes $[z]$ to $\phi(z)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 191 (the map induced by restriction to cycles), and p. 198. -/
theorem singularFirstCohomologyEvaluationIso_apply (X : TopCat.{u}) (G : AddCommGrpCat.{u}) :
    let K := singularIntegralChainFunctor.obj X
    let L := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      ((HomologicalComplex.linearHomCochainComplexFunctor ℤ AddCommGrpCat G).obj (op K))
    ∀ (φ : L.cycles 1) (z : K.cycles 1),
      (singularFirstCohomologyEvaluationIso X G).hom (L.homologyπ 1 φ) (K.homologyπ 1 z) =
        (show K.X 1 ⟶ G from L.iCycles 1 φ) (K.iCycles 1 z) := by
  intro K L φ z
  let S := K.sc' 2 1 0
  let T := dual S G
  let t := (dualShort K G).hom
  let e := (K.isoSc' 2 1 0 (by simp) (by simp)).hom
  let hs := degreeOneSplit X
  let z' := ShortComplex.cyclesMap e z
  let φ' := ShortComplex.cyclesMap t φ
  have hφ : ShortComplex.homologyMap t (L.homologyπ 1 φ) = T.homologyπ φ' :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality t) φ
  have hz : ShortComplex.homologyMap e (K.homologyπ 1 z) = S.homologyπ z' :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality e) z
  have hiφ : T.iCycles φ' = L.iCycles 1 φ := ConcreteCategory.congr_hom
    (ShortComplex.cyclesMap_i t) φ
  have hiz : S.iCycles z' = K.iCycles 1 z := ConcreteCategory.congr_hom
    (ShortComplex.cyclesMap_i e) z
  change dualHomologyEquiv S G hs.choose hs.choose_spec (T.abHomologyIso.hom
    (ShortComplex.homologyMap t (L.homologyπ 1 φ)))
      (ShortComplex.homologyMap e (K.homologyπ 1 z)) = _
  rw [hφ, hz, eval_cycles]
  exact (congrArg (fun f : K.X 1 ⟶ G => f (S.iCycles z')) hiφ).trans
    (congrArg (show K.X 1 ⟶ G from L.iCycles 1 φ) hiz)

/-- **Naturality of first-cohomology evaluation.** Let $f:X\to Y$ be continuous and let
$u:G\to G'$ be a homomorphism of abelian groups. For $a\in H^1(Y;G)$ the functional of
$u_*f^*a$ is the composite of $f_*:H_1(X;\mathbb Z)\to H_1(Y;\mathbb Z)$, the functional
of $a$, and $u$. This uses integral homology on both spaces.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 191, 196, 198 and 201, for evaluation, naturality of the
universal coefficient map and singular pullback. -/
theorem singularFirstCohomologyEvaluationIso_naturality {X Y : TopCat.{u}} (f : X ⟶ Y)
    {G G' : AddCommGrpCat.{u}} (u : G ⟶ G') :
    let K := singularIntegralChainFunctor
    let F := HomologicalComplex.linearHomCochainComplexBifunctor ℤ AddCommGrpCat
    let U := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)
    let pullPush := U.map ((F.obj G).map (K.map f).op ≫ (F.map u).app (op (K.obj X)))
    ∀ a, (singularFirstCohomologyEvaluationIso X G').hom
        (HomologicalComplex.homologyMap pullPush 1 a) =
      (singularIntegralHomologyFunctor 1).map f ≫
        (singularFirstCohomologyEvaluationIso Y G).hom a ≫ u := by
  intro K F U b a
  let c := K.map f
  let L := cochains (K.obj Y) G
  let L' := cochains (K.obj X) G'
  obtain ⟨φ, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (L.homologyπ 1)).mp inferInstance a
  have hφ : HomologicalComplex.homologyMap b 1 (L.homologyπ 1 φ) =
      L'.homologyπ 1 (HomologicalComplex.cyclesMap b 1 φ) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality b 1) φ
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((K.obj X).homologyπ 1)).mp inferInstance x
  have hz := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality c 1) z
  change _ = u (((singularFirstCohomologyEvaluationIso Y G).hom (L.homologyπ 1 φ))
    (HomologicalComplex.homologyMap c 1 ((K.obj X).homologyπ 1 z)))
  erw [hφ, singularFirstCohomologyEvaluationIso_apply X G' (HomologicalComplex.cyclesMap b 1 φ) z,
    show HomologicalComplex.homologyMap c 1 ((K.obj X).homologyπ 1 z) =
      (K.obj Y).homologyπ 1 (HomologicalComplex.cyclesMap c 1 z) from hz,
    singularFirstCohomologyEvaluationIso_apply Y G φ (HomologicalComplex.cyclesMap c 1 z)]
  have left : L'.iCycles 1 (HomologicalComplex.cyclesMap b 1 φ) =
      (c.f 1 ≫ (show (K.obj Y).X 1 ⟶ G from L.iCycles 1 φ) ≫ u : (K.obj X).X 1 ⟶ G') :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i b 1) φ
  have right : (K.obj Y).iCycles 1 (HomologicalComplex.cyclesMap c 1 z) =
      c.f 1 ((K.obj X).iCycles 1 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i c 1) z
  exact (congrArg (fun g : (K.obj X).X 1 ⟶ G' => g ((K.obj X).iCycles 1 z)) left).trans
    (congrArg (fun y => u ((show (K.obj Y).X 1 ⟶ G from L.iCycles 1 φ) y)) right.symm)

end AlgebraicTopology
