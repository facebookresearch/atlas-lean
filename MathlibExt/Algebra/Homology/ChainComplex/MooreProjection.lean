/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.HomCochainComplexSingle
import MathlibExt.Algebra.Category.Grp.IntModPresentation
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The cohomological universal coefficient splitting is not natural

For positive attaching integer $m$, the projection from a two-term Moore chain complex onto
its upper cell is zero on integral homology but reduction modulo $m$ on top integral cohomology.
The construction is in chain complexes: no assertion about geometric realization is needed.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  Theorem 3.2 and the discussion on pp. 195–196, Exercise 11(a), p. 205; §2.2,
  Examples 2.40 and 2.51, pp. 143 and 155. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite

namespace ChainComplex.Moore

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev down := ComplexShape.down ℕ
private abbrev mul (m : ℕ) : Z ⟶ Z := AddCommGrpCat.asHom (m : ℤ)
private lemma mul_apply (m : ℕ) (x : ℤ) : mul m x = x * m := by
  change x • (m : ℤ) = _; exact Int.zsmul_eq_mul ..

/-- **The two-term integral Moore chain complex.** For $m,n\ge0$, this chain complex has
integer generators in degrees $n+1$ and $n$, differential multiplication by $m$ from the
first to the second, and zero terms elsewhere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Examples 2.40 and 2.51, pp. 143 and 155, for the cellular model given
by a positive-degree attachment to a sphere of positive dimension. The chain definition
also allowing zero degree or lower index zero is derived here. -/
abbrev complex (m n : ℕ) : ChainComplex AddCommGrpCat.{0} ℕ :=
  HomologicalComplex.double (AddCommGrpCat.asHom (G := AddCommGrpCat.of ℤ) (m : ℤ))
    (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)

private abbrev top (m n : ℕ) : (complex m n).X (n + 1) ≅ Z :=
  doubleXIso₀ (mul m) (show down.Rel (n + 1) n from rfl)
private abbrev low (m n : ℕ) : (complex m n).X n ≅ Z :=
  doubleXIso₁ (mul m) (show down.Rel (n + 1) n from rfl) (by omega)
private abbrev S (n : ℕ) := (single AddCommGrpCat.{0} down (n + 1)).obj Z
private abbrev sTop (n : ℕ) := singleObjXSelf down (n + 1) Z
private lemma d_eq (m n : ℕ) : (complex m n).d (n + 1) n =
    (top m n).hom ≫ mul m ≫ (low m n).inv := double_d ..

/-- **Projection of the Moore chain complex to its upper cell.** The map from the two-term
integer chain complex with differential $m$ in degrees $n+1,n$ to a single integer group
in degree $n+1$ is the identity on the upper generator and kills the lower term.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.51, p. 155, for the quotient collapsing the lower sphere.
The chain map for arbitrary $m,n\ge0$ is derived here. -/
def projection (m n : ℕ) : complex m n ⟶
    (single AddCommGrpCat.{0} (ComplexShape.down ℕ) (n + 1)).obj (AddCommGrpCat.of ℤ) :=
  mkHomToSingle (top m n).hom (fun k hk => by
    rw [double_d_eq_zero₁ _ _ _ _ (by omega), zero_comp])

private lemma projection_top (m n : ℕ) : (projection m n).f (n + 1) =
    (top m n).hom ≫ (sTop n).inv := mkHomToSingle_f ..

private lemma high_zero (m n : ℕ) (hm : m ≠ 0) : IsZero ((complex m n).homology (n + 1)) := by
  have : Mono (mul m) := (AddCommGrpCat.mono_iff_injective _).mpr (fun x y h =>
    mul_right_cancel₀ (by exact_mod_cast hm : (m : ℤ) ≠ 0) ((mul_apply m x).symm.trans
      (h.trans (mul_apply m y))))
  let K := complex m n
  have hd : Mono (K.d (n + 1) n) := by rw [d_eq]; infer_instance
  apply ExactAt.isZero_homology
  change K.ExactAt (n + 1)
  rw [exactAt_iff' K (j := n + 1) (i := n + 2) (k := n) (by simp) (by simp)]
  apply (ShortComplex.exact_iff_mono _ ?_).mpr hd
  exact double_d_eq_zero₀ (mul m) (show down.Rel (n + 1) n from rfl) _ _ (by omega)

/-- **The upper-cell projection vanishes on every integral homology group.** For the two-term
integer Moore complex in degrees $n+1,n$ with $m>0$, projection to the single upper integer
induces the zero homomorphism on integral homology in every degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.51, p. 155, for the quotient map on reduced homology of a
Moore space. The statement for the two-term chain model in any nonnegative lower degree
is derived here. -/
theorem homologyMap_projection (m n : ℕ) (hm : m ≠ 0) (k : ℕ) :
    homologyMap (projection m n) k = 0 := by
  by_cases h : k = n + 1
  · subst k; exact (high_zero m n hm).eq_zero_of_src _
  · exact (isZero_single_obj_homology down _ Z k h).eq_zero_of_tgt _

private abbrev dual (K : ChainComplex AddCommGrpCat.{0} ℕ) :=
  (homCochainComplexFunctor AddCommGrpCat Z).obj (op K)
private abbrev DM (m n : ℕ) := dual (complex m n)
private abbrev DS (n : ℕ) := dual (S n)
private abbrev pull (m n : ℕ) := (homCochainComplexFunctor AddCommGrpCat Z).map (projection m n).op
private abbrev red (m : ℕ) : Z ⟶ AddCommGrpCat.of (ZMod m) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))

private abbrev endEval : AddCommGrpCat.of (Z ⟶ Z) ≅ Z :=
  (AddCommGrpCat.homAddEquiv.trans (zmultiplesAddHom ℤ).symm).toAddCommGrpIso

-- A chosen generator identifies its integral dual with the integers by evaluation at one.
private def evalOne {A : AddCommGrpCat.{0}} (e : A ≅ Z) : AddCommGrpCat.of (A ⟶ Z) ≅ Z :=
  (preadditiveYoneda.obj Z).mapIso e.symm.op ≪≫ endEval

private lemma dual_diff (m n : ℕ) : (DM m n).d n (n + 1) ≫ (evalOne (top m n)).hom =
    (evalOne (low m n)).hom ≫ mul m := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro f
  change (complex m n).X n ⟶ Z at f
  change f ((complex m n).d (n + 1) n ((top m n).inv 1)) = (f ((low m n).inv 1)) * m
  rw [d_eq]; simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  let g := (low m n).inv ≫ f
  change g (mul m 1) = (g 1) * m
  rw [mul_apply, one_mul]
  have h := g.hom.map_zsmul (m : ℤ) (1 : ℤ)
  simpa only [Int.zsmul_eq_mul, mul_one] using h.trans (mul_comm (m : ℤ) (g 1))

private lemma mul_red (m : ℕ) : mul m ≫ red m = 0 := by
  apply AddCommGrpCat.int_hom_ext
  change ((mul m 1 : ℤ) : ZMod m) = 0
  rw [mul_apply, one_mul]; simp

private def redColimit (m : ℕ) : IsColimit (CokernelCofork.ofπ (red m) (mul_red m)) :=
  AddCommGrpCat.intModIsCokernel m (mul m) (by rw [mul_apply, one_mul]) (mul_red m)

private lemma dual_out_zero (m n : ℕ) : (DM m n).d (n + 1) (n + 2) = 0 := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro f
  change (complex m n).X (n + 1) ⟶ Z at f
  change (complex m n).d (n + 2) (n + 1) ≫ f = 0
  rw [double_d_eq_zero₀ (mul m) (show down.Rel (n + 1) n from rfl) _ _ (by omega), zero_comp]

private def dualArrow (m n : ℕ) : Arrow.mk ((DM m n).d n (n + 1)) ≅ Arrow.mk (mul m) :=
  Arrow.isoMk (evalOne (low m n)) (evalOne (top m n)) (dual_diff m n).symm

private def opIso (m n : ℕ) : (DM m n).opcycles (n + 1) ≅ AddCommGrpCat.of (ZMod m) :=
  CokernelCofork.mapIsoOfIsColimit ((DM m n).opcyclesIsCokernel n (n + 1) (by simp))
    (redColimit m) (dualArrow m n)

private lemma opIso_formula (m n : ℕ) : (DM m n).pOpcycles (n + 1) ≫ (opIso m n).hom =
    (evalOne (top m n)).hom ≫ red m :=
  CokernelCofork.π_mapOfIsColimit ((DM m n).opcyclesIsCokernel n (n + 1) (by simp))
    (CokernelCofork.ofπ (red m) (mul_red m))
    (dualArrow m n).hom

/-- **Top integral cohomology of the Moore chain complex.** For integers $m,n\ge0$, the
integral Hom cohomology in degree $n+1$ of the complex $\mathbb Z\xrightarrow{m}\mathbb Z$
in degrees $n+1,n$ is $\mathbb Z/m$. The residue is obtained by evaluating a cochain on
the upper generator and reducing modulo $m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the dual multiplication map of the cyclic resolution.
The identification on cohomology classes of these shifted chain complexes, including $m=0$,
is derived here. -/
def topCohomologyIso (m n : ℕ) :
    ((homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).obj (op (complex m n))).homology
      (n + 1) ≅ AddCommGrpCat.of (ZMod m) :=
  (DM m n).isoHomologyι (n + 1) (n + 2) (by simp) (dual_out_zero m n) ≪≫ opIso m n

private lemma cycle_residue (m n : ℕ) : (DM m n).homologyπ (n + 1) ≫ (topCohomologyIso m n).hom =
    (DM m n).iCycles (n + 1) ≫ (evalOne (top m n)).hom ≫ red m := by
  change _ ≫ (DM m n).homologyι (n + 1) ≫ (opIso m n).hom = _
  erw [homology_π_ι_assoc, opIso_formula]
  rfl

-- Computational rule for the residue isomorphism, on an arbitrary upper-degree cocycle.
theorem topCohomologyIso_cycle (m n : ℕ) :
    let K := complex m n
    let D := (homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).obj (op K)
    ∀ x : D.cycles (n + 1), (topCohomologyIso m n).hom (D.homologyπ (n + 1) x) =
      ((show K.X (n + 1) ⟶ AddCommGrpCat.of ℤ from D.iCycles (n + 1) x)
        ((doubleXIso₀ (AddCommGrpCat.asHom (G := AddCommGrpCat.of ℤ) (m : ℤ))
          (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl)).inv 1) : ℤ) := by
  intro K D x; exact ConcreteCategory.congr_hom (cycle_residue m n) x

private def sourceCoordinate (n : ℕ) : (DS n).homology (n + 1) ≅ Z :=
  (homCochainComplexHomologyFunctorSingleIso Z (n + 1)).app Z ≪≫ endEval

private lemma sourceCoordinate_π (n : ℕ) : (DS n).homologyπ (n + 1) ≫ (sourceCoordinate n).hom =
    (DS n).iCycles (n + 1) ≫ (evalOne (sTop n)).hom := by
  let k := n + 1
  let φ := (homCochainComplexSingleIso Z Z k).hom
  let e := singleObjHomologySelfIso (ComplexShape.up ℕ) k (AddCommGrpCat.of (Z ⟶ Z))
  change (DS n).homologyπ k ≫ homologyMap φ k ≫ e.hom ≫ endEval.hom = _
  erw [← Category.assoc ((DS n).homologyπ k), homologyπ_naturality, Category.assoc,
    homologyπ_singleObjHomologySelfIso_hom_assoc, singleObjCyclesSelfIso_hom, Category.assoc,
    ← Category.assoc (cyclesMap φ k), cyclesMap_i, Category.assoc]
  have hf : φ.f k = (homCochainComplexSingleSupportedIso Z k).hom.app Z :=
    homCochainComplexSingleIso_hom_f_self ..
  rw [hf]
  change (DS n).iCycles k ≫ ((_ ≫ (singleObjXSelf (ComplexShape.up ℕ) k _).inv) ≫
    (singleObjXSelf (ComplexShape.up ℕ) k _).hom ≫ endEval.hom) = _
  let t := singleObjXSelf (ComplexShape.up ℕ) k (AddCommGrpCat.of (Z ⟶ Z))
  let nc : (DS n).X k ⟶ AddCommGrpCat.of (Z ⟶ Z) := (homCochainComplexSingleEvalIso Z k).hom.app Z
  exact congrArg ((DS n).iCycles k ≫ ·) ((Category.assoc nc t.inv (t.hom ≫ endEval.hom)).trans
    (congrArg (nc ≫ ·) (t.inv_hom_id_assoc endEval.hom)))

private lemma pull_top (m n : ℕ) : (pull m n).f (n + 1) ≫ (evalOne (top m n)).hom =
    (evalOne (sTop n)).hom := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro f
  change (S n).X (n + 1) ⟶ Z at f
  change f ((projection m n).f (n + 1) ((top m n).inv 1)) = f ((sTop n).inv 1)
  rw [projection_top]; simp

/-- **Pullback by the Moore upper-cell projection is reduction modulo the attaching integer.**
The projection of the two-term integral Moore complex in degrees $n+1,n$ onto its upper cell
induces $\mathbb Z\to\mathbb Z/m$ on integral Hom cohomology in degree $n+1$. In the source
the integer is the value on the upper generator, and in the target it is taken modulo $m$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition. Nonvanishing for the topological Moore quotient is posed as an exercise in
§3.1, Exercise 11(a), p. 205. The chain-level formula for all $m,n\ge0$ is derived here. -/
theorem projection_cohomology_reduction (n : ℕ) :
    let L := (single AddCommGrpCat.{0} (ComplexShape.down ℕ) (n + 1)).obj (AddCommGrpCat.of ℤ)
    let D := (homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).obj (op L)
    ∃ e : D.homology (n + 1) ≅ AddCommGrpCat.of ℤ,
      (∀ x : D.cycles (n + 1), e.hom (D.homologyπ (n + 1) x) =
        (show L.X (n + 1) ⟶ AddCommGrpCat.of ℤ from D.iCycles (n + 1) x)
          ((singleObjXSelf (ComplexShape.down ℕ) (n + 1) (AddCommGrpCat.of ℤ)).inv 1)) ∧
      ∀ m : ℕ, homologyMap ((homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).map
        (projection m n).op) (n + 1) ≫ (topCohomologyIso m n).hom =
          e.hom ≫ AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)) := by
  refine ⟨sourceCoordinate n, ?_, fun m => ?_⟩
  · intro x; exact ConcreteCategory.congr_hom (sourceCoordinate_π n) x
  let k := n + 1
  have hs : (DS n).homologyπ k ≫ (sourceCoordinate n).hom =
      (DS n).iCycles k ≫ (evalOne (sTop n)).hom := sourceCoordinate_π n
  apply (cancel_epi ((DS n).homologyπ k)).mp
  change (DS n).homologyπ k ≫ homologyMap (pull m n) k ≫ (topCohomologyIso m n).hom =
    (DS n).homologyπ k ≫ (sourceCoordinate n).hom ≫ red m
  let π := (DS n).homologyπ k
  let ι := (DS n).iCycles k
  let q := red m
  let σ := (sourceCoordinate n).hom
  let V := (evalOne (sTop n)).hom
  let cl := (topCohomologyIso m n).hom
  calc
    π ≫ homologyMap (pull m n) k ≫ cl = cyclesMap (pull m n) k ≫ (DM m n).homologyπ k ≫ cl :=
      (Category.assoc ..).symm.trans
        ((congrArg (· ≫ cl) (homologyπ_naturality (pull m n) k)).trans (Category.assoc ..))
    _ = cyclesMap (pull m n) k ≫ (DM m n).iCycles k ≫ (evalOne (top m n)).hom ≫ q :=
      congrArg (cyclesMap (pull m n) k ≫ ·) (cycle_residue m n)
    _ = ι ≫ (pull m n).f k ≫ (evalOne (top m n)).hom ≫ q := by
      rw [← Category.assoc, cyclesMap_i, Category.assoc]
    _ = ι ≫ V ≫ q :=
      congrArg (ι ≫ ·) ((Category.assoc ..).symm.trans (congrArg (· ≫ q) (pull_top m n)))
    _ = π ≫ σ ≫ q :=
      (Category.assoc ..).symm.trans ((congrArg (· ≫ q) hs.symm).trans (Category.assoc ..))

private lemma projection_detected (m n : ℕ) (hm : 1 < m) : homologyMap (pull m n) (n + 1) ≠ 0 := by
  obtain ⟨e, _, he'⟩ := projection_cohomology_reduction n
  have he := he' m
  intro hh
  change homologyMap (pull m n) (n + 1) ≫ _ = e.hom ≫ red m at he
  rw [hh, zero_comp] at he
  have hz : red m = 0 := (cancel_epi e.hom).mp (he.symm.trans (comp_zero).symm)
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have heq := ConcreteCategory.congr_hom hz (1 : ℤ)
  simp [red] at heq

/-- **The Moore projection is homologically zero but not chain-nullhomotopic.** If $m>1$,
the projection of the two-term integer complex with differential $m$ to its upper cell
induces zero on integral homology in all degrees but admits no chain homotopy to zero.
This holds with the lower term placed in any degree $n\ge0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Example 2.51, pp. 154–155, for a topological quotient map invisible to
integral reduced homology but not homotopic to a constant. The obstruction to an integral
chain nullhomotopy of this two-term projection is derived here. -/
theorem projection_not_nullhomotopic (m n : ℕ) (hm : 1 < m) :
    (∀ k, homologyMap (projection m n) k = 0) ∧ ¬ Nonempty (Homotopy (projection m n) 0) := by
  refine ⟨homologyMap_projection m n (by omega), ?_⟩
  rintro ⟨h⟩
  apply projection_detected m n hm
  have w := h.homCochainComplex_homologyMap_eq Z (n + 1)
  change homologyMap (pull m n) (n + 1) = homologyMap
    ((homCochainComplexFunctor AddCommGrpCat Z).map (0 : op (S n) ⟶ op (complex m n))) _ at w
  rwa [Functor.map_zero, HomologicalComplex.homologyMap_zero] at w

-- Restrict the obstruction itself to degreewise finitely generated free abelian groups.
abbrev finiteFreeTerms : ObjectProperty (ChainComplex AddCommGrpCat.{0} ℕ) :=
  fun K => ∀ i, Module.Free ℤ (K.X i) ∧ Module.Finite ℤ (K.X i)

private lemma termFree {A : AddCommGrpCat.{0}} (e : A ≅ Z) : Module.Free ℤ A ∧ Module.Finite ℤ A :=
  ⟨Module.Free.of_equiv e.symm.addCommGroupIsoToAddEquiv.toIntLinearEquiv,
    Module.Finite.equiv e.symm.addCommGroupIsoToAddEquiv.toIntLinearEquiv⟩

private lemma zeroFree {A : AddCommGrpCat.{0}} (h : IsZero A) :
    Module.Free ℤ A ∧ Module.Finite ℤ A := by
  have := AddCommGrpCat.subsingleton_of_isZero h
  exact ⟨inferInstance, inferInstance⟩

private lemma free_complex (m n : ℕ) : finiteFreeTerms (complex m n) := by
  intro i
  by_cases ht : i = n + 1
  · subst i; exact termFree (top m n)
  by_cases hl : i = n
  · subst i; exact termFree (low m n)
  exact zeroFree (isZero_double_X (mul m) (show down.Rel (n + 1) n from rfl) i ht hl)

theorem single_finiteFreeTerms (n : ℕ) : finiteFreeTerms
    ((single AddCommGrpCat.{0} (ComplexShape.down ℕ) (n + 1)).obj (AddCommGrpCat.of ℤ)) := by
  intro i
  by_cases hi : i = n + 1
  · subst i; exact termFree (sTop n)
  exact zeroFree (isZero_single_obj_X down _ Z i hi)

-- The supported free complex used to test transformations; it has just one generator.
abbrev singleFree (n : ℕ) : finiteFreeTerms.FullSubcategory :=
  ⟨(single AddCommGrpCat.{0} (ComplexShape.down ℕ) (n + 1)).obj (AddCommGrpCat.of ℤ),
    single_finiteFreeTerms n⟩

@[simp] theorem singleFree_obj (n : ℕ) : (singleFree n).obj =
    (single AddCommGrpCat.{0} (ComplexShape.down ℕ) (n + 1)).obj (AddCommGrpCat.of ℤ) := rfl

/-- **A natural map from graded homology data into integral cohomology vanishes on a cell.**
Fix $d>0$ and a contravariant functor $F$ from graded abelian groups to abelian groups.
On nonnegative, degreewise finite free integral chain complexes, any natural transformation
from $F(H_*(-))$ to integral cohomology in degree $d$ has zero component at the complex
consisting of a single integer in degree $d$. No additivity of $F$ is required.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Theorem 3.2 and the discussion on pp. 195–196, for the failure of a
natural universal coefficient splitting. Vanishing for arbitrary graded-homology functors
on the single-generator complex is derived here. -/
theorem comparison_zero_on_single (n : ℕ) (F : (GradedObject ℕ AddCommGrpCat.{0})ᵒᵖ ⥤
    AddCommGrpCat.{0}) (η : (finiteFreeTerms.ι ⋙ gradedHomologyFunctor AddCommGrpCat
      (ComplexShape.down ℕ)).op ⋙ F ⟶ finiteFreeTerms.ι.op ⋙
        homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) ⋙
        homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) (n + 1)) :
    η.app (op (singleFree n)) = 0 := by
  let T := singleFree n
  let G := finiteFreeTerms.ι ⋙ gradedHomologyFunctor AddCommGrpCat down
  let a := η.app (op T)
  obtain ⟨e, _, he⟩ := projection_cohomology_reduction n
  have hz (m : ℕ) (hm : m ≠ 0) : a ≫ homologyMap (pull m n) (n + 1) = 0 := by
    let M : finiteFreeTerms.FullSubcategory := ⟨complex m n, free_complex m n⟩
    let q : M ⟶ T := ObjectProperty.homMk (projection m n)
    let z : M ⟶ T := ObjectProperty.homMk (0 : complex m n ⟶ S n)
    have hq : G.map q = G.map z := by
      funext k
      exact (homologyMap_projection m n hm k).trans (HomologicalComplex.homologyMap_zero ..).symm
    have hF : (G.op ⋙ F).map q.op = (G.op ⋙ F).map z.op :=
      congrArg (fun t : G.obj M ⟶ G.obj T => F.map (Quiver.Hom.op t)) hq
    have h := (η.naturality q.op).symm.trans
      ((congrArg (· ≫ η.app (op M)) hF).trans (η.naturality z.op))
    change a ≫ homologyMap (pull m n) (n + 1) = a ≫ homologyMap
      ((homCochainComplexFunctor AddCommGrpCat Z).map (0 : op (S n) ⟶ op (complex m n))) _ at h
    erw [Functor.map_zero, HomologicalComplex.homologyMap_zero, comp_zero] at h
    exact h
  apply (cancel_mono e.hom).mp
  erw [zero_comp]; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
  let y : ℤ := (a ≫ e.hom) x
  let m := y.natAbs + 1
  have w : (a ≫ e.hom) ≫ red m = 0 := by
    erw [Category.assoc, ← he m, ← Category.assoc, hz m (by dsimp [m]; omega), zero_comp]
  have hv : (y : ZMod m) = 0 := ConcreteCategory.congr_hom w x
  change y = 0
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd y m).mp hv)
  change y.natAbs < (Int.ofNat (y.natAbs + 1)).natAbs
  exact Nat.lt_succ_self _

/-- **Integral cohomology does not factor naturally through integral graded homology.** Fix
any positive cohomological degree. On the category of nonnegative chain complexes of finitely
generated free abelian groups, integral cohomology in that degree is not naturally isomorphic
to any contravariant functor of the graded integral homology groups with their induced maps.
In particular the Hom and Ext summands in the universal coefficient splitting cannot give
such a natural decomposition, even though the sequence splits on individual complexes.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Theorem 3.2 and its discussion, pp. 195–196, for the split sequence and
its nonnatural splitting; a topological witness is posed as an exercise in §3.1, Exercise
11(a), p. 205. The impossibility of factorization through *any* functor of graded homology,
already on degreewise finite free complexes in each positive degree, is derived here. -/
theorem no_gradedHomology_factorization (n : ℕ)
    (F : (GradedObject ℕ AddCommGrpCat.{0})ᵒᵖ ⥤ AddCommGrpCat.{0}) :
    ¬ Nonempty (((finiteFreeTerms.ι ⋙ gradedHomologyFunctor AddCommGrpCat (ComplexShape.down ℕ)).op
      ⋙ F) ≅ (finiteFreeTerms.ι.op ⋙ homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) ⋙
        homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) (n + 1))) := by
  rintro ⟨e⟩
  let T := singleFree n
  have h := comparison_zero_on_single n F e.hom
  have hh : 𝟙 ((DS n).homology (n + 1)) = 0 := (e.inv_hom_id_app (op T)).symm.trans
    ((congrArg (e.inv.app (op T) ≫ ·) h).trans comp_zero)
  have hz := ((IsZero.iff_id_eq_zero _).mpr hh).of_iso (sourceCoordinate n).symm
  exact (by decide : (1 : ℤ) ≠ 0) (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 Z) 0) 1)

/-- **The integral cohomological universal coefficient projection has no natural section.**
Fix $d>0$ and let $K$ vary over nonnegative chain complexes of finitely generated free
abelian groups. No natural maps from $H^d(K;\mathbb Z)$ to $\mathrm{Hom}(H_d(K),\mathbb Z)$
and back can compose to the identity on the Hom functor. In particular the universal
coefficient evaluation has no section natural in chain maps.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, Theorem 3.2, p. 195, and the nonnaturality discussion on p. 196. A
witness for spaces is posed as an exercise in §3.1, Exercise 11(a), p. 205. The finite free
chain obstruction for arbitrary pairs of natural maps in each positive degree is derived here. -/
theorem no_natural_section (n : ℕ) :
    let H := (finiteFreeTerms.ι ⋙ gradedHomologyFunctor AddCommGrpCat (ComplexShape.down ℕ)).op ⋙
      (GradedObject.eval (C := AddCommGrpCat.{0}) (n + 1)).op ⋙
        preadditiveYoneda.obj (AddCommGrpCat.of ℤ)
    let D := finiteFreeTerms.ι.op ⋙ homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) ⋙
      homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) (n + 1)
    ∀ (p : D ⟶ H) (s : H ⟶ D), s ≫ p ≠ 𝟙 H := by
  intro H D p s hr
  let T := singleFree n
  let F := (GradedObject.eval (C := AddCommGrpCat.{0}) (n + 1)).op ⋙ preadditiveYoneda.obj Z
  have hs := comparison_zero_on_single n F s
  have hw := congrArg (fun t : H ⟶ H => t.app (op T)) hr
  change s.app (op T) ≫ p.app (op T) = 𝟙 (H.obj (op T)) at hw
  rw [hs, zero_comp] at hw
  let e := singleObjHomologySelfIso down (n + 1) Z
  have hzero : (0 : (S n).homology (n + 1) ⟶ Z) = e.hom :=
    ConcreteCategory.congr_hom hw e.hom
  have h := e.inv_hom_id
  rw [← hzero, comp_zero] at h
  exact (by decide : (0 : ℤ) ≠ 1) (ConcreteCategory.congr_hom h (1 : ℤ))

end ChainComplex.Moore
