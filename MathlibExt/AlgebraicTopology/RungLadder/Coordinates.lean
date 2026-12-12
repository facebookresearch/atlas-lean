/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.RungLadder.Homology
public import Mathlib.LinearAlgebra.Basis.Defs
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.Interval.Set.Infinite

/-!
# Marked coordinates for first homology

Retain each rational abscissa except a chosen reference rung. An entry with coefficient
$g$ restores $g$ at its own rung and $-g$ at the reference rung in the overlap boundary.
The sums are finitely supported, not arbitrary functions of a rational variable.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §2.1, Exercise 19, printed p. 132.
-/

public noncomputable section

open CategoryTheory Limits AddCommGrpCat
namespace AlgebraicTopology.RationalLadder

private abbrev Y := TopCat.of (Set.Icc (0 : ℚ) 1)
private abbrev F (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :=
  of ({q : Set.Icc (0 : ℚ) 1 // q ≠ a} →₀ G)
private abbrev put (G : AddCommGrpCat.{0}) (i : ZerothHomotopy (Set.Icc (0 : ℚ) 1)) :=
  Sigma.ι (fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G) i
private abbrev aug (G : AddCommGrpCat.{0}) :=
  Sigma.desc (fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => 𝟙 G)

private def drop (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    (∐ fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G) ⟶ F a G :=
  Sigma.desc fun i => if h : zerothHomotopyDiscreteEquiv i = a then 0 else
    ofHom (Finsupp.singleAddHom ⟨zerothHomotopyDiscreteEquiv i, h⟩)
private def restore (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    F a G ⟶ (∐ fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G) :=
  ofHom (Finsupp.liftAddHom fun q => ((put G (.mk q.val)) - (put G (.mk a))).hom)
private abbrev single (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0})
    (q : {q : Set.Icc (0 : ℚ) 1 // q ≠ a}) : G ⟶ F a G :=
  ofHom (Finsupp.singleAddHom q)

private lemma on_single (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0})
    (q : {q : Set.Icc (0 : ℚ) 1 // q ≠ a}) :
    single a G q ≫ restore a G = put G (.mk q.val) - put G (.mk a) := by
  apply ConcreteCategory.hom_ext; intro g; exact Finsupp.liftAddHom_apply_single _ q g
private lemma on_label (a q : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    put G (.mk q) ≫ drop a G = if h : q = a then 0 else single a G ⟨q, h⟩ := by
  rw [drop, put, Sigma.ι_comp_desc]; rfl
private lemma extF {a : Set.Icc (0 : ℚ) 1} {G B : AddCommGrpCat.{0}} {f g : F a G ⟶ B}
    (h : ∀ q, single a G q ≫ f = single a G q ≫ g) : f = g := by
  apply AddCommGrpCat.hom_ext
  exact Finsupp.addHom_ext fun q t => ConcreteCategory.congr_hom (h q) t
private lemma zero_total (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    restore a G ≫ aug G = 0 := by
  apply extF; intro q; rw [← Category.assoc, on_single, Preadditive.sub_comp]; simp [put, aug]
private lemma restore_drop (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    restore a G ≫ drop a G = 𝟙 _ := by
  apply extF; intro q
  rw [← Category.assoc, on_single, Preadditive.sub_comp, on_label, on_label]; simp [q.2]
private lemma drop_restore (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    drop a G ≫ restore a G = 𝟙 _ - aug G ≫ put G (.mk a) := by
  apply Sigma.hom_ext; intro i; obtain ⟨q, rfl⟩ := ZerothHomotopy.mk_surjective i
  rw [← Category.assoc, on_label, Preadditive.comp_sub, Category.comp_id]
  have fold : put G (.mk q) ≫ aug G ≫ put G (.mk a) = put G (.mk a) := by simp [put, aug]
  rw [fold]; split_ifs with h
  · subst q; simp
  · exact on_single _ _ _
private def removeBase (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    kernel (aug G) ≅ F a G where
  hom := kernel.ι _ ≫ drop a G
  inv := kernel.lift _ (restore a G) (zero_total a G)
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (aug G))).mp
    simp only [Category.assoc, kernel.lift_ι, drop_restore, Category.id_comp, Category.comp_id,
      Preadditive.comp_sub, kernel.condition_assoc, zero_comp, sub_zero]
  inv_hom_id := by rw [← Category.assoc, kernel.lift_ι, restore_drop]

private def toFold (G : AddCommGrpCat.{0}) :
    reducedSingularHomology AddCommGrpCat.{0} G 0 Y ≅ kernel (aug G) :=
  reducedSingularHomologyZeroCanonicalKernelIso AddCommGrpCat.{0} G Y ≪≫
    kernel.mapIso _ (aug G) (Y.singularHomology₀Iso G) (Iso.refl G)
      (by simpa only [Iso.refl_hom, Category.comp_id] using
        (Y.singularHomology₀Iso_sigma_desc_id G).symm)

/-- **First homology of the rational-rung ladder is a direct sum over the nonreference rungs.**
Choose any rational rung $a$ in the closed unit interval. For an abelian coefficient
group $G$, the ladder's first singular homology is isomorphic to the finitely supported
$G$-valued functions on all rational rungs other than $a$. Thus integral first homology
is free on these rungs, rather than a product of copies of the integers.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132, for integral homology. The coordinates relative to
an arbitrary reference rung with any abelian coefficient group are derived here. -/
def coordinates (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj G).obj (TopCat.of Space) ≅
      of ({q : Set.Icc (0 : ℚ) 1 // q ≠ a} →₀ G) := firstIso G ≪≫ toFold G ≪≫ removeBase a G

/-- **The rung-charge map records the overlap boundary at every rational abscissa.**
From first singular homology of the rational-rung ladder with abelian coefficients $G$,
take the boundary in the upper rail neighborhood after excision and project the overlap
to the rational rung labels. Include the resulting reduced class in ordinary zeroth homology
and identify the latter with the coproduct of $G$ over the path components of the labels.
The resulting map does not choose a reference rung.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, p. 132, for the ladder homology. The charge map is derived here. -/
def charges (G : AddCommGrpCat.{0}) :
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj G).obj (TopCat.of Space) ⟶
    ∐ fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G := (firstIso G ≪≫ toFold G).hom ≫ kernel.ι _

lemma charges_eq (G : AddCommGrpCat.{0}) : charges G = (firstIso G).hom ≫
    (reducedSingularHomologyι AddCommGrpCat.{0} G 0).app (TopCat.of (Set.Icc (0 : ℚ) 1)) ≫
      ((TopCat.of (Set.Icc (0 : ℚ) 1)).singularHomology₀Iso G).hom := by
  let A := reducedSingularHomologyZeroCanonicalKernelIso AddCommGrpCat.{0} G Y
  have w : Y.singularHomology₀ε G ≫ (Iso.refl G).hom =
      (Y.singularHomology₀Iso G).hom ≫ aug G := by
    simpa only [Iso.refl_hom, Category.comp_id] using (Y.singularHomology₀Iso_sigma_desc_id G).symm
  let B := kernel.mapIso _ (aug G) (Y.singularHomology₀Iso G) (Iso.refl G) w
  have h : B.hom ≫ kernel.ι (aug G) =
      kernel.ι (Y.singularHomology₀ε G) ≫ (Y.singularHomology₀Iso G).hom := kernel.lift_ι _ _ _
  change ((firstIso G).hom ≫ A.hom ≫ B.hom) ≫ kernel.ι _ = _
  rw [Category.assoc, Category.assoc, h]
  exact congrArg ((firstIso G).hom ≫ ·)
    (reducedSingularHomologyZeroCanonicalKernelIso_hom_ι_assoc AddCommGrpCat.{0} G Y _)

/-- **A single marked ladder coordinate gives two opposite rung charges.**
In first homology with abelian coefficients, take a vector supported at the single
rational rung $q$ with value $g$, with reference rung $a\ne q$. Under inverse
coordinates its overlap boundary has charge $g$ at $q$ and $-g$ at $a$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132, for the ladder groups. The marked boundary formula
and its sign convention are derived here. -/
theorem charges_single (a : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0})
    (q : {q : Set.Icc (0 : ℚ) 1 // q ≠ a}) (g : G) :
    charges G ((coordinates a G).inv (Finsupp.single q g)) =
      Sigma.ι (fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G) (.mk q.val) g -
      Sigma.ι (fun _ : ZerothHomotopy (Set.Icc (0 : ℚ) 1) => G) (.mk a) g := by
  have e : (coordinates a G).inv ≫ charges G = restore a G := by
    let B := firstIso G ≪≫ toFold G
    change (removeBase a G).inv ≫ B.inv ≫ B.hom ≫ kernel.ι _ = _
    rw [Iso.inv_hom_id_assoc]; exact kernel.lift_ι _ _ _
  let v : F a G := Finsupp.single q g
  change (((coordinates a G).inv ≫ charges G).hom v) = _
  rw [e]
  change (restore a G).hom (Finsupp.single q g) = _
  exact Finsupp.liftAddHom_apply_single _ q g

private def entry (b r : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0}) (g : G) :
    {q : Set.Icc (0 : ℚ) 1 // q ≠ b} →₀ G :=
  if h : r = b then 0 else Finsupp.single ⟨r, h⟩ g

/-- **Changing the reference rung deletes the new reference charge.**
Start with a single coefficient $g$ at $q$ relative to $a$, where $q\ne a$. In
coordinates relative to $b$, put $g$ at $q$ and $-g$ at $a$, omitting whichever
of these is $b$. This applies also when $a=b$ or $q=b$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, p. 132, for integral homology. The change of reference for the
specified coordinates with abelian coefficients is derived here. -/
theorem change_reference (a b : Set.Icc (0 : ℚ) 1) (G : AddCommGrpCat.{0})
    (q : {q : Set.Icc (0 : ℚ) 1 // q ≠ a}) (g : G) :
    (coordinates b G).hom ((coordinates a G).inv (Finsupp.single q g)) =
      (if h : q.val = b then 0 else Finsupp.single ⟨q.val, h⟩ g) -
      (if h : a = b then 0 else Finsupp.single ⟨a, h⟩ g) := by
  let v : F a G := Finsupp.single q g
  have e : (coordinates b G).hom = charges G ≫ drop b G := by
    unfold coordinates charges; simp only [Iso.trans_hom, Category.assoc]; rfl
  have s (r : Set.Icc (0 : ℚ) 1) : drop b G (put G (.mk r) g) = entry b r G g := by
    have eq := ConcreteCategory.congr_hom (on_label b r G) g
    split_ifs at eq <;> simpa [entry, *] using eq
  change (coordinates b G).hom ((coordinates a G).inv v) = entry b q.val G g - entry b a G g
  rw [e]; change drop b G (charges G ((coordinates a G).inv (Finsupp.single q g))) = _
  rw [charges_single, map_sub]; exact congrArg₂ (· - ·) (s q.val) (s a)

/-- **An integral basis for the rational-rung ladder omits any one chosen rung.**
The first integral singular homology group has a basis indexed by the rational points
of $[0,1]$ other than the chosen reference $a$. Its basis vector at $q$ is the class
whose coordinates have a single unit coefficient there.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132, for the integral calculation. The marked basis is
derived here. -/
def integralBasis (a : Set.Icc (0 : ℚ) 1) : Module.Basis {q : Set.Icc (0 : ℚ) 1 // q ≠ a} ℤ
    (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (of ℤ)).obj (TopCat.of Space) : Type) :=
  .ofRepr (coordinates a (of ℤ)).addCommGroupIsoToAddEquiv.toIntLinearEquiv

theorem basis_coordinates (a : Set.Icc (0 : ℚ) 1) (q : {q : Set.Icc (0 : ℚ) 1 // q ≠ a}) :
    (coordinates a (of ℤ)).hom (integralBasis a q) = Finsupp.single q 1 := by
  change (integralBasis a).repr (integralBasis a q) = _; exact Module.Basis.repr_self ..

/-- **The first integral homology of the rational-rung ladder has countably infinite rank.**
For the subspace of the square with both horizontal rails and all rational vertical
rungs, first integral singular homology has rank $\aleph_0$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 19, printed p. 132. -/
theorem countable_rank : Module.rank ℤ
    (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj (of ℤ)).obj (TopCat.of Space) : Type) =
      Cardinal.aleph0 := by
  let a : Set.Icc (0 : ℚ) 1 := ⟨0, by norm_num⟩
  let : Infinite (Set.Icc (0 : ℚ) 1) := Set.Icc.infinite (by norm_num : (0 : ℚ) < 1)
  let : Infinite {q : Set.Icc (0 : ℚ) 1 // q ≠ a} :=
    (Set.finite_singleton a).infinite_compl.to_subtype
  exact (integralBasis a).mk_eq_rank''.symm.trans (Cardinal.mk_eq_aleph0 _)

end AlgebraicTopology.RationalLadder
