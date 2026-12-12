/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Gluing
public import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.MonoCoprod

/-!
# Mayer–Vietoris for the two folded triangles
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace MobiusSeam

variable (A : Type) [AddCommGroup A]

abbrev chainFunctor := (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (coeff A)
abbrev squareOnChains := seamPushout.map (chainFunctor A)
abbrev seamSequence := (squareOnChains A).shortComplex

/-- **The signed chain sequence of the Möbius double is short exact.** In the simplicial
model, the seam chains inject into the sum of the two band complexes by inclusion into the
first and negative inclusion into the second. The sum of the inclusions onto the double is
surjective, with kernel exactly the image of the signed seam chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the Mayer–Vietoris
sequence. Short exactness on simplicial chains with abelian coefficients is derived here. -/
theorem seam_exact : (seamSequence A).ShortExact where
  exact := (squareOnChains A).exact_shortComplex
  epi_g := (squareOnChains A).epi_shortComplex_g
  mono_f := by
    let f := incl noBand (Set.empty_subset (oneBand false))
    have hf : Mono f := SSet.Subcomplex.mono_homOfLE _
    have hm : Mono ((chainFunctor A).map f) := HomologicalComplex.mono_of_mono_f _ fun n =>
      inferInstanceAs (Mono ((sigmaConst.obj (coeff A)).map (f.app _)))
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hm (biprod.lift_fst ((chainFunctor A).map f)
      (-((chainFunctor A).map (incl noBand (Set.empty_subset (oneBand true))))))

lemma mv_exact (n : ℕ) : (HomologySequence.composableArrows₅ (seam_exact A) (n+1) n rfl).Exact :=
  HomologySequence.composableArrows₅_exact ..

abbrev normalization (T : Set Bool) (n : ℕ) :=
  ((K T).homotopyEquivNormalizedChainComplex (coeff A)).toHomologyIso n

private lemma normalized_map {T V : Set Bool} (h : T ⊆ V)
    (x : (K T).homology (C := ModuleCat ℤ) (coeff A) 1) :
    (normalization A V 1).hom ((SSet.homologyMap (incl T h) (coeff A) 1) x) =
      induced A h ((normalization A T 1).hom x) := by
  have C := (SSet.toNormalizedChainComplexNatTrans (coeff A)).naturality (incl T h)
  have H := congrArg (fun f => homologyMap f 1) C
  rw [homologyMap_comp, homologyMap_comp] at H
  exact ConcreteCategory.congr_hom H x

/-- **The unnormalized seam inclusions both multiply winding by two.** After identifying
ordinary simplicial homology with normalized homology, the map of the common circle into
either band doubles its first-homology coordinate, with the same seam orientation in both cases.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the integral inclusions.
The readout on native simplicial homology with abelian coefficients is derived here. -/
theorem winding_inclusion (b : Bool) (x : (K noBand).homology (C := ModuleCat ℤ) (coeff A) 1) :
    bandIso A b ((normalization A (oneBand b) 1).hom
      ((SSet.homologyMap (incl noBand (Set.empty_subset (oneBand b))) (coeff A) 1) x)) =
        2 • seamIso A ((normalization A noBand 1).hom x) := by
  rw [normalized_map, two_nsmul]; exact seam_wrap A b _

/-- **Exactness at the two core circles in marked coordinates.** Adding the two core
classes surjects onto the first homology of the double. A pair dies exactly when it is the
image of the signed seam inclusion. This is a statement about the induced maps themselves,
not just the isomorphism types of three groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for exactness over the integers.
The calculation on arbitrary abelian coefficients is derived here. -/
theorem core_exact : Function.Exact (signed A) (glue A) ∧ Function.Surjective (glue A) := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨a,rfl⟩ := (bandIso A false).symm.surjective u
    obtain ⟨b,rfl⟩ := (bandIso A true).symm.surjective v
    constructor
    · intro he
      have e := glue_read A a b; rw [he,map_zero] at e
      have hsum : 0 = a+b := congrArg Prod.fst e
      have hb : residue A (-b) = 0 := (congrArg Prod.snd e).symm
      obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp hb
      change t+t = -b at ht
      refine ⟨(seamIso A).symm t,?_⟩; have h := signed_read A ((seamIso A).symm t)
      rw [LinearEquiv.apply_symm_apply] at h
      apply Prod.ext
      · apply (bandIso A false).injective; rw [LinearEquiv.apply_symm_apply]
        exact (congrArg Prod.fst h).trans (ht.trans (eq_neg_of_add_eq_zero_left hsum.symm).symm)
      · apply (bandIso A true).injective; rw [LinearEquiv.apply_symm_apply]
        exact (congrArg Prod.snd h).trans (by rw [ht,neg_neg])
    · rintro ⟨x,hx⟩
      have H := signed_read A x; rw [hx] at H
      have ha : a = seamIso A x + seamIso A x := by simpa using congrArg Prod.fst H
      have hb : b = -(seamIso A x + seamIso A x) := by simpa using congrArg Prod.snd H
      apply (firstDouble A).injective; rw [glue_read,map_zero,ha,hb]; apply Prod.ext
      · simp
      · change residue A (- -_) = 0; rw [neg_neg]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  · intro x; obtain ⟨⟨f,q⟩,rfl⟩ := (firstDouble A).symm.surjective x
    obtain ⟨v,rfl⟩ := (doubleMap A).range.mkQ_surjective q
    refine ⟨((bandIso A false).symm (f+v),(bandIso A true).symm (-v)),(firstDouble A).injective ?_⟩
    rw [glue_read,LinearEquiv.apply_symm_apply]; simp

end MobiusSeam
