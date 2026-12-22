/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LocalRing.Pullback
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction and algebra pullbacks

The reduction of the subalgebra of pairs with equal images maps into the pullback of the
reduced algebras by taking the residue class in each coordinate. This comparison is injective.
It is surjective if one leg is surjective with nil kernel: any discrepancy between images of
representatives is nilpotent, and can be lifted along that leg to a nilpotent correction.
-/

@[expose] public section

open CategoryTheory

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] {A B C : CommAlgCat.{v} R}
  (f : A ⟶ C) (g : B ⟶ C)

local notation "Red[" A "]" => (Functor.obj (reductionFunctor R) A : CommAlgCat R)
local notation "Pull[" f "," g "]" => CommAlgCat.of R (AlgHom.pullback (Hom.hom f) (Hom.hom g))
local notation "P" => Pull[f,g]
local notation "Q" => Pull[reductionMap f,reductionMap g]

/-- The map from the original pullback to the pullback of reductions, obtained by
applying the quotient homomorphism to each coordinate. -/
def pullbackToReduced : P ⟶ Q :=
  ofHom (((((reductionUnit R).app A).hom.comp (AlgHom.pullbackFst f.hom g.hom)).prod
    (((reductionUnit R).app B).hom.comp (AlgHom.pullbackSnd f.hom g.hom))).codRestrict _
      (fun x ↦ by
        change Ideal.Quotient.mk (nilradical C) (f x.val.1) =
          Ideal.Quotient.mk (nilradical C) (g x.val.2)
        exact congrArg (Ideal.Quotient.mk (nilradical C)) x.property))

/-- The comparison from the reduced algebra of pairs with equal images to the pullback of
reductions. It descends the pair of quotient projections through the nilradical of the pullback. -/
def reductionPullbackComparison : Red[P] ⟶ Q := by
  letI : IsReduced (A ⧸ nilradical A) := isReduced_reduction A
  letI : IsReduced (B ⧸ nilradical B) := isReduced_reduction B
  letI : IsReduced Q :=
    isReduced_of_injective (AlgHom.pullback (reductionMap f).hom (reductionMap g).hom).val
      Subtype.val_injective
  exact reductionLift (pullbackToReduced f g)

/-- The comparison sends the class of a compatible pair to the pair of its residue classes. -/
@[simp]
theorem reductionPullbackComparison_mk (x : P) :
    (reductionPullbackComparison f g (Ideal.Quotient.mk (nilradical P) x)).val =
      (Ideal.Quotient.mk (nilradical A) x.val.1, Ideal.Quotient.mk (nilradical B) x.val.2) := rfl

/-- The first projection of the comparison is the reduction of the first pullback projection. -/
@[reassoc (attr := simp)]
theorem reductionPullbackComparison_fst :
    reductionPullbackComparison f g ≫ ofHom (AlgHom.pullbackFst
      (reductionMap f).hom (reductionMap g).hom) =
      reductionMap (ofHom (AlgHom.pullbackFst f.hom g.hom)) := by
  apply hom_ext
  apply Ideal.Quotient.algHom_ext
  exact AlgHom.ext fun _ ↦ rfl

/-- The second projection of the comparison is the reduction of the second pullback projection. -/
@[reassoc (attr := simp)]
theorem reductionPullbackComparison_snd :
    reductionPullbackComparison f g ≫ ofHom (AlgHom.pullbackSnd
      (reductionMap f).hom (reductionMap g).hom) =
      reductionMap (ofHom (AlgHom.pullbackSnd f.hom g.hom)) := by
  apply hom_ext
  apply Ideal.Quotient.algHom_ext
  exact AlgHom.ext fun _ ↦ rfl

/-- Equality of both reduced coordinates forces equality in the reduced pullback. -/
theorem reductionPullbackComparison_injective :
    Function.Injective (reductionPullbackComparison f g) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hxy := congrArg Subtype.val h
  rw [reductionPullbackComparison_mk, reductionPullbackComparison_mk] at hxy
  obtain ⟨n, hn⟩ := mem_nilradical.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst hxy))
  obtain ⟨m, hm⟩ := mem_nilradical.mp (Ideal.Quotient.eq.mp (congrArg Prod.snd hxy))
  apply Ideal.Quotient.eq.mpr
  refine mem_nilradical.mpr ⟨n + m, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (x.val.1 - y.val.1) ^ (n + m) = 0
    rw [pow_add, hn, zero_mul]
  · change (x.val.2 - y.val.2) ^ (n + m) = 0
    rw [pow_add, hm, mul_zero]

/-- The comparison is surjective if nilpotent elements of the common target lift to
nilpotent elements along the first leg. A lift of the discrepancy corrects the first
coordinate without changing its residue class. -/
theorem reductionPullbackComparison_surjective_of_nilpotent_lifts
    (hf : ∀ c : C, IsNilpotent c → ∃ a : A, IsNilpotent a ∧ f a = c) :
    Function.Surjective (reductionPullbackComparison f g) := by
  rintro ⟨⟨a, b⟩, hab⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hc : IsNilpotent (f a - g b) := mem_nilradical.mp (Ideal.Quotient.eq.mp hab)
  obtain ⟨d, hd, hfd⟩ := hf _ hc
  have hpair : (a - d, b) ∈ AlgHom.pullback f.hom g.hom := by
    change f.hom (a - d) = g b
    rw [map_sub]
    change f a - f d = g b
    rw [hfd, sub_sub_cancel]
  refine ⟨Ideal.Quotient.mk (nilradical P) ⟨(a - d, b), hpair⟩, Subtype.ext ?_⟩
  rw [reductionPullbackComparison_mk]
  have hleft : Ideal.Quotient.mk (nilradical A) (a - d) =
      Ideal.Quotient.mk (nilradical A) a := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hd), sub_zero]
  exact Prod.ext hleft rfl

/-- If the first leg is surjective with nil kernel, reduction surjects onto the pullback
of reductions. A lift of a nilpotent element has a power in the kernel, hence is nilpotent. -/
theorem reductionPullbackComparison_surjective (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) :
    Function.Surjective (reductionPullbackComparison f g) := by
  apply reductionPullbackComparison_surjective_of_nilpotent_lifts
  intro c hc
  obtain ⟨a, rfl⟩ := hf c
  obtain ⟨n, hn⟩ := hc
  have haz : f (a ^ n) = 0 := (map_pow f.hom a n).trans hn
  obtain ⟨m, hm⟩ := hker (a ^ n) haz
  exact ⟨a, ⟨n * m, (pow_mul a n m).trans hm⟩, rfl⟩

/-- For a surjective first leg with nil kernel, the quotient comparison is an algebra
equivalence from the reduced pullback to the pullback of reductions. -/
noncomputable def reductionPullbackEquiv (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) : Red[P] ≃ₐ[R] Q :=
  AlgEquiv.ofBijective (reductionPullbackComparison f g).hom
    ⟨reductionPullbackComparison_injective f g, reductionPullbackComparison_surjective f g hf hker⟩

/-- The forward algebra map of the equivalence is the quotient comparison. -/
@[simp]
theorem reductionPullbackEquiv_toAlgHom (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) :
    (reductionPullbackEquiv f g hf hker).toAlgHom = (reductionPullbackComparison f g).hom := rfl

/-- The inverse sends the reduced coordinates of an original compatible pair to its class. -/
@[simp]
theorem reductionPullbackEquiv_symm_mk (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) (x : P) :
    (reductionPullbackEquiv f g hf hker).symm
        (reductionPullbackComparison f g (Ideal.Quotient.mk (nilradical P) x)) =
      Ideal.Quotient.mk (nilradical P) x := by
  change (reductionPullbackEquiv f g hf hker).symm
    (reductionPullbackEquiv f g hf hker (Ideal.Quotient.mk (nilradical P) x)) = _
  exact (reductionPullbackEquiv f g hf hker).symm_apply_apply (Ideal.Quotient.mk (nilradical P) x)

/-- If a pair in the pullback of reductions is represented by `a` and `b`, and `d` is a
nilpotent lift of `f a - g b`, the inverse comparison is the class of `(a - d, b)`. -/
theorem reductionPullbackEquiv_symm_of_correction (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) (y : Q) (a d : A) (b : B)
    (hy : y.val = (Ideal.Quotient.mk (nilradical A) a, Ideal.Quotient.mk (nilradical B) b))
    (hd : IsNilpotent d) (hfd : f d = f a - g b) :
    (reductionPullbackEquiv f g hf hker).symm y =
      Ideal.Quotient.mk (nilradical P) ⟨(a - d, b), by
        change f.hom (a - d) = g b
        rw [map_sub]
        change f a - f d = g b
        rw [hfd, sub_sub_cancel]⟩ := by
  apply (reductionPullbackEquiv f g hf hker).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  change y.val = (reductionPullbackComparison f g (Ideal.Quotient.mk (nilradical P) _)).val
  rw [hy, reductionPullbackComparison_mk]
  have hleft : Ideal.Quotient.mk (nilradical A) (a - d) =
      Ideal.Quotient.mk (nilradical A) a := by
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hd), sub_zero]
  exact Prod.ext hleft.symm rfl

end CommAlgCat
