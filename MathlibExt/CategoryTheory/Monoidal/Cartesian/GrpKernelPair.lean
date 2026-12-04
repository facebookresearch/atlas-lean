/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Translation coordinates for internal group kernel pairs

In a Cartesian monoidal category, the identity fiber of an internal-group
homomorphism `f : G ⟶ H` trivializes its kernel pair by `(g, k) ↦ (g * k, g)`.
For a split homomorphism with section `s`, the underlying-object coordinates
are `g ↦ (f(g), s(f(g))⁻¹ * g)`, with inverse `(h, k) ↦ s(h) * k`.
These are object isomorphisms, not product-group isomorphisms in general.
Only the identity fiber pullback is needed for split coordinates; the chosen
kernel-pair comparison additionally uses that one pullback.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Grp

open Category Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In a Cartesian monoidal category, the shear `(g, k) ↦ (g * k, g)` of an
internal group, with inverse `(a, b) ↦ (b, b⁻¹ * a)`. -/
def shearIso (G : Grp C) : G.X ⊗ G.X ≅ G.X ⊗ G.X where
  hom := lift (fst G.X G.X * snd G.X G.X) (fst G.X G.X)
  inv := lift (snd G.X G.X) ((snd G.X G.X)⁻¹ * fst G.X G.X)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [comp_mul]
    · simp

variable {G H : Grp C} (f : G ⟶ H)

/-- The identity fiber of `f : G ⟶ H`, namely the chosen pullback of its
underlying map and `η[H.X] : 𝟙_ C ⟶ H.X`. -/
abbrev homKernel [HasPullback f.hom.hom η[H.X]] : C :=
  pullback f.hom.hom η[H.X]

/-- If generalized elements `a, b : W ⟶ G.X` have the same image under `f`,
then their left difference `b⁻¹ * a` maps to the identity element of `H`. -/
theorem inv_mul_mem_kernel {W : C} (a b : W ⟶ G.X)
    (h : a ≫ f.hom.hom = b ≫ f.hom.hom) :
    (b⁻¹ * a) ≫ f.hom.hom = (1 : W ⟶ H.X) := by
  rw [MonObj.mul_comp, GrpObj.inv_comp, h, inv_mul_cancel]

section Fiber

variable [HasPullback f.hom.hom η[H.X]]

/-- For an internal group homomorphism with its identity fiber chosen, the
translated product leg `(g, k) ↦ g * k` to `G.X`. -/
def kernelPairFst : G.X ⊗ homKernel f ⟶ G.X :=
  fst G.X (homKernel f) * (snd G.X (homKernel f) ≫ pullback.fst _ _)

/-- For an internal group homomorphism with its identity fiber chosen, the
product leg `(g, k) ↦ g` to `G.X`. -/
abbrev kernelPairSnd : G.X ⊗ homKernel f ⟶ G.X := fst _ _

/-- The translated legs `(g * k, g)` of `G.X ⊗ homKernel f` have equal image
under the underlying homomorphism of `f`. -/
@[reassoc]
theorem kernelPair_condition :
    kernelPairFst f ≫ f.hom.hom = kernelPairSnd f ≫ f.hom.hom := by
  rw [kernelPairFst, MonObj.mul_comp, Category.assoc, pullback.condition]
  have h : snd G.X (homKernel f) ≫ pullback.snd f.hom.hom η[H.X] ≫ η[H.X] =
      (1 : G.X ⊗ homKernel f ⟶ H.X) := by
    simp only [Hom.one_def, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _
  rw [h, _root_.mul_one]

/-- Lift any cone over `(f, f)` to translated product coordinates. The first
coordinate is the cone's second leg `b`; the kernel coordinate has inclusion
`b⁻¹ * a`, where `a` is the first leg. Only the identity fiber pullback is used. -/
def kernelPairLift (c : PullbackCone f.hom.hom f.hom.hom) :
    c.pt ⟶ G.X ⊗ homKernel f :=
  lift c.snd (pullback.lift (c.snd⁻¹ * c.fst) (toUnit c.pt)
    (inv_mul_mem_kernel f c.fst c.snd c.condition))

/-- The lift to translated coordinates followed by `(g, k) ↦ g * k` is
the original cone's first leg. -/
@[reassoc (attr := simp)]
theorem kernelPairLift_fst (c : PullbackCone f.hom.hom f.hom.hom) :
    kernelPairLift f c ≫ kernelPairFst f = c.fst := by
  simp [kernelPairLift, kernelPairFst, comp_mul]

/-- The lift to translated coordinates followed by `(g, k) ↦ g` is
the original cone's second leg. -/
@[reassoc (attr := simp)]
theorem kernelPairLift_snd (c : PullbackCone f.hom.hom f.hom.hom) :
    kernelPairLift f c ≫ kernelPairSnd f = c.snd := by
  simp [kernelPairLift]

/-- With only the identity fiber pullback chosen, `G.X ⊗ homKernel f` and
its legs `(g * k, g)` form a pullback square of the underlying map of `f`
along itself. The universal lift has coordinates `(b, b⁻¹ * a)`. -/
theorem kernelPairIsPullback :
    IsPullback (kernelPairFst f) (kernelPairSnd f) f.hom.hom f.hom.hom where
  w := kernelPair_condition f
  isLimit' := ⟨PullbackCone.IsLimit.mk (kernelPair_condition f)
    (kernelPairLift f) (kernelPairLift_fst f) (kernelPairLift_snd f) (by
      intro c m hm₁ hm₂
      apply CartesianMonoidalCategory.hom_ext
      · simpa [kernelPairLift] using hm₂
      · apply pullback.hom_ext
        · simp only [kernelPairLift, Category.assoc, lift_snd_assoc, pullback.lift_fst]
          have hb : m ≫ fst G.X (homKernel f) = c.snd := hm₂
          have ha : c.snd * (m ≫ snd G.X (homKernel f) ≫ pullback.fst _ _) = c.fst := by
            simpa only [kernelPairFst, comp_mul, hb, Category.assoc] using hm₁
          exact (eq_inv_mul_iff_mul_eq).2 ha
        · exact toUnit_unique _ _)⟩

/-- With the identity fiber and the kernel-pair pullback chosen, translation
identifies `G.X ⊗ homKernel f` with the chosen kernel pair. Forward coordinates
are `(g * k, g)` and inverse coordinates are `(b, b⁻¹ * a)`. -/
def kernelPairIso [HasPullback f.hom.hom f.hom.hom] :
    G.X ⊗ homKernel f ≅ pullback f.hom.hom f.hom.hom :=
  (kernelPairIsPullback f).isoPullback

/-- The translated kernel-pair comparison's first pullback projection is
`(g, k) ↦ g * k`. -/
@[reassoc (attr := simp)]
theorem kernelPairIso_hom_fst [HasPullback f.hom.hom f.hom.hom] :
    (kernelPairIso f).hom ≫ pullback.fst _ _ = kernelPairFst f :=
  (kernelPairIsPullback f).isoPullback_hom_fst

/-- The translated kernel-pair comparison's second pullback projection is
`(g, k) ↦ g`. -/
@[reassoc (attr := simp)]
theorem kernelPairIso_hom_snd [HasPullback f.hom.hom f.hom.hom] :
    (kernelPairIso f).hom ≫ pullback.snd _ _ = kernelPairSnd f :=
  (kernelPairIsPullback f).isoPullback_hom_snd

/-- The inverse translated kernel-pair comparison recovers the second
pullback leg as its base coordinate. -/
@[reassoc (attr := simp)]
theorem kernelPairIso_inv_fst [HasPullback f.hom.hom f.hom.hom] :
    (kernelPairIso f).inv ≫ fst G.X (homKernel f) = pullback.snd _ _ := by
  change (kernelPairIso f).inv ≫ kernelPairSnd f = _
  rw [← kernelPairIso_hom_snd f, Iso.inv_hom_id_assoc]

/-- The inverse translated kernel-pair comparison's included kernel coordinate
is `(pullback.snd)⁻¹ * pullback.fst`, with this order even for noncommutative groups. -/
@[reassoc]
theorem kernelPairIso_inv_snd [HasPullback f.hom.hom f.hom.hom] :
    (kernelPairIso f).inv ≫ snd G.X (homKernel f) ≫ pullback.fst _ _ =
      (pullback.snd f.hom.hom f.hom.hom)⁻¹ * pullback.fst _ _ := by
  apply (eq_inv_mul_iff_mul_eq).2
  rw [← kernelPairIso_inv_fst f, ← comp_mul, ← kernelPairFst,
    ← kernelPairIso_hom_fst f, Iso.inv_hom_id_assoc]

/-- With the identity fiber and kernel-pair pullback chosen, translation gives
an isomorphism in `Over G.X`, over the base projection `(g, k) ↦ g` and
the kernel pair's second projection. -/
def kernelPairOverIso [HasPullback f.hom.hom f.hom.hom] :
    Over.mk (kernelPairSnd f) ≅ Over.mk (pullback.snd f.hom.hom f.hom.hom) :=
  Over.isoMk (kernelPairIso f) (kernelPairIso_hom_snd f)

section Split

variable (s : H.X ⟶ G.X) (hs : s ≫ f.hom.hom = 𝟙 H.X)

/-- For an underlying section `s : H.X ⟶ G.X` of `f`, the translated
kernel coordinate of `g` has inclusion `s(f(g))⁻¹ * g`. The section need
not be a group homomorphism. -/
def splitKernelCoordinate : G.X ⟶ homKernel f :=
  pullback.lift ((f.hom.hom ≫ s)⁻¹ * 𝟙 G.X) (toUnit G.X)
    (inv_mul_mem_kernel f (𝟙 G.X) (f.hom.hom ≫ s) (by simp [hs]))

/-- The included split-kernel coordinate is `s(f(g))⁻¹ * g`. -/
@[reassoc (attr := simp)]
theorem splitKernelCoordinate_fst :
    splitKernelCoordinate f s hs ≫ pullback.fst _ _ = (f.hom.hom ≫ s)⁻¹ * 𝟙 G.X :=
  pullback.lift_fst _ _ _

/-- The unit-side leg of the split-kernel coordinate is the terminal morphism. -/
@[reassoc (attr := simp)]
theorem splitKernelCoordinate_snd :
    splitKernelCoordinate f s hs ≫ pullback.snd _ _ = toUnit G.X :=
  pullback.lift_snd _ _ _

/-- For any generalized `q : W ⟶ G.X`, the included split-kernel coordinate
is `(q ≫ f.hom.hom ≫ s)⁻¹ * q`. -/
@[reassoc]
theorem comp_splitKernelCoordinate_fst {W : C} (q : W ⟶ G.X) :
    q ≫ splitKernelCoordinate f s hs ≫ pullback.fst _ _ =
      (q ≫ f.hom.hom ≫ s)⁻¹ * q := by
  rw [splitKernelCoordinate_fst, comp_mul, GrpObj.comp_inv, Category.comp_id]

/-- Reassemble `(h, k)` as `s(h) * k`, where `k` is read through the
identity-fiber inclusion. Only the identity fiber pullback is required. -/
def splitExtensionInv : H.X ⊗ homKernel f ⟶ G.X :=
  (fst H.X (homKernel f) ≫ s) * (snd H.X (homKernel f) ≫ pullback.fst _ _)

include hs in
/-- Reassembly with any underlying section of `f` has base coordinate `h`. -/
@[reassoc (attr := simp)]
theorem splitExtensionInv_comp :
    splitExtensionInv f s ≫ f.hom.hom = fst H.X (homKernel f) := by
  rw [splitExtensionInv, MonObj.mul_comp, Category.assoc, hs, Category.comp_id,
    Category.assoc, pullback.condition]
  have h : snd H.X (homKernel f) ≫ pullback.snd f.hom.hom η[H.X] ≫ η[H.X] =
      (1 : H.X ⊗ homKernel f ⟶ H.X) := by
    simp only [Hom.one_def, ← Category.assoc]
    congr 1
    exact toUnit_unique _ _
  rw [h, _root_.mul_one]

/-- Reassembly followed by the split-kernel coordinate recovers `k`, for
any underlying section `s` of `f`. -/
@[reassoc (attr := simp)]
theorem splitExtensionInv_kernelCoordinate :
    splitExtensionInv f s ≫ splitKernelCoordinate f s hs = snd H.X (homKernel f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, splitKernelCoordinate_fst, comp_mul, GrpObj.comp_inv,
      ← Category.assoc, splitExtensionInv_comp f s hs, Category.comp_id,
      splitExtensionInv, inv_mul_cancel_left]
  · exact toUnit_unique _ _

/-- With the identity fiber pullback chosen, any underlying section `s` of
an internal group homomorphism gives the object isomorphism
`g ↦ (f(g), s(f(g))⁻¹ * g)`, with inverse `(h, k) ↦ s(h) * k`.
No multiplicativity of `s`, commutativity, or other pullbacks are required. -/
def splitExtensionIso : G.X ≅ H.X ⊗ homKernel f where
  hom := lift f.hom.hom (splitKernelCoordinate f s hs)
  inv := splitExtensionInv f s
  hom_inv_id := by
    simp [splitExtensionInv, comp_mul]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, lift_fst, Category.id_comp] using
        splitExtensionInv_comp f s hs
    · simpa only [Category.assoc, lift_snd, Category.id_comp] using
        splitExtensionInv_kernelCoordinate f s hs

/-- The split-extension comparison preserves the base coordinate `f`. -/
@[reassoc (attr := simp)]
theorem splitExtensionIso_hom_fst :
    (splitExtensionIso f s hs).hom ≫ fst H.X (homKernel f) = f.hom.hom := lift_fst _ _

/-- The split-extension comparison's second coordinate is its translated
kernel coordinate. -/
@[reassoc (attr := simp)]
theorem splitExtensionIso_hom_snd :
    (splitExtensionIso f s hs).hom ≫ snd H.X (homKernel f) =
      splitKernelCoordinate f s hs := lift_snd _ _

/-- Two generalized elements of a split internal group extension are equal
if their base coordinates and translated kernel coordinates agree. -/
theorem hom_ext_of_splitCoordinates {W : C} {a b : W ⟶ G.X}
    (hbase : a ≫ f.hom.hom = b ≫ f.hom.hom)
    (hkernel : a ≫ splitKernelCoordinate f s hs = b ≫ splitKernelCoordinate f s hs) :
    a = b := by
  apply (cancel_mono (splitExtensionIso f s hs).hom).1
  apply CartesianMonoidalCategory.hom_ext <;> simp [hbase, hkernel]

/-- Given underlying sections `s₁`, `s₂` of internal group homomorphisms
`f₁`, `f₂`, a group map `p` and a base map `q` commuting with the projections
and sections, split-kernel coordinates commute with any `k` between the
chosen identity fibers satisfying the inclusion equation
`pullback.fst f₁ η ≫ p = k ≫ pullback.fst f₂ η`. Only these two fibers are needed. -/
@[reassoc]
theorem splitKernelCoordinate_natural
    {G₁ H₁ G₂ H₂ : Grp C} (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂)
    [HasPullback f₁.hom.hom η[H₁.X]] [HasPullback f₂.hom.hom η[H₂.X]]
    (s₁ : H₁.X ⟶ G₁.X) (hs₁ : s₁ ≫ f₁.hom.hom = 𝟙 H₁.X)
    (s₂ : H₂.X ⟶ G₂.X) (hs₂ : s₂ ≫ f₂.hom.hom = 𝟙 H₂.X)
    (p : G₁ ⟶ G₂) (q : H₁.X ⟶ H₂.X)
    (hprojection : p.hom.hom ≫ f₂.hom.hom = f₁.hom.hom ≫ q)
    (hsection : q ≫ s₂ = s₁ ≫ p.hom.hom)
    (k : homKernel f₁ ⟶ homKernel f₂)
    (hkernel : pullback.fst f₁.hom.hom η[H₁.X] ≫ p.hom.hom =
      k ≫ pullback.fst f₂.hom.hom η[H₂.X]) :
    p.hom.hom ≫ splitKernelCoordinate f₂ s₂ hs₂ =
      splitKernelCoordinate f₁ s₁ hs₁ ≫ k := by
  apply pullback.hom_ext
  · rw [Category.assoc, splitKernelCoordinate_fst,
      Category.assoc _ k _, ← hkernel, ← Category.assoc,
      splitKernelCoordinate_fst, comp_mul, GrpObj.comp_inv,
      MonObj.mul_comp, GrpObj.inv_comp, Category.comp_id, Category.id_comp]
    congr 2
    rw [← Category.assoc, hprojection, Category.assoc, hsection, Category.assoc]
  · exact toUnit_unique _ _

/-- If the underlying section `s` is a monoid homomorphism, left multiplication
by a probe-dependent section element leaves the translated kernel coordinate
unchanged. Only the identity fiber pullback is required; no commutativity is used. -/
theorem mul_section_comp_splitKernelCoordinate [IsMonHom s] {W : C}
    (a : W ⟶ H.X) (q : W ⟶ G.X) :
    ((a ≫ s) * q) ≫ splitKernelCoordinate f s hs =
      q ≫ splitKernelCoordinate f s hs := by
  apply pullback.hom_ext
  · simp only [Category.assoc, comp_splitKernelCoordinate_fst, MonObj.mul_comp]
    simp only [← Category.assoc, hs, Category.comp_id]
    simp
  · exact toUnit_unique _ _

/-- For an identity-preserving underlying section `s` of `f`, the inverse
split presentation sends a trivial-base point and a kernel point to that
kernel point. Identity preservation is the only additional law of `s` used. -/
theorem lift_one_comp_splitExtensionIso_inv
    (hone : η[H.X] ≫ s = η[G.X]) {W : C} (k : W ⟶ homKernel f) :
    lift (1 : W ⟶ H.X) k ≫ (splitExtensionIso f s hs).inv =
      k ≫ pullback.fst f.hom.hom η[H.X] := by
  change lift (1 : W ⟶ H.X) k ≫ splitExtensionInv f s = _
  rw [splitExtensionInv, comp_mul, lift_fst_assoc, lift_snd_assoc,
    Hom.one_def, Category.assoc, hone]
  exact _root_.one_mul _

end Split

end Fiber

end CategoryTheory.Grp
