/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareObservations
public import MathlibExt.Algebra.Homology.CochainComplex.NativeConeSquareAdditive
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.Ring

/-!
# Actual native homology classes of nonzero integer cones

The native cone of the single-complex multiplication-by-`n` map has an
actual degree-zero class from the original second inclusion. Integer
reduction annihilates that comparison and hence gives a native zero-first
cone observation into the single complex of `ZMod n`.

The native single-complex homology Iso transports this observation. Its
composite with the original unit class is exactly integer reduction, so
nonzero values prove nonzero native classes and cone-map homology effects.
No quotient model for cone homology or expected homology Iso is input.

Source: derived here using native cone descent and single-complex homology.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.NativeConeSquare

namespace MathlibExtTest.NativeIntegerCone

/-- The original coefficient category is the native category of integer modules. -/
abbrev V := ModuleCat.{0} ℤ
/-- The original rank-one integer module supplies all concrete comparisons. -/
abbrev Z : V := ModuleCat.of ℤ ℤ
/-- The original single functor is the native integer-degree-zero construction. -/
abbrev S := HomologicalComplex.single V (.up ℤ) (0 : ℤ)
/-- The observation target retains the actual cyclic integer module. -/
abbrev Cyclic (n : ℕ) : V := ModuleCat.of ℤ (ZMod n)
/-- Native degree-zero homology is the actual functor on integer cochain complexes. -/
abbrev H := homologyFunctor V (.up ℤ) (0 : ℤ)

/-- **The actual integral comparison is multiplication by the original integer.**

For `n : ℕ`, use the native single-complex map of `n • 𝟙 Z`. The cases
`n=4,8` are genuine nonzero comparisons, rather than zero-complex controls.

Source: derived here. -/
def comparison (n : ℕ) : S.obj Z ⟶ S.obj Z := S.map ((n : ℕ) • 𝟙 Z)

/-- **The original native integer cone is the cone of this actual comparison.**

Only the native `mappingCone` is used; no homology model is a hypothesis.

Source: derived here. -/
abbrev Cone (n : ℕ) := mappingCone (comparison n)

/-- **The actual observation starts with the original integer reduction.**

The morphism `Z → Cyclic n` sends an integer to its native `ZMod n` class.
It is integer-linear for the existing native module structures.

Source: derived here. -/
def reduction (n : ℕ) : Z ⟶ Cyclic n := ModuleCat.ofHom
  (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap

/-- **The original cyclic observation is surjective.**

For positive native modulus, its native `val` representative is an integer
preimage. This earns epicity of the later homology observation.

Source: native `natCast_zmod_val`. -/
theorem reduction_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (reduction n) := by
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change ((x.val : ℤ) : ZMod n) = x
  simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val x

/-- **Integer reduction kills the actual integral comparison.**

For every original `n`, the scalar comparison followed by the native single
reduction is zero. This is the actual relation needed for cone descent.

Source: derived here. -/
theorem comparison_reduction_zero (n : ℕ) :
    comparison n ≫ S.map (reduction n) = 0 := by
  have hz : ((n : ℕ) • 𝟙 Z) ≫ reduction n = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (((n : ℕ) • z : ℤ) : ZMod n) = 0
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  rw [comparison, ← S.map_comp, hz, Functor.map_zero]

/-- **The original cone has an actual cyclic observation.**

Use native descent with first cochain zero and second map the native single
reduction. Its relation is proved above; no desired cokernel is assumed.

Source: derived here. -/
def observation (n : ℕ) : Cone n ⟶ S.obj (Cyclic n) :=
  mappingCone.desc (comparison n) 0 (S.map (reduction n))
    (by simp [comparison_reduction_zero])

/-- **The original cone inclusion has exactly the cyclic reduction readout.**

The native second inclusion followed by the actual observation equals the
original native single-complex reduction map.

Source: native cone inclusion/descent characteristic. -/
@[reassoc]
theorem inr_observation (n : ℕ) :
    mappingCone.inr (comparison n) ≫ observation n = S.map (reduction n) := by
  simp only [observation, mappingCone.inr_desc]

/-- **The native single homology Iso gives an original unit-class morphism.**

Its source is the actual integer module and its target is native `H⁰(Cone n)`.
Only the native single Iso and the original cone second inclusion are used.

Source: derived here. -/
def unitClass (n : ℕ) : Z ⟶ H.obj (Cone n) :=
  (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) Z).inv ≫
    H.map (mappingCone.inr (comparison n))

/-- **Actual degree-zero homology retains the cyclic cone observation.**

This map lands in the actual native cyclic integer module. It is not an
assumed Iso between that module and native cone homology.

Source: derived here. -/
def observeClass (n : ℕ) : H.obj (Cone n) ⟶ Cyclic n :=
  H.map (observation n) ≫ (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (Cyclic n)).hom

/-- **The original unit class is detected by exact integer reduction.**

The composite of the native unit class and the native homology observation
is `reduction n`. This earns all ensuing nonzero class tests.

Source: native single homology naturality and cone observation. -/
@[reassoc]
theorem unitClass_observeClass (n : ℕ) :
    unitClass n ≫ observeClass n = reduction n := by
  simp only [unitClass, observeClass, Category.assoc, ← H.map_comp_assoc,
    inr_observation]
  rw [singleObjHomologySelfIso_hom_naturality]
  simp only [Iso.inv_hom_id_assoc]

/-- **The actual degree-zero cyclic observation is epic.**

For positive native modulus, every cyclic element lifts through the original
unit class, using surjective integer reduction. No homology-model Iso is used.

Source: the exact reduction readout. -/
theorem observeClass_epi (n : ℕ) [NeZero n] : Epi (observeClass n) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro x
  obtain ⟨z, hz⟩ := reduction_surjective n x
  refine ⟨unitClass n z, ?_⟩
  have hr := congrArg (fun f : Z ⟶ Cyclic n => f z) (unitClass_observeClass n)
  exact hr.trans hz

/-- **The actual scalar endpoint square induces the native scalar cone map.**

For every integer `s`, use the original scalar `s` on both single endpoints.
It commutes with the original comparison, and the native map is `s • 𝟙`.

Source: the actual scalar-square law. -/
def scalarConeMap (n : ℕ) (s : ℤ) : Cone n ⟶ Cone n :=
  mappingCone.map (comparison n) (comparison n)
    (S.map (s • 𝟙 Z)) (S.map (s • 𝟙 Z)) (by
      rw [comparison, ← S.map_comp, ← S.map_comp]
      congr 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change s * ((n : ℤ) * z) = (n : ℤ) * (s * z)
      ring)

/-- **The scalar cone map is the original integer multiple of identity.**

The native strict-square component law identifies the exact structural map.
This is independent of the homology observation and of modulus regularity.

Source: native scalar cone square. -/
theorem scalarConeMap_eq (n : ℕ) (s : ℤ) :
    scalarConeMap n s = s • 𝟙 (Cone n) := by
  simpa only [scalarConeMap, Functor.map_zsmul, Functor.map_id] using
    scalar_square (comparison n) s

/-- **Native homology reads the original scalar cone map as the scalar identity.**

Native homology is additive. The assertion concerns its actual map on the
original cone, without any model for the homology object.

Source: native additive homology and the structural scalar law. -/
theorem scalarConeMap_homology (n : ℕ) (s : ℤ) :
    H.map (scalarConeMap n s) = s • 𝟙 (H.obj (Cone n)) := by
  rw [scalarConeMap_eq, Functor.map_zsmul, Functor.map_id]

/-- **The cyclic observation retains each original scalar homology effect.**

The native homology map followed by the actual observation equals that
observation followed by the original scalar on the native cyclic module.

Source: central integer scalar composition in the preadditive category. -/
@[reassoc]
theorem scalar_observeClass (n : ℕ) (s : ℤ) :
    H.map (scalarConeMap n s) ≫ observeClass n =
      observeClass n ≫ (s • 𝟙 (Cyclic n)) := by
  rw [scalarConeMap_homology, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

/-- **The observed scalar unit class is exactly the original scalar reduction.**

This characteristic keeps the actual unit, native homology map and actual
cyclic observation. It will detect nonzero maps at `n=4,8` and `s=2`.

Source: the original reduction readout and scalar naturality. -/
theorem scalar_unit_observation (n : ℕ) (s : ℤ) :
    (unitClass n ≫ H.map (scalarConeMap n s)) ≫ observeClass n = s • reduction n := by
  rw [Category.assoc, scalar_observeClass, ← Category.assoc, unitClass_observeClass,
    Preadditive.comp_zsmul, Category.comp_id]

/-- **The scalar-unit observation at one is the native cyclic scalar.**

For each original `s`, the actual observed class evaluates to `(s : ZMod n)`.
This is an element readout of the native cone homology map, not its definition.

Source: the exact scalar reduction equation. -/
theorem scalar_unit_one (n : ℕ) (s : ℤ) :
    ((unitClass n ≫ H.map (scalarConeMap n s)) ≫ observeClass n) (1 : ℤ) =
      (s : ZMod n) := by
  rw [scalar_unit_observation]
  change s • (1 : ZMod n) = (s : ZMod n)
  simp [zsmul_eq_mul]

/-- **An actual integer cone square retains the original right endpoint observation.**

Supply original integer endpoint maps `a,b : Z → Z` and their actual single
square between comparisons `n,m`. The unit of `Cone n`, its actual cone map,
and the cyclic homology observation of `Cone m` compose to `b;reduction m`.
This earns the concrete forward/backward controls without a homology Iso model.

Source: original second inclusion, native homology and single-complex naturality. -/
theorem unit_square_observation (n m : ℕ) (a b : Z ⟶ Z)
    (h : comparison n ≫ S.map b = S.map a ≫ comparison m) :
    (unitClass n ≫ H.map (mappingCone.map (comparison n) (comparison m)
        (S.map a) (S.map b) h)) ≫ observeClass m = b ≫ reduction m := by
  let k := mappingCone.map (comparison n) (comparison m) (S.map a) (S.map b) h
  have hi : mappingCone.inr (comparison n) ≫ k = S.map b ≫
      mappingCone.inr (comparison m) := by
    ext q
    exact inr_square (comparison n) (comparison m) (S.map a) (S.map b) h q
  have hh : H.map (mappingCone.inr (comparison n)) ≫ H.map k =
      H.map (S.map b) ≫ H.map (mappingCone.inr (comparison m)) := by
    rw [← H.map_comp, hi, H.map_comp]
  change (unitClass n ≫ H.map k) ≫ observeClass m = _
  calc
    _ = (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) Z).inv ≫
        ((H.map (mappingCone.inr (comparison n)) ≫ H.map k) ≫
          H.map (observation m)) ≫
        (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (Cyclic m)).hom := by
      simp only [unitClass, observeClass, Category.assoc]
    _ = (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) Z).inv ≫
        ((H.map (S.map b) ≫ H.map (mappingCone.inr (comparison m))) ≫
          H.map (observation m)) ≫
        (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (Cyclic m)).hom := by rw [hh]
    _ = (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) Z).inv ≫
        (H.map (S.map b) ≫ H.map (S.map (reduction m))) ≫
        (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (Cyclic m)).hom := by
      rw [Category.assoc (H.map (S.map b))
        (H.map (mappingCone.inr (comparison m))) (H.map (observation m)),
        ← H.map_comp, inr_observation]
    _ = (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) Z).inv ≫
        H.map (S.map (b ≫ reduction m)) ≫
        (singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (Cyclic m)).hom := by
      rw [← H.map_comp, ← S.map_comp]
    _ = b ≫ reduction m := by
      rw [Category.assoc, singleObjHomologySelfIso_hom_naturality]
      simp only [Iso.inv_hom_id_assoc]

end MathlibExtTest.NativeIntegerCone
