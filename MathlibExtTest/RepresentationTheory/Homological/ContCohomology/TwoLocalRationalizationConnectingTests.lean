/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.TwoLocalTorsionDimensionShift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A nonzero connecting class over the two-local integers

The cyclic group of order two acts trivially on S = ℤ_(2). In the cokernel of
S → ℚ ⊗[S] S, the tensor (1/2) ⊗ 1 represents a nonzero element killed by two.
Its homogeneous degree-one cocycle is zero on the diagonal and this element
off the diagonal. Evaluation at (1, generator) descends through
homology and detects the class.

The rationalization connecting isomorphism sends that class to a nonzero
element of H²(G, S/torsion). Its map is the connecting map of the original
rationalization sequence. Multiplication by two kills both classes, whereas
the rationalized unit has nonzero, distinct scalar readouts one and three.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopRep
open scoped TensorProduct

namespace TwoLocalRationalizationConnectingTests

open TopRep.TwoLocalRationalization

attribute [local instance] twoPrime_isPrime rationalAlgebra rationalFaithful
  rationalFractionRing discreteCoefficientSpace discreteCoefficientTopology

abbrev G := Multiplicative (ZMod 2)

local instance twoPrimeFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance groupTopology : TopologicalSpace G := ⊥
local instance groupDiscrete : DiscreteTopology G := ⟨rfl⟩
local instance groupTopological : IsTopologicalGroup G := inferInstance
local instance groupCompact : CompactSpace G := inferInstance
local instance groupZeroDimensional : ZeroDimensionalSpace G := inferInstance

local instance rationalTopology : TopologicalSpace ℚ := ⊥
local instance rationalDiscrete : DiscreteTopology ℚ := ⟨rfl⟩

/-- The nonidentity element of the cyclic group of order two. -/
def generator : G := Multiplicative.ofAdd (1 : ZMod 2)

theorem one_ne_generator : (1 : G) ≠ generator := by
  change (0 : ZMod 2) ≠ 1
  decide

/-- The regular two-local module with its discrete topology and trivial action. -/
def original : TopRep S G :=
  TopRep.ofDiscreteRepresentation (Representation.trivial S G S)

theorem original_action (g : G) (x : original) : original.ρ g x = x := rfl

theorem original_open (x : original) : IsOpen {g : G | original.ρ g x = x} :=
  isOpen_discrete _

abbrev rational := TopRep.FractionRationalization.rationalObject (K := ℚ) original
abbrev quotient := TopRep.FractionRationalization.quotientObject (K := ℚ) original
abbrev cokernel := TopRep.FractionRationalization.cokernelObject (K := ℚ) original

/-- Reduction modulo two extends to S because every localization denominator is odd. -/
def modTwo : S →+* ZMod 2 :=
  IsLocalization.lift (g := Int.castRingHom (ZMod 2)) (fun s => by
    apply isUnit_iff_ne_zero.mpr
    intro hs
    apply s.property
    exact Ideal.mem_span_singleton.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (s : ℤ) 2).mp hs))

/-- Multiplication is an S-linear decoder on ℚ ⊗[S] S. -/
def tensorRead : ℚ ⊗[S] S →ₗ[S] ℚ := (TensorProduct.rid S ℚ).toLinearMap

theorem tensorRead_tmul (a : ℚ) (s : S) :
    tensorRead (a ⊗ₜ[S] s) = toRational s * a := by
  change (TensorProduct.rid S ℚ) (a ⊗ₜ[S] s) = toRational s * a
  rw [TensorProduct.rid_tmul, Algebra.smul_def]
  rfl

theorem tensorRead_map (s : S) :
    tensorRead (TopRep.FractionRationalization.map (K := ℚ) original s) =
      toRational s := by
  change tensorRead ((1 : ℚ) ⊗ₜ[S] s) = toRational s
  rw [tensorRead_tmul, mul_one]

theorem original_map_injective :
    Function.Injective (TopRep.FractionRationalization.map (K := ℚ) original) := by
  intro x y h
  apply toRational_injective
  simpa only [tensorRead_map] using congrArg tensorRead h

theorem original_torsion_eq_bot : Submodule.torsion S S = ⊥ := by
  rw [← ModuleCat.FractionRationalization.ker_map (R := S) (K := ℚ) S]
  exact LinearMap.ker_eq_bot.mpr original_map_injective

/-- The class is specified by its original tensor before taking a quotient or cohomology. -/
def halfTensor : rational := (1 / 2 : ℚ) ⊗ₜ[S] (1 : S)

def halfClass : cokernel :=
  TopRep.FractionRationalization.cokernelProjection (K := ℚ) original halfTensor

theorem tensorRead_halfTensor : tensorRead halfTensor = (1 / 2 : ℚ) := by
  rw [halfTensor, tensorRead_tmul, map_one, one_mul]

theorem halfClass_ne_zero : halfClass ≠ 0 := by
  intro h
  change halfTensor ∈ LinearMap.ker
    (LinearMap.range (ModuleCat.FractionRationalization.map (R := S) (K := ℚ) S)).mkQ at h
  rw [Submodule.ker_mkQ] at h
  obtain ⟨s, hs⟩ := h
  have hs' : toRational s = (1 / 2 : ℚ) := by
    exact (tensorRead_map s).symm.trans
      ((congrArg tensorRead hs).trans tensorRead_halfTensor)
  have hunit : (2 : S) * s = 1 := by
    apply toRational_injective
    rw [map_mul, map_ofNat, hs', map_one]
    norm_num
  have hbad := congrArg modTwo hunit
  norm_num [map_mul] at hbad

theorem halfClass_two : 2 • halfClass = 0 := by
  have h : 2 • halfTensor =
      TopRep.FractionRationalization.map (K := ℚ) original (1 : S) := by
    apply (TensorProduct.rid S ℚ).injective
    change tensorRead (2 • halfTensor) =
      tensorRead (TopRep.FractionRationalization.map (K := ℚ) original (1 : S))
    rw [map_nsmul, tensorRead_halfTensor, tensorRead_map, map_one]
    norm_num
  change 2 • (LinearMap.range
    (ModuleCat.FractionRationalization.map (R := S) (K := ℚ) S)).mkQ halfTensor = 0
  rw [← map_nsmul, h]
  change TopRep.FractionRationalization.map (K := ℚ) original (1 : S) ∈
    LinearMap.ker (LinearMap.range
      (ModuleCat.FractionRationalization.map (R := S) (K := ℚ) S)).mkQ
  rw [Submodule.ker_mkQ]
  exact ⟨1, rfl⟩

theorem halfClass_add_self : halfClass + halfClass = 0 := by
  simpa only [two_nsmul] using halfClass_two

theorem halfClass_neg : -halfClass = halfClass :=
  ((eq_neg_iff_add_eq_zero).mpr halfClass_add_self).symm

theorem rational_action (g : G) (x : rational) : rational.ρ g x = x := by
  change TensorProduct.map (LinearMap.id : ℚ →ₗ[S] ℚ)
    (LinearMap.id : S →ₗ[S] S) x = x
  rw [TensorProduct.map_id]
  rfl

theorem cokernel_action (g : G) (x : cokernel) : cokernel.ρ g x = x := by
  refine Submodule.Quotient.induction_on x ?_
  intro y
  change (LinearMap.range
    (ModuleCat.FractionRationalization.map (R := S) (K := ℚ) S)).mkQ
      (rational.ρ g y) = (LinearMap.range
    (ModuleCat.FractionRationalization.map (R := S) (K := ℚ) S)).mkQ y
  rw [rational_action]

abbrev C : CochainComplex (ModuleCat S) ℕ :=
  (ContinuousCohomology.cochainsModuleCatFunctor S G).obj cokernel

/-- A homogeneous cocycle on G², supported away from the diagonal. -/
def oneCochainRaw : C(G, C(G, cokernel)) :=
  ⟨fun g => ⟨fun h => if g = h then 0 else halfClass,
    continuous_of_discreteTopology⟩, continuous_of_discreteTopology⟩

theorem oneCochainRaw_invariant :
    oneCochainRaw ∈ (TopRep.resolution'X cokernel 1).ρ.invariants := by
  apply (ContRepresentation.mem_invariants _).2
  intro a
  ext g h
  change cokernel.ρ a (oneCochainRaw (a⁻¹ * g) (a⁻¹ * h)) = oneCochainRaw g h
  rw [cokernel_action]
  simp only [oneCochainRaw, ContinuousMap.coe_mk, mul_left_cancel_iff]

def oneCochain : C.X 1 := ⟨oneCochainRaw, oneCochainRaw_invariant⟩

theorem oneCochain_cycle : (C.d 1 2).hom oneCochain = 0 := by
  apply Subtype.ext
  change ((TopRep.homogeneousCochains cokernel).d 1 2).hom oneCochain =
    (0 : C(G, C(G, C(G, cokernel))))
  rw [TopRep.homogeneousCochains.d_apply]
  ext g h j
  change oneCochainRaw h j - (oneCochainRaw g j - oneCochainRaw g h) = 0
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp [oneCochainRaw, sub_eq_add_neg, halfClass_neg, halfClass_add_self]

private theorem oneCochain_cycle_sc : (C.sc 1).g.hom oneCochain = 0 := by
  change (C.d 1 ((ComplexShape.up ℕ).next 1)).hom oneCochain = 0
  rw [(ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)]
  exact oneCochain_cycle

theorem oneCochain_two : 2 • oneCochain = 0 := by
  apply Subtype.ext
  ext g h
  change 2 • (if g = h then (0 : cokernel) else halfClass) = 0
  by_cases hgh : g = h <;> simp only [hgh, if_true, if_false, smul_zero, halfClass_two]

theorem differential_zero (x : C.X 0) : (C.d 0 1).hom x = 0 := by
  have hx : ∀ g : G, x.val g = x.val 1 := by
    intro g
    have h := congrArg (fun z : C(G, cokernel) => z g)
      ((ContRepresentation.mem_invariants _).1 x.property g)
    change cokernel.ρ g (x.val (g⁻¹ * g)) = x.val g at h
    rw [cokernel_action, inv_mul_cancel] at h
    exact h.symm
  apply Subtype.ext
  change ((TopRep.homogeneousCochains cokernel).d 0 1).hom x =
    (0 : C(G, C(G, cokernel)))
  rw [TopRep.homogeneousCochains.d_apply]
  ext g h
  change x.val h - x.val g = 0
  rw [hx h, hx g, sub_self]

/-- Evaluation at the identity and the nonidentity group element. -/
def evaluateOne : C.X 1 →ₗ[S] cokernel where
  toFun x := x.val 1 generator
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluateOne_boundary : (C.sc 1).f ≫ ModuleCat.ofHom evaluateOne = 0 := by
  change C.d ((ComplexShape.up ℕ).prev 1) 1 ≫ ModuleCat.ofHom evaluateOne = 0
  rw [(ComplexShape.up ℕ).prev_eq' (by rfl : (ComplexShape.up ℕ).Rel 0 1)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change evaluateOne ((C.d 0 1).hom x) = 0
  rw [differential_zero, map_zero]

/-- Evaluation factors through the opcycles and homology objects. -/
def nativeRead : C.homology 1 ⟶ ModuleCat.of S cokernel :=
  (C.sc 1).homologyι ≫
    (C.sc 1).descOpcycles (ModuleCat.ofHom evaluateOne) evaluateOne_boundary

theorem nativeRead_π : (C.sc 1).homologyπ ≫ nativeRead =
    (C.sc 1).iCycles ≫ ModuleCat.ofHom evaluateOne := by
  unfold nativeRead
  rw [← Category.assoc, ShortComplex.homology_π_ι,
    Category.assoc, ShortComplex.p_descOpcycles]

/-- The homology quotient of the explicit cocycle. -/
def nativeClass : C.homology 1 :=
  (C.sc 1).homologyπ ((C.sc 1).cyclesMk oneCochain (by exact oneCochain_cycle_sc))

theorem nativeRead_class : nativeRead.hom nativeClass = halfClass := by
  let z := (C.sc 1).cyclesMk oneCochain oneCochain_cycle_sc
  have hi : (C.sc 1).iCycles.hom z = oneCochain :=
    (C.sc 1).i_cyclesMk oneCochain oneCochain_cycle_sc
  have h := ConcreteCategory.congr_hom nativeRead_π z
  change nativeRead.hom nativeClass = evaluateOne ((C.sc 1).iCycles.hom z) at h
  exact h.trans ((congrArg evaluateOne hi).trans (by
    change (if (1 : G) = generator then 0 else halfClass) = halfClass
    exact if_neg one_ne_generator))

theorem nativeClass_two : 2 • nativeClass = 0 := by
  let z := (C.sc 1).cyclesMk oneCochain oneCochain_cycle_sc
  have hi : (C.sc 1).iCycles.hom z = oneCochain :=
    (C.sc 1).i_cyclesMk oneCochain oneCochain_cycle_sc
  have hz : 2 • z = 0 := by
    apply (ModuleCat.mono_iff_injective (C.sc 1).iCycles).mp inferInstance
    change (C.sc 1).iCycles.hom (2 • z) = (C.sc 1).iCycles.hom 0
    rw [map_nsmul, hi, oneCochain_two, map_zero]
  change 2 • (C.sc 1).homologyπ.hom z = 0
  rw [← map_nsmul, hz, map_zero]

def cohomologyClass : continuousCohomology 1 cokernel :=
  (ContinuousCohomology.toModuleCatHomologyIso cokernel 1).inv.hom nativeClass

def read : (continuousCohomology 1 cokernel).toModuleCat ⟶ ModuleCat.of S cokernel :=
  (ContinuousCohomology.toModuleCatHomologyIso cokernel 1).hom ≫ nativeRead

theorem read_class : read.hom cohomologyClass = halfClass := by
  let e := ContinuousCohomology.toModuleCatHomologyIso cokernel 1
  have h : e.hom.hom (e.inv.hom nativeClass) = nativeClass :=
    ConcreteCategory.congr_hom e.inv_hom_id nativeClass
  exact (congrArg nativeRead.hom h).trans nativeRead_class

theorem cohomologyClass_ne_zero : cohomologyClass ≠ 0 := by
  intro h
  apply halfClass_ne_zero
  exact read_class.symm.trans ((congrArg read.hom h).trans read.hom.map_zero)

theorem cohomologyClass_two : 2 • cohomologyClass = 0 := by
  change 2 • (ContinuousCohomology.toModuleCatHomologyIso cokernel 1).inv.hom nativeClass = 0
  rw [← map_nsmul, nativeClass_two, map_zero]

theorem cohomologyClass_three : 3 • cohomologyClass = cohomologyClass := by
  change (2 + 1) • cohomologyClass = cohomologyClass
  rw [succ_nsmul, cohomologyClass_two, zero_add]

/-- The coefficient scalar map is applied to the original cohomology class. -/
def coefficientScalarThree : cokernel ⟶ cokernel := 3 • 𝟙 cokernel

def scalarThreeClass : continuousCohomology 1 cokernel :=
  ContinuousCohomology.map (.id G) coefficientScalarThree 1 cohomologyClass

theorem scalarThreeClass_eq_class : scalarThreeClass = cohomologyClass := by
  unfold scalarThreeClass coefficientScalarThree
  rw [ContinuousCohomology.map_nsmul, ContinuousCohomology.map_id]
  change 3 • cohomologyClass = cohomologyClass
  exact cohomologyClass_three

theorem scalarThreeClass_ne_zero : scalarThreeClass ≠ 0 := by
  rw [scalarThreeClass_eq_class]
  exact cohomologyClass_ne_zero

def connectingClass : continuousCohomology 2 quotient :=
  (connectingDimensionShiftIso original original_open 1 (by decide)).hom.hom cohomologyClass

theorem connectingClass_eq_delta : connectingClass =
    (ContinuousCohomology.δ
      (TopRep.FractionRationalization.rationalSequence_contShortExact
        (K := ℚ) original original_open) 1 2 rfl).hom cohomologyClass := by
  unfold connectingClass connectingDimensionShiftIso
  rw [TopRep.FractionRationalization.cokernelToQuotientDimensionShiftIso_hom]

theorem connectingClass_ne_zero : connectingClass ≠ 0 := by
  let e := connectingDimensionShiftIso original original_open 1 (by decide)
  have hi : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  intro h
  exact cohomologyClass_ne_zero (hi (h.trans e.hom.hom.map_zero.symm))

theorem connectingClass_two : 2 • connectingClass = 0 := by
  change 2 • (connectingDimensionShiftIso original original_open 1 (by decide)).hom.hom
    cohomologyClass = 0
  rw [← map_nsmul, cohomologyClass_two, map_zero]

theorem connectingClass_three : 3 • connectingClass = connectingClass := by
  change (2 + 1) • connectingClass = connectingClass
  rw [succ_nsmul, connectingClass_two, zero_add]

theorem delta_scalarThreeClass :
    (ContinuousCohomology.δ
      (TopRep.FractionRationalization.rationalSequence_contShortExact
        (K := ℚ) original original_open) 1 2 rfl).hom scalarThreeClass = connectingClass := by
  rw [scalarThreeClass_eq_class]
  exact connectingClass_eq_delta.symm

theorem connectingMap_ne_zero : ContinuousCohomology.δ
    (TopRep.FractionRationalization.rationalSequence_contShortExact
      (K := ℚ) original original_open) 1 2 rfl ≠ 0 := by
  intro h
  apply connectingClass_ne_zero
  exact connectingClass_eq_delta.trans
    (congrArg (fun f => f.hom cohomologyClass) h)

/-- The scalar-three endomorphism of the rationalized coefficient object. -/
def scalarThree : rational ⟶ rational := 3 • 𝟙 rational

def rationalizedUnit : rational :=
  TopRep.FractionRationalization.map (K := ℚ) original (1 : S)

theorem tensorRead_unit : tensorRead rationalizedUnit = 1 := by
  rw [rationalizedUnit, tensorRead_map, map_one]

theorem tensorRead_scalarThree : tensorRead (scalarThree rationalizedUnit) = 3 := by
  change tensorRead (3 • rationalizedUnit) = 3
  rw [map_nsmul, tensorRead_unit]
  norm_num

theorem scalarThree_unit_ne_unit : scalarThree rationalizedUnit ≠ rationalizedUnit := by
  intro h
  have hbad := (tensorRead_scalarThree.symm.trans
    ((congrArg tensorRead h).trans tensorRead_unit))
  norm_num at hbad

theorem scalarThree_unit_ne_zero : scalarThree rationalizedUnit ≠ 0 := by
  intro h
  have hbad := tensorRead_scalarThree.symm.trans
    ((congrArg tensorRead h).trans tensorRead.map_zero)
  norm_num at hbad

theorem scalarThree_isIso : IsIso scalarThree :=
  TopRep.FractionRationalization.rationalObject_nsmul_id_isIso
    (K := ℚ) original 3 (by decide)

theorem rational_positive_isZero (n : ℕ) :
    IsZero (continuousCohomology (n + 1) rational).toModuleCat :=
  TopRep.FractionRationalization.rationalObject_continuousCohomology_isZero
    (K := ℚ) original original_open n

/-- The characteristic-zero theorem also applies to the literal discrete rational line. -/
def rationalLine : TopRep ℚ G :=
  TopRep.ofDiscreteRepresentation (Representation.trivial ℚ G ℚ)

theorem rationalLine_positive_isZero (n : ℕ) :
    IsZero (continuousCohomology (n + 1) rationalLine).toModuleCat :=
  ContinuousCohomology.isZero_succ_of_discrete_charZero rationalLine
    (fun _ => isOpen_discrete _) n

end TwoLocalRationalizationConnectingTests
