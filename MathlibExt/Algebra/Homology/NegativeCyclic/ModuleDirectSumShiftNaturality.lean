/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftRoosAnnihilator
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Original coefficient naturality in one fixed lifted module category

Let $R$ be a ring and let $M,N,P$ be modules with independent carrier
universes $v,w,z$. Fix the common carrier universe $H=\max(v,w,z)$.
Each original direct-sum shift tower is postcomposed with the native
module-universe lift into $\operatorname{ModuleCat}_H(R)$.

A linear map $f:M\to N$ still acts on the original finitely supported
coefficients. Its categorical tower map acts through the canonical native
lift readout $x\mapsto\operatorname{up}(f_*(\operatorname{down}x))$.
All identity, composition, product, and Roos equations below use this one
fixed common category. The constant coefficient vectors are the actual
lifts of the original representatives $(me_0)_i$.

The induced native Roos map sends the actual lifted class of $m$ to that
of $f(m)$, and kills it exactly when $f(m)=0$. The zero criterion is
proved from the original finite-support recurrence after the canonical
lift readout, rather than from an assumed cokernel comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w z

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {P : Type z} [AddCommGroup P] [Module R P]

/-- **Actual original direct-sum coefficient map.**

For $f:M\to N$, the map $V_M\to V_N$ applies $f$ to every
original finitely supported coefficient. The native map-range linear map
retains the original index and finite support, with independent carrier
universes for $M$ and $N$.

Source: derived here. -/
def moduleDirectSumCoefficientMap (f : M →ₗ[R] N) : (ℕ →₀ M) →ₗ[R] ℕ →₀ N :=
  Finsupp.mapRange.linearMap f

/-- **Original coefficient map commutes with the direct-sum shift.**

For every $x\in V_M$, applying $f$ after the original shift gives the
same vector as shifting after applying $f$. Both sides retain each
original coefficient at its successor index.

Source: derived here. -/
theorem moduleDirectSumCoefficientMap_shift (f : M →ₗ[R] N) (x : ℕ →₀ M) :
    moduleDirectSumCoefficientMap R f (moduleDirectSumShift R M x) =
      moduleDirectSumShift R N (moduleDirectSumCoefficientMap R f x) := by
  ext i
  cases i with
  | zero => simp [moduleDirectSumCoefficientMap]
  | succ i => simp [moduleDirectSumCoefficientMap]

local notation "TM" => moduleDirectSumShiftTower R M ⋙
  ModuleCat.uliftFunctor.{max v w z, v} R
local notation "TN" => moduleDirectSumShiftTower R N ⋙
  ModuleCat.uliftFunctor.{max v w z, w} R
local notation "TP" => moduleDirectSumShiftTower R P ⋙
  ModuleCat.uliftFunctor.{max v w z, z} R

/-- **Actual canonical coefficient row map in the fixed common category.**

For the common universe $H$, the row map sends a lifted vector $x$ to
$\operatorname{up}(f_*(\operatorname{down}x))$. Its source and target
are the native lifts of the original direct-sum modules.

Source: derived here. -/
def moduleDirectSumShiftLiftedRowMap (f : M →ₗ[R] N) : TM.obj (op 0) ⟶ TN.obj (op 0) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((moduleDirectSumCoefficientMap R f).comp ULift.moduleEquiv.toLinearMap))

/-- **Original down-readout of the common-category coefficient row map.**

The canonical down-readout of the actual row map is precisely the
original finitely supported coefficient map $f_*$. Thus no original
coefficient or index is changed by the common-category lift.

Source: derived here. -/
theorem moduleDirectSumShiftLiftedRowMap_down (f : M →ₗ[R] N)
    (x : ULift.{max v w z, v} (ℕ →₀ M)) :
    (moduleDirectSumShiftLiftedRowMap R f x).down =
      moduleDirectSumCoefficientMap R f x.down := rfl

/-- **Actual native inverse-tower coefficient morphism in one common category.**

The lifted original towers are objects of the same
$\operatorname{ModuleCat}_H(R)$. The actual row maps form a native
natural transformation because the original coefficient map commutes
with the shift.

Source: derived here. -/
def moduleDirectSumShiftTowerMap (f : M →ₗ[R] N) : TM ⟶ TN :=
  NatTrans.ofOpSequence (fun _ => moduleDirectSumShiftLiftedRowMap R f)
    (fun i => by
      rw [Functor.comp_map, Functor.comp_map,
        moduleDirectSumShiftTower_bond, moduleDirectSumShiftTower_bond]
      ext x
      change ULift.up (moduleDirectSumCoefficientMap R f
          (moduleDirectSumShift R M x.down)) =
        ULift.up (moduleDirectSumShift R N (moduleDirectSumCoefficientMap R f x.down))
      congr 1
      exact moduleDirectSumCoefficientMap_shift R f x.down)

/-- **Identity law in the fixed common lifted module category.**

For the chosen common universe $H$, the tower map of the identity
coefficient map is the identity on the same native lifted original tower.
The universe is fixed before forming either side.

Source: derived here. -/
@[simp]
theorem moduleDirectSumShiftTowerMap_id :
    (show TM ⟶ TM from moduleDirectSumShiftTowerMap R (LinearMap.id : M →ₗ[R] M)) =
      𝟙 TM := by
  ext i x
  change ULift.up ((Finsupp.mapRange.linearMap (LinearMap.id : M →ₗ[R] M)) x.down) = x
  rw [Finsupp.mapRange.linearMap_id]
  cases x
  rfl

/-- **Ordered composition law in one fixed common lifted category.**

For $f:M\to N$ and $g:N\to P$, all three lifted towers use the same
common universe $H$. The actual map of $g\circ f$ is the ordered
composite of the two original common-category tower maps.

Source: derived here. -/
theorem moduleDirectSumShiftTowerMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (show TM ⟶ TP from moduleDirectSumShiftTowerMap R (g.comp f)) =
      (show TM ⟶ TN from moduleDirectSumShiftTowerMap R f) ≫
        (show TN ⟶ TP from moduleDirectSumShiftTowerMap R g) := by
  ext i x
  change ULift.up (moduleDirectSumCoefficientMap R (g.comp f) x.down) =
    ULift.up (moduleDirectSumCoefficientMap R g (moduleDirectSumCoefficientMap R f x.down))
  congr 1
  exact congrArg (fun h => h x.down) (Finsupp.mapRange.linearMap_comp g f)

/-- **Actual lifted original coefficient vector in the fixed product category.**

The actual product map sends $m$ to the lifted representative
$(\operatorname{up}(me_0))_i$. It uses the native product isomorphism
of the fixed common-category tower.

Source: derived here. -/
def moduleDirectSumShiftLiftedProductLinear : M →ₗ[R] sequentialProduct TM :=
  (ModuleCat.piIsoPi (fun i : ℕ => TM.obj (op i))).inv.hom.comp
    { toFun := fun m _ => ULift.up (Finsupp.single 0 m)
      map_add' := by
        intro m n
        funext i
        change ULift.up (Finsupp.single 0 (m + n)) =
          ULift.up (Finsupp.single 0 m + Finsupp.single 0 n)
        congr 1
        exact Finsupp.single_add _ _ _
      map_smul' := by
        intro a m
        funext i
        change ULift.up (Finsupp.single 0 (a • m)) = ULift.up (a • Finsupp.single 0 m)
        congr 1
        exact (Finsupp.smul_single _ _ _).symm }

/-- **Canonical original down-readout of the lifted product coefficient vector.**

Every original row of the actual lifted product element reads as $me_0$
under the canonical native down-readout.

Source: derived here. -/
theorem moduleDirectSumShiftLiftedProductLinear_π (m : M) (i : ℕ) :
    (Pi.π (fun i : ℕ => TM.obj (op i)) i
      (moduleDirectSumShiftLiftedProductLinear R m)).down = Finsupp.single 0 m := by
  exact congrArg (fun h => (h (fun _ => ULift.up (Finsupp.single 0 m))).down)
    (ModuleCat.piIsoPi_inv_kernel_ι (fun i : ℕ => TM.obj (op i)) i)

/-- **Actual lifted original native Roos coefficient class.**

The class $r_m^H$ is the native cokernel projection of the actual lifted
product representative. It belongs to the Roos cokernel of the original
tower after the fixed native universe lift.

Source: derived here. -/
def moduleDirectSumShiftLiftedRoosClass (m : M) : sequentialLimOne TM :=
  sequentialLimOneπ TM (moduleDirectSumShiftLiftedProductLinear R m)

/-- **Exact zero criterion for the actual lifted original coefficient class.**

The actual lifted class is zero exactly when its original coefficient is
zero. A zero class supplies a native difference preimage; reading its
rows down gives the original finite-support recurrence and forces $m=0$.

Source: derived here. -/
theorem moduleDirectSumShiftLiftedRoosClass_eq_zero_iff (m : M) :
    moduleDirectSumShiftLiftedRoosClass R m = 0 ↔ m = 0 := by
  constructor
  · intro hzero
    have hseq := (ShortComplex.moduleCat_exact_iff
      (ShortComplex.cokernelSequence (sequentialDifference TM))).1
      (ShortComplex.cokernelSequence_exact (sequentialDifference TM))
    obtain ⟨x, hx⟩ := hseq (moduleDirectSumShiftLiftedProductLinear R m) hzero
    apply moduleDirectSumDifference_coefficient_eq_zero R M m
      (fun i => (Pi.π (fun i : ℕ => TM.obj (op i)) i x).down)
    intro i
    have hD := congrArg (fun h => (h x).down) (sequentialDifference_π TM i)
    change (Pi.π (fun i : ℕ => TM.obj (op i)) i (sequentialDifference TM x)).down =
      (Pi.π (fun i : ℕ => TM.obj (op i)) i x).down -
        (TM.map (homOfLE (Nat.le_succ i)).op
          (Pi.π (fun i : ℕ => TM.obj (op i)) (i + 1) x)).down at hD
    have hbond : TM.map (homOfLE (Nat.le_succ i)).op =
        (ModuleCat.uliftFunctor.{max v w z, v} R).map
          (ModuleCat.ofHom (moduleDirectSumShift R M)) := by
      rw [Functor.comp_map, moduleDirectSumShiftTower_bond]
    rw [hbond] at hD
    change (Pi.π (fun i : ℕ => TM.obj (op i)) i (sequentialDifference TM x)).down =
      (Pi.π (fun i : ℕ => TM.obj (op i)) i x).down -
        moduleDirectSumShift R M (Pi.π (fun i : ℕ => TM.obj (op i)) (i + 1) x).down at hD
    rw [hx, moduleDirectSumShiftLiftedProductLinear_π] at hD
    exact hD.symm
  · rintro rfl
    unfold moduleDirectSumShiftLiftedRoosClass
    rw [map_zero, map_zero]

/-- **Original lifted product-vector coefficient naturality.**

The actual product map in the common category sends the lifted original
representative of $m$ to the lifted original representative of $f(m)$.
The proof checks the canonical original row readouts.

Source: derived here. -/
theorem moduleDirectSumShiftProductElement_map (f : M →ₗ[R] N) (m : M) :
    sequentialProductMap (moduleDirectSumShiftTowerMap R f)
        (moduleDirectSumShiftLiftedProductLinear R m) =
      (show sequentialProduct TN from moduleDirectSumShiftLiftedProductLinear R (f m)) := by
  apply (ModuleCat.mono_iff_injective (ModuleCat.piIsoPi (fun i : ℕ => TN.obj (op i))).hom).1
    (by infer_instance)
  funext i
  have hπ := congrArg (fun h => (h (moduleDirectSumShiftLiftedProductLinear R m)).down)
    (sequentialProductMap_π (moduleDirectSumShiftTowerMap R f) i)
  have hdown : (Pi.π (fun i : ℕ => TN.obj (op i)) i
        (sequentialProductMap (moduleDirectSumShiftTowerMap R f)
          (moduleDirectSumShiftLiftedProductLinear R m))).down = Finsupp.single 0 (f m) := by
    simpa [moduleDirectSumShiftTowerMap, moduleDirectSumShiftLiftedRowMap,
      moduleDirectSumCoefficientMap, moduleDirectSumShiftLiftedProductLinear_π] using hπ
  apply (ULift.moduleEquiv : ULift.{max v w z, w} (ℕ →₀ N) ≃ₗ[R] (ℕ →₀ N)).injective
  have hleft := congrArg (fun h =>
      (h (sequentialProductMap (moduleDirectSumShiftTowerMap R f)
        (moduleDirectSumShiftLiftedProductLinear R m))).down)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun i : ℕ => TN.obj (op i)) i)
  have hright := congrArg (fun h =>
      (h (show sequentialProduct TN from moduleDirectSumShiftLiftedProductLinear R (f m))).down)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun i : ℕ => TN.obj (op i)) i)
  change ((ModuleCat.piIsoPi (fun i : ℕ => TN.obj (op i))).hom
      (sequentialProductMap (moduleDirectSumShiftTowerMap R f)
        (moduleDirectSumShiftLiftedProductLinear R m)) i).down =
    ((ModuleCat.piIsoPi (fun i : ℕ => TN.obj (op i))).hom
      (show sequentialProduct TN from moduleDirectSumShiftLiftedProductLinear R (f m)) i).down
  calc
    _ = (Pi.π (fun i : ℕ => TN.obj (op i)) i
        (sequentialProductMap (moduleDirectSumShiftTowerMap R f)
          (moduleDirectSumShiftLiftedProductLinear R m))).down := hleft
    _ = Finsupp.single 0 (f m) := hdown
    _ = (Pi.π (fun i : ℕ => TN.obj (op i)) i
        (show sequentialProduct TN from moduleDirectSumShiftLiftedProductLinear R (f m))).down :=
      (moduleDirectSumShiftLiftedProductLinear_π R (f m) i).symm
    _ = _ := hright.symm

/-- **Actual lifted native Roos-class coefficient naturality.**

The native Roos map in the fixed common category sends $r_m^H$ to
$r_{f(m)}^H$. It uses the original cokernel projection square and the
actual lifted product-vector equation.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_map (f : M →ₗ[R] N) (m : M) :
    sequentialLimOneMap (moduleDirectSumShiftTowerMap R f)
        (moduleDirectSumShiftLiftedRoosClass R m) =
      (show sequentialLimOne TN from moduleDirectSumShiftLiftedRoosClass R (f m)) := by
  have h := congrArg (fun h => h (moduleDirectSumShiftLiftedProductLinear R m))
    (sequentialLimOneπ_comp_map (moduleDirectSumShiftTowerMap R f))
  change sequentialLimOneMap (moduleDirectSumShiftTowerMap R f)
      (moduleDirectSumShiftLiftedRoosClass R m) =
    sequentialLimOneπ TN (sequentialProductMap (moduleDirectSumShiftTowerMap R f)
      (moduleDirectSumShiftLiftedProductLinear R m)) at h
  rw [moduleDirectSumShiftProductElement_map] at h
  exact h

/-- **Exact original coefficient kernel of the actual common-category Roos map.**

The native Roos map kills the actual lifted class of $m$ exactly when
$f(m)=0$. This follows from the original class-map equation and the
proved lifted zero criterion, with no expected cokernel comparison.

Source: derived here. -/
theorem moduleDirectSumShiftRoosClass_map_eq_zero_iff (f : M →ₗ[R] N) (m : M) :
    sequentialLimOneMap (moduleDirectSumShiftTowerMap R f)
        (moduleDirectSumShiftLiftedRoosClass R m) = 0 ↔ f m = 0 := by
  rw [moduleDirectSumShiftRoosClass_map, moduleDirectSumShiftLiftedRoosClass_eq_zero_iff]

end CochainComplex.NegativeCyclic
