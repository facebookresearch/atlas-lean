/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosVanishingFamilies
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
meta import Lean.Elab.Tactic.Omega

/-!
# Integral power-quotient towers and their actual scalar coefficients

For any natural b, the objects are ZMod(b^(n+1)) as integral modules and all
maps are the native reductions. Native cast-surjectivity makes every original
transition epic. The original categorical Roos difference is consequently epi
and its existing cokernel is zero. Integral scalar transformations use the same
module actions; no additive section of a reduction is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.PowerQuotient

/-- The actual integral module at the original power index. -/
abbrev moduleObj (b n : ℕ) : ModuleCat ℤ := ModuleCat.of ℤ (ZMod (b ^ (n + 1)))

/-- Divisibility of the displayed original moduli. -/
theorem power_dvd (b n m : ℕ) (hnm : n ≤ m) : b ^ (n + 1) ∣ b ^ (m + 1) := by
  refine ⟨b ^ (m - n), ?_⟩
  rw [← pow_add]
  congr 1
  omega

/-- The original quotient reduction, as an actual integral linear morphism. -/
def reduction (b n m : ℕ) (hnm : n ≤ m) : moduleObj b m ⟶ moduleObj b n :=
  ModuleCat.ofHom (ZMod.castHom (power_dvd b n m hnm)
    (ZMod (b ^ (n + 1)))).toAddMonoidHom.toIntLinearMap

/-- Reduction retains every original integer class. -/
theorem reduction_intCast (b n m : ℕ) (hnm : n ≤ m) (z : ℤ) :
    (reduction b n m hnm).hom (z : ZMod (b ^ (m + 1))) = (z : ZMod (b ^ (n + 1))) := by
  change ZMod.castHom (power_dvd b n m hnm) (ZMod (b ^ (n + 1)))
    (z : ZMod (b ^ (m + 1))) = (z : ZMod (b ^ (n + 1)))
  exact map_intCast _ z

/-- Native reduction is epi; a linear section is not part of the data. -/
instance reduction_epi (b n m : ℕ) (hnm : n ≤ m) : Epi (reduction b n m hnm) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact ZMod.castHom_surjective (power_dvd b n m hnm)

/-- The same reductions form the genuine inverse tower. -/
def tower (b : ℕ) : ℕᵒᵖ ⥤ ModuleCat ℤ where
  obj n := moduleObj b n.unop
  map {n m} f := reduction b m.unop n.unop (leOfHom f.unop)
  map_id n := by
    ext x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change (reduction b n.unop n.unop le_rfl).hom (z : ZMod (b ^ (n.unop + 1))) =
      (z : ZMod (b ^ (n.unop + 1)))
    exact reduction_intCast b n.unop n.unop le_rfl z
  map_comp {n m k} f g := by
    ext x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    change (reduction b k.unop n.unop (leOfHom (f ≫ g).unop)).hom
        (z : ZMod (b ^ (n.unop + 1))) =
      (reduction b k.unop m.unop (leOfHom g.unop)).hom
        ((reduction b m.unop n.unop (leOfHom f.unop)).hom
          (z : ZMod (b ^ (n.unop + 1))))
    rw [reduction_intCast, reduction_intCast, reduction_intCast]

@[simp]
theorem tower_obj (b n : ℕ) : (tower b).obj (op n) = moduleObj b n := rfl

/-- Every displayed original successor transition is epic. -/
instance tower_transition_epi (b n : ℕ) : Epi ((tower b).map (homOfLE (Nat.le_succ n)).op) :=
  reduction_epi b n (n + 1) (Nat.le_succ n)

/-- The original whole product difference is epic. -/
theorem tower_difference_epi (b : ℕ) : Epi (sequentialDifference (tower b)) :=
  moduleRoos_difference_epi (tower b) (tower_transition_epi b)

/-- The existing Roos cokernel of the actual power-quotient tower vanishes. -/
theorem tower_limOne_isZero (b : ℕ) : IsZero (sequentialLimOne (tower b)) :=
  moduleRoos_limOne_isZero (tower b) (tower_transition_epi b)

/-- The original integral scalar action is a coefficient transformation of this same tower. -/
def scalar (b : ℕ) (z : ℤ) : tower b ⟶ tower b where
  app n := ModuleCat.ofHom (LinearMap.lsmul ℤ (ZMod (b ^ (n.unop + 1))) z)
  naturality n m f := by
    ext x
    change z • ((tower b).map f).hom x = ((tower b).map f).hom (z • x)
    exact (((tower b).map f).hom.map_smul z x).symm

/-- Each actual coefficient component is the same integral multiplication. -/
theorem scalar_apply (b : ℕ) (z : ℤ) (n : ℕ) (x : ZMod (b ^ (n + 1))) :
    ((scalar b z).app (op n)).hom x = z • x := rfl

/-- Identity integer coefficient gives the actual identity tower transformation. -/
theorem scalar_one (b : ℕ) : scalar b 1 = 𝟙 (tower b) := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (1 : ℤ) • x = x
  exact one_smul _ _

/-- Zero integer coefficient gives the actual zero tower transformation. -/
theorem scalar_zero (b : ℕ) : scalar b 0 = 0 := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (0 : ℤ) • x = 0
  exact zero_smul _ _

/-- Composition uses actual integer multiplication on every original module. -/
theorem scalar_comp (b : ℕ) (z w : ℤ) : scalar b z ≫ scalar b w = scalar b (z * w) := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change w • (z • x) = (z * w) • x
  rw [smul_smul, mul_comm]

/-- Even noninvertible integral coefficients induce an Iso on the earned zero Roos cokernel. -/
theorem scalar_limOneMap_isIso (b : ℕ) (z : ℤ) : IsIso (sequentialLimOneMap (scalar b z)) :=
  moduleRoos_map_isIso (scalar b z) 0 0
    (fun m _ => tower_transition_epi b m) (fun m _ => tower_transition_epi b m)

end CategoryTheory.Limits.PowerQuotient
