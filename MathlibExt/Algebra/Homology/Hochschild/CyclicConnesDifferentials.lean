/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoordinates
import Mathlib.Tactic

/-!
# Original total differential coordinates

These formulas read the two existing totals through their native coprojections.
The alternating total uses positive b on even columns and negative b-prime on
odd columns. The regular total retains the original b and B contributions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex HomologicalComplex₂

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
local notation "c" => ComplexShape.down ℕ
local notation "Cyc" => NonUnital.cyclicBicomplex k A

/-- The native one-minus-cyclic and norm compositions vanish in both orders. -/
@[reassoc (attr := simp)]
theorem a_N (n : ℕ) : a k A n ≫ N k A n = 0 :=
  congrArg (fun f => f.f n) (NonUnital.oneSubCyclicChainMap_comp_normChainMap k A)

@[reassoc (attr := simp)]
theorem N_a (n : ℕ) : N k A n ≫ a k A n = 0 :=
  congrArg (fun f => f.f n) (NonUnital.normChainMap_comp_oneSubCyclicChainMap k A)

/-- The original norm map commutes with the two original differentials. -/
@[reassoc]
theorem N_d (n : ℕ) :
    N k A (n + 1) ≫ (NonUnital.bPrimeComplex k A).d (n + 1) n =
      (NonUnital.bComplex k A).d (n + 1) n ≫ N k A n :=
  (NonUnital.normChainMap k A).comm (n + 1) n

/-- The original one-minus-cyclic map has the reverse differential square. -/
@[reassoc]
theorem a_d (n : ℕ) :
    a k A (n + 1) ≫ (NonUnital.bComplex k A).d (n + 1) n =
      (NonUnital.bPrimeComplex k A).d (n + 1) n ≫ a k A n :=
  (NonUnital.oneSubCyclicChainMap k A).comm (n + 1) n

/-- Alternating column zero has just its original regular boundary. -/
@[reassoc]
theorem cyclicι_d_zero_column (q j j' : ℕ) (hj : q + 1 = j) (hj' : q = j') :
    cyclicι k A 0 (q + 1) j (by omega) ≫ (alternatingTotal k A).d j j' =
      (NonUnital.bComplex k A).d (q + 1) q ≫ cyclicι k A 0 q j' (by omega) := by
  change cyclicι k A 0 (q + 1) j (by omega) ≫
    (Cyc.D₁ c j j' + Cyc.D₂ c j j') = _
  rw [Preadditive.comp_add, Cyc.ι_D₁, Cyc.ι_D₂]
  rw [Cyc.d₁_eq_zero c 0 (q + 1) j' (by
    change ¬ ((c).next 0 + 1 = 0)
    omega)]
  rw [Cyc.d₂_eq c 0 (show c.Rel (q + 1) q from rfl) j' (by omega)]
  simpa only [zero_add, NonUnital.cyclicBicomplex_vertical, even_zero,
    if_pos, ComplexShape.ε₂, one_smul, cyclicι] using rfl

/-- In alternating mixed degree zero only the original horizontal map survives. -/
@[reassoc]
theorem cyclicι_d_zero_degree (p j j' : ℕ) (hj : p + 1 = j) (hj' : p = j') :
    cyclicι k A (p + 1) 0 j (by omega) ≫ (alternatingTotal k A).d j j' =
      (if Even p then a k A 0 else N k A 0) ≫ cyclicι k A p 0 j' (by omega) := by
  change cyclicι k A (p + 1) 0 j (by omega) ≫
    (Cyc.D₁ c j j' + Cyc.D₂ c j j') = _
  rw [Preadditive.comp_add, Cyc.ι_D₁, Cyc.ι_D₂,
    Cyc.d₂_eq_zero c (p + 1) 0 j' (by
      change ¬ ((c).next 0 + 1 = 0)
      omega)]
  rw [Cyc.d₁_eq c (show c.Rel (p + 1) p from rfl) 0 j' (by omega)]
  simpa only [add_zero, ComplexShape.ε₁, one_smul,
    NonUnital.cyclicBicomplex_horizontal, a, N,
    NonUnital.oneSubCyclicChainMap_f, NonUnital.normChainMap_f, cyclicι] using rfl

/-- The full alternating total differential has the literal horizontal term
and its signed b or b-prime vertical term. -/
@[reassoc]
theorem cyclicι_d (p q j j' : ℕ)
    (hj : (p + 1) + (q + 1) = j) (hj' : p + (q + 1) = j') :
    cyclicι k A (p + 1) (q + 1) j hj ≫ (alternatingTotal k A).d j j' =
      (if Even p then a k A (q + 1) else N k A (q + 1)) ≫
        cyclicι k A p (q + 1) j' hj' +
      NonUnital.signedVertical k A (p + 1) q ≫
        cyclicι k A (p + 1) q j' (by omega) := by
  change cyclicι k A (p + 1) (q + 1) j hj ≫
    (Cyc.D₁ c j j' + Cyc.D₂ c j j') = _
  rw [Preadditive.comp_add, Cyc.ι_D₁, Cyc.ι_D₂,
    Cyc.d₁_eq c (show c.Rel (p + 1) p from rfl) (q + 1) j' hj',
    Cyc.d₂_eq c (p + 1) (show c.Rel (q + 1) q from rfl) j' (by omega)]
  change (1 : ℤˣ) • (((Cyc.d (p + 1) p).f (q + 1)) ≫
      cyclicι k A p (q + 1) j' hj') +
    c.ε (p + 1) • (((Cyc.X (p + 1)).d (q + 1) q) ≫
      cyclicι k A (p + 1) q j' (by omega)) = _
  rw [one_smul, NonUnital.cyclicBicomplex_horizontal,
    ← Linear.units_smul_comp]
  rfl

/-- Regular column zero has the same original b boundary. -/
@[reassoc]
theorem connesι_d_zero_column (n j j' : ℕ) (hj : n + 1 = j) (hj' : n = j') :
    connesι k A 0 (n + 1) j (by omega) ≫ (regularTotal k A).d j j' =
      (NonUnital.bComplex k A).d (n + 1) n ≫ connesι k A 0 n j' (by omega) := by
  simpa only [connesι, zero_mul, zero_add, add_zero] using
    (regularMixed k A).connesSummandι_d_zero_column n (n + 1) n j j'
      (by omega) (by omega) (by omega) (by omega)

/-- In regular mixed degree zero, only the actual Connes boundary survives. -/
@[reassoc]
theorem connesι_d_zero_degree (p j j' : ℕ)
    (hj : 2 * (p + 1) = j) (hj' : 2 * p + 1 = j') :
    connesι k A (p + 1) 0 j (by omega) ≫ (regularTotal k A).d j j' =
      (regularMixed k A).B 0 ≫ connesι k A p 1 j' (by omega) := by
  simpa only [connesι, zero_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (regularMixed k A).connesSummandι_d_zero_degree p (p + 1) j j'
      (by omega) (by omega) (by omega)

/-- The regular total differential keeps its literal B and positive b terms. -/
@[reassoc]
theorem connesι_d (p n j j' : ℕ)
    (hj : 2 * (p + 1) + (n + 1) = j) (hj' : 2 * p + (n + 2) = j') :
    connesι k A (p + 1) (n + 1) j (by omega) ≫ (regularTotal k A).d j j' =
      (regularMixed k A).B (n + 1) ≫ connesι k A p (n + 2) j' (by omega) +
      (NonUnital.bComplex k A).d (n + 1) n ≫
        connesι k A (p + 1) n j' (by omega) := by
  simpa only [connesι, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    (regularMixed k A).connesSummandι_d p n ((n + 1) + (p + 1)) j j'
      rfl (by omega) (by omega)

end ModuleCat.Algebra.Hochschild.CyclicConnes
