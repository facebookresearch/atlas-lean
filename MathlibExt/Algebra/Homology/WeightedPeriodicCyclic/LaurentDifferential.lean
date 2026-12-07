/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct
public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns

/-!
# The actual mixed differential on bounded Laurent coefficients

At exponent j the factor is G(p+j)^(n-2j). The differential is the
original internal differential plus the mixed entry from exponent j-1.
It preserves every lower-support bound. Its square is earned locally
from the actual three-column negative model, so no inverse-limit or
homology outcome is supplied.

An actual normalized negative model is required at each ground weight.
The integer-indexed product is only the ambient space for writing rows;
the periodic complex below has bounded-below Laurent coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The literal weighted factor at a Laurent exponent. -/
abbrev factors (j : ℤ) : ModuleCat.{u} R := (G.weight (p + j)).X (n - 2 * j)

/-- The original incoming mixed map from exponent j-1, with its actual degree and weight transport. -/
def mixedEntry (j : ℤ) : factors G p n (j - 1) ⟶ factors G p (n + 1) j :=
  (G.epsilon (p + (j - 1))).v (n - 2 * (j - 1)) (n + 1 - 2 * j) (by omega) ≫
    eqToHom (by congr 2; omega)

/-- The actual d+uε rows on the ambient coefficient indexing product. -/
def ambient : ModuleCat.of R (∀ j : ℤ, factors G p n j) ⟶
    ModuleCat.of R (∀ j : ℤ, factors G p (n + 1) j) := ModuleCat.ofHom
  { toFun x j := (G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j) (x j) +
      mixedEntry G p n j (x (j - 1))
    map_add' := by intro x y; funext j; simp only [Pi.add_apply, map_add]; abel
    map_smul' := by intro r x; funext j; simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply] }

/-- The actual mixed rows preserve a genuine Laurent lower-support bound. -/
theorem ambient_supported {x : ∀ j : ℤ, factors G p n j} {k : ℕ}
    (hx : LaurentProduct.Supported (factors G p n) x k) :
    LaurentProduct.Supported (factors G p (n + 1)) (ambient G p n x) k := by
  intro j hj
  have hj' : j - 1 < -(k : ℤ) := by omega
  change (G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j) (x j) +
    mixedEntry G p n j (x (j - 1)) = 0
  rw [hx j hj, hx (j - 1) hj', map_zero, map_zero, add_zero]

/-- The actual mixed differential restricts to the bounded-below Laurent module. -/
def differential : LaurentProduct.laurent (factors G p n) ⟶
    LaurentProduct.laurent (factors G p (n + 1)) := ModuleCat.ofHom
  { toFun x := ⟨ambient G p n x.val, by
      obtain ⟨k, hk⟩ := x.property
      exact ⟨k, ambient_supported G p n hk⟩⟩
    map_add' := by intro x y; apply Subtype.ext; exact map_add _ _ _
    map_smul' := by intro r x; apply Subtype.ext; exact map_smul _ _ _ }

/-- The original three Laurent coefficients form their actual local three-column negative window. -/
def window (j : ℤ) (x : ∀ t : ℤ, factors G p n t) :
    FiniteColumns.term G (p + j - 2) (n - 2 * j + 4) 3 :=
  fun i => (eqToHom (by congr 2; omega) :
    factors G p n (j + (i.val : ℤ) - 2) ⟶
      (G.weight ((p + j - 2) + (i.val : ℤ))).X ((n - 2 * j + 4) - 2 * (i.val : ℤ)))
        (x (j + (i.val : ℤ) - 2))

variable {G p n} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- Every actual ambient row-square is the last entry of an earned three-column negative square. -/
theorem ambient_square (p n : ℤ) : ambient G p n ≫ ambient G p (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  ext x j
  have h := ConcreteCategory.congr_hom
    (FiniteColumns.differential_square (M (p + j - 2)) 3 (n - 2 * j + 4))
      (window G p n j x)
  have h₂ := congrArg (fun y => y (2 : Fin 3)) h
  have hw₀ : p + j - 2 = p + (j - 2) := by omega
  have hw₁ : p + j - 2 + 1 = p + (j - 1) := by omega
  have hw₂ : p + j - 2 + 2 = p + j := by omega
  have hd₀ : n - 2 * j + 4 = n - 2 * (j - 2) := by omega
  have hd₁ : n - 2 * j + 4 - 2 = n - 2 * (j - 1) := by omega
  have hd₂ : n - 2 * j + 4 - 4 = n - 2 * j := by omega
  have hd₁' : n - 2 * j + 4 + 1 - 2 = n + 1 - 2 * (j - 1) := by omega
  have hd₂' : n - 2 * j + 4 + 1 - 4 = n + 1 - 2 * j := by omega
  have hd₂'' : n - 2 * j + 4 + 1 + 1 - 4 = n + 1 + 1 - 2 * j := by omega
  have hj₁ : j + 1 - 2 = j - 1 := by omega
  have hj₂ : j + 2 - 2 = j := by omega
  simpa [ambient, mixedEntry, window, FiniteColumns.differential,
    FiniteColumns.extend, FiniteColumns.restrict, GradedMixedCochainModels.differential,
    incoming, hw₀, hw₁, hw₂, hd₀, hd₁, hd₂, hd₁', hd₂', hd₂'', hj₁, hj₂]
      using h₂

/-- The periodic Laurent differential square is earned from actual finite negative windows. -/
theorem differential_square (p n : ℤ) : differential G p n ≫ differential G p (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (ambient_square M p n) x.val

/-- The genuine bounded-Laurent periodic cochain complex for the supplied normalized ground models. -/
def complex (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => LaurentProduct.laurent (factors G p n))
    (fun n => differential G p n) (fun n => differential_square M p n)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential
