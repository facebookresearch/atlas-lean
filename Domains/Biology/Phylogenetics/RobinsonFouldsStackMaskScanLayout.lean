/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskBoundary
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackScanFamily

/-!
# Stack layouts for the complete RF mask scans

Each coordinate has private binary, unary, fuel-copy and successor stacks.
All coordinates share the unchanged physical vertex count. The mask table,
key table and scratch of the local row programs are outside these slots.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type}

-- The data on stacks 0–27 are in the layout of the local mask rows.
def maskRowStacks (k : Fin 36 ↪ K) : Fin 28 ↪ K where
  toFun i := k (Fin.castLE (by decide : 28 ≤ 36) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 36 => j.val) (k.injective h))

-- Each coordinate's layout is fuel source, fuel copy, binary index, unary index and scratch.
def maskScanAxisSlots : Fin 4 → Fin 5 ↪ Fin 36 :=
  ![⟨![8, 28, 0, 4, 29], by decide⟩, ⟨![8, 30, 1, 5, 31], by decide⟩,
    ⟨![8, 32, 2, 6, 33], by decide⟩, ⟨![8, 34, 3, 7, 35], by decide⟩]

-- Install one coordinate in the overall mask workspace.
def maskScanAxis (k : Fin 36 ↪ K) (i : Fin 4) : Fin 5 ↪ K := (maskScanAxisSlots i).trans k

-- The boundary scan needs only the first two vertex indices.
def maskBoundaryAxes (k : Fin 36 ↪ K) : List (Fin 5 ↪ K) := [maskScanAxis k 0, maskScanAxis k 1]

-- The agreement scan checks ordered pairs of oriented edges, using four coordinates.
def maskAgreementAxes (k : Fin 36 ↪ K) : List (Fin 5 ↪ K) :=
  [maskScanAxis k 0, maskScanAxis k 1, maskScanAxis k 2, maskScanAxis k 3]

private theorem mask_axes_disjoint : ∀ (a b : Fin 4) (i : Fin 5), a ≠ b →
    maskScanAxisSlots b i ≠ maskScanAxisSlots a 1 ∧
    maskScanAxisSlots b i ≠ maskScanAxisSlots a 2 ∧
    maskScanAxisSlots b i ≠ maskScanAxisSlots a 3 := by decide

private theorem mask_data_disjoint : ∀ (a : Fin 4) (i : Fin 36), 8 ≤ i.val → i.val < 28 →
    i ≠ maskScanAxisSlots a 1 ∧ i ≠ maskScanAxisSlots a 2 ∧ i ≠ maskScanAxisSlots a 3 := by
  decide

private theorem mask_axis_fuel_slot : ∀ (a : Fin 4), maskScanAxisSlots a 0 = 8 := by decide

private theorem mask_axis_scratch_slots : ∀ (a : Fin 4) (i : Fin 5), i ≠ 0 →
    (maskScanAxisSlots a i).val < 8 ∨ 12 ≤ (maskScanAxisSlots a i).val := by decide

/-- **Every fresh axis takes its count from the same physical vertex word.**

Source: derived here. -/
theorem maskScanAxis_fuel (k : Fin 36 ↪ K) (a : Fin 4) : maskScanAxis k a 0 = k 8 :=
  congrArg k (mask_axis_fuel_slot a)

/-- **The private workspace of an axis is initially empty.**

Source: derived here. -/
theorem maskScanAxis_empty (k : Fin 36 ↪ K) (S : Store K) (a : Fin 4) (i : Fin 5) (hi : i ≠ 0)
    (h : ∀ j : Fin 36, j.val < 8 ∨ 12 ≤ j.val → S (k j) = []) : S (maskScanAxis k a i) = [] :=
  h _ (mask_axis_scratch_slots a i hi)

variable [DecidableEq K]

/-- **A loaded row preserves the private slots of every other axis.**

Source: derived here. -/
theorem maskScanAxis_other (k : Fin 36 ↪ K) (S : Store K) (a b : Fin 4) (h : a ≠ b)
    (x : ℕ) (i : Fin 5) :
    reusedScanStore (maskScanAxis k a) S x (maskScanAxis k b i) = S (maskScanAxis k b i) := by
  obtain ⟨he₁, he₂, he₃⟩ := mask_axes_disjoint a b i h
  have h₁ : maskScanAxis k b i ≠ maskScanAxis k a 1 := k.injective.ne he₁
  have h₂ : maskScanAxis k b i ≠ maskScanAxis k a 2 := k.injective.ne he₂
  have h₃ : maskScanAxis k b i ≠ maskScanAxis k a 3 := k.injective.ne he₃
  simp only [reusedScanStore_apply, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]

/-- **Loading a row leaves the two physical sizes, data tables and all local scratch unchanged.**

Source: derived here. -/
theorem maskScanAxis_data (k : Fin 36 ↪ K) (S : Store K) (axis : Fin 4) (x : ℕ)
    (j : Fin 36) (h₀ : 8 ≤ j.val) (h₁ : j.val < 28) :
    reusedScanStore (maskScanAxis k axis) S x (k j) = S (k j) := by
  obtain ⟨he₁, he₂, he₃⟩ := mask_data_disjoint axis j h₀ h₁
  have h1 : k j ≠ maskScanAxis k axis 1 := k.injective.ne he₁
  have h2 : k j ≠ maskScanAxis k axis 2 := k.injective.ne he₂
  have h3 : k j ≠ maskScanAxis k axis 3 := k.injective.ne he₃
  simp only [reusedScanStore_apply, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- **The supplied coordinate is installed in its canonical binary form.**

Source: derived here. -/
theorem maskScanAxis_binary (k : Fin 36 ↪ K) (S : Store K) (a : Fin 4) (x : ℕ) :
    reusedScanStore (maskScanAxis k a) S x (maskScanAxis k a 2) = encodeNat x := by
  have h : maskScanAxis k a 2 ≠ maskScanAxis k a 3 := (maskScanAxis k a).injective.ne (by decide)
  simp only [reusedScanStore_apply, ite_eq_right h, ite_true]

/-- **The unary index has exactly the physical length of the supplied coordinate.**

Source: derived here. -/
theorem maskScanAxis_unary (k : Fin 36 ↪ K) (S : Store K) (a : Fin 4) (x : ℕ)
    (h : S (maskScanAxis k a 3) = []) :
    (reusedScanStore (maskScanAxis k a) S x (maskScanAxis k a 3)).length = x := by
  simp only [reusedScanStore_apply, ite_true, h, List.append_nil, List.length_replicate]

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
