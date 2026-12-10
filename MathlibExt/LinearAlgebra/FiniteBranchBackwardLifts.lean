/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Finsupp.Option
public import Lean.Elab.Tactic.Omega

/-!
# Finite backward lifts without a compatible infinite lift

Each finite branch has one shared root. The linear map shifts a branch down
one place, sending its first vector to that root and the root to zero.
The root has backward lifts of every finite length, but no compatible
infinite backward chain. All objects and maps are explicitly constructed.

The final domain equivalence gives an explicit basis isomorphism that
absorbs one extra root into an infinite tail. It does not identify a given
spectral-sequence quotient or assert a general convergence theorem.
-/

@[expose] public noncomputable section

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

abbrev Branches := Π₀ m : ℕ, Fin (m + 1) → k

abbrev Space := k × Branches k

/-- A finite branch shifts toward its first coordinate. -/
def shift (m : ℕ) : (Fin (m + 1) → k) →ₗ[k] Fin (m + 1) → k where
  toFun f j := if h : j.val + 1 < m + 1 then f ⟨j.val + 1, h⟩ else 0
  map_add' f g := by
    funext j
    by_cases h : j.val + 1 < m + 1 <;> simp [h]
  map_smul' a f := by
    funext j
    by_cases h : j.val + 1 < m + 1 <;> simp [h]

@[simp]
theorem shift_apply (m : ℕ) (f : Fin (m + 1) → k) (j : Fin (m + 1)) :
    shift k m f j = if h : j.val + 1 < m + 1 then f ⟨j.val + 1, h⟩ else 0 := rfl

/-- Every compatible infinite backward chain on a finite branch is zero. -/
theorem shift_backwardChain_zero (m : ℕ) (v : ℕ → Fin (m + 1) → k)
    (hv : ∀ n, shift k m (v (n + 1)) = v n) (n : ℕ) : v n = 0 := by
  have haux : ∀ d n (j : Fin (m + 1)), j.val + d = m → v n j = 0 := by
    intro d
    induction d with
    | zero =>
        intro n j hj
        have hlast : ¬ j.val + 1 < m + 1 := by omega
        simpa only [shift_apply, dif_neg hlast] using (congrFun (hv n) j).symm
    | succ d ih =>
        intro n j hj
        have hnext : j.val + 1 < m + 1 := by omega
        have hstep : v n j = v (n + 1) ⟨j.val + 1, hnext⟩ := by
          simpa only [shift_apply, dif_pos hnext] using (congrFun (hv n) j).symm
        exact hstep.trans (ih (n + 1) ⟨j.val + 1, hnext⟩ (by omega))
  funext j
  exact haux (m - j.val) n j (by omega)

/-- The first coordinate of a branch, viewed as a linear map. -/
def first (m : ℕ) : (Fin (m + 1) → k) →ₗ[k] k where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The shared root receives the finite sum of the first branch coordinates. -/
def rootSum : Branches k →ₗ[k] k := DFinsupp.lsum k (first k)

/-- The actual shared-root linear map, including its finite-support domain. -/
def step : Space k →ₗ[k] Space k :=
  ((rootSum k).prod (DFinsupp.mapRange.linearMap (shift k))).comp
    (LinearMap.snd k k (Branches k))

def root (a : k) : Space k := (a, 0)

def node (m : ℕ) (j : Fin (m + 1)) (a : k) : Space k :=
  (0, DFinsupp.single m (Pi.single j a))

@[simp]
theorem step_fst (x : Space k) : (step k x).1 = rootSum k x.2 := rfl

@[simp]
theorem step_branch (x : Space k) (m : ℕ) :
    (step k x).2 m = shift k m (x.2 m) := rfl

@[simp]
theorem step_root (a : k) : step k (root k a) = 0 := by
  change (rootSum k 0, DFinsupp.mapRange.linearMap (shift k) 0) = 0
  simp

/-- The shift of a basis vector is the previous basis vector, or zero at the root end. -/
theorem shift_single (m : ℕ) (j : Fin (m + 1)) (a : k) :
    shift k m (Pi.single j a) =
      if h : j.val = 0 then 0 else Pi.single ⟨j.val - 1, by omega⟩ a := by
  by_cases hj : j.val = 0
  · simp only [dif_pos hj]
    funext i
    by_cases hnext : i.val + 1 < m + 1
    · have hne : j.val ≠ i.val + 1 := by omega
      simp [shift_apply, hnext, Pi.single_apply, Fin.ext_iff, hne]
    · simp [shift_apply, hnext]
  · simp only [dif_neg hj]
    funext i
    by_cases hnext : i.val + 1 < m + 1
    · by_cases hji : j.val = i.val + 1
      · have hprev : j.val - 1 = i.val := by omega
        simp [shift_apply, hnext, Pi.single_apply, Fin.ext_iff, hji, hprev]
      · have hprev : j.val - 1 ≠ i.val := by omega
        simp [shift_apply, hnext, Pi.single_apply, Fin.ext_iff, hji, hprev]
    · have hprev : j.val - 1 ≠ i.val := by omega
      simp [shift_apply, hnext, Pi.single_apply, Fin.ext_iff, hprev]

/-- Every first branch vector goes to the same root. -/
theorem step_node (m : ℕ) (j : Fin (m + 1)) (a : k) :
    step k (node k m j a) =
      if h : j.val = 0 then root k a else node k m ⟨j.val - 1, by omega⟩ a := by
  by_cases hj : j.val = 0
  · rw [dif_pos hj]
    have hj0 : j = 0 := Fin.ext hj
    subst j
    apply Prod.ext
    · simp [step_fst, node, rootSum, DFinsupp.lsum_single, first, root]
    · change DFinsupp.mapRange.linearMap (shift k)
        (DFinsupp.single m (Pi.single (0 : Fin (m + 1)) a)) = 0
      simp [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single, shift_single]
  · rw [dif_neg hj]
    apply Prod.ext
    · have hj0 : j ≠ 0 := by intro h; exact hj (congrArg Fin.val h)
      simp [step_fst, node, rootSum, DFinsupp.lsum_single, first, root, hj, hj0]
    · change DFinsupp.mapRange.linearMap (shift k)
        (DFinsupp.single m (Pi.single j a)) =
          DFinsupp.single m (Pi.single (⟨j.val - 1, by omega⟩ : Fin (m + 1)) a)
      simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single,
        shift_single, dif_neg hj]

/-- A finite backward lift along one sufficiently long actual branch. -/
def finiteLift (r : ℕ) (a : k) (i : Fin (r + 1)) : Space k :=
  if h : i.val = 0 then root k a else node k r ⟨i.val - 1, by omega⟩ a

@[simp]
theorem finiteLift_zero (r : ℕ) (a : k) : finiteLift k r a 0 = root k a := by
  simp [finiteLift]

theorem finiteLift_succ (r : ℕ) (a : k) (i : Fin r) :
    finiteLift k r a i.succ = node k r i.castSucc a := by
  have hi : i.val + 1 ≠ 0 := by omega
  simp only [finiteLift, Fin.val_succ, dif_neg hi, Nat.add_sub_cancel]
  rfl

/-- The actual root has compatible backward lifts of every finite length. -/
theorem finiteLift_step (r : ℕ) (a : k) (i : Fin r) :
    step k (finiteLift k r a i.succ) = finiteLift k r a i.castSucc := by
  rw [finiteLift_succ, step_node]
  by_cases hi : i.val = 0
  · simp [finiteLift, hi]
  · simp [finiteLift, hi]

/-- An infinite compatible chain would have zero coordinates on every finite
branch and then a zero shared root. This uses actual maps, not an assumed limit. -/
theorem backwardChain_zero (v : ℕ → Space k)
    (hv : ∀ n, step k (v (n + 1)) = v n) (n : ℕ) : v n = 0 := by
  have hbranches (n : ℕ) : (v n).2 = 0 := by
    apply DFinsupp.ext
    intro m
    apply shift_backwardChain_zero k m (fun n => (v n).2 m)
    intro n
    simpa only [step_branch] using congrArg (fun x : Space k => x.2 m) (hv n)
  have hroot : (v n).1 = 0 := by
    rw [← hv n, step_fst, hbranches (n + 1), LinearMap.map_zero]
  exact Prod.ext hroot (hbranches n)

/-- A nonzero root has finite lifts of every length and no infinite compatible lift. -/
theorem finite_lifts_without_infinite_lift (a : k) (ha : a ≠ 0) :
    (∀ r : ℕ, ∃ v : Fin (r + 1) → Space k,
      v 0 = root k a ∧ ∀ i : Fin r, step k (v i.succ) = v i.castSucc) ∧
    ¬ ∃ v : ℕ → Space k, v 0 = root k a ∧ ∀ n, step k (v (n + 1)) = v n := by
  constructor
  · intro r
    exact ⟨finiteLift k r a, finiteLift_zero k r a, finiteLift_step k r a⟩
  · rintro ⟨v, hzero, hv⟩
    have h : root k a = 0 := hzero.symm.trans (backwardChain_zero k v hv 0)
    exact ha (congrArg Prod.fst h)

abbrev TailIndex (p : ℕ) := {m : ℕ // p ≤ m}

/-- The extra root and the actual infinite tail have an explicit index bijection. -/
def tailExtraIndexEquiv (p : ℕ) : Option (TailIndex p) ≃ TailIndex p where
  toFun
    | none => ⟨p, le_rfl⟩
    | some m => ⟨m.val + 1, by omega⟩
  invFun m := if h : m.val = p then none else some ⟨m.val - 1, by omega⟩
  left_inv i := by
    cases i with
    | none => simp
    | some m =>
        have hne : m.val + 1 ≠ p := by omega
        simp only [dif_neg hne]
        congr 1
        apply Subtype.ext
        simp
  right_inv m := by
    by_cases h : m.val = p
    · simp only [dif_pos h]
      apply Subtype.ext
      exact h.symm
    · simp only [dif_neg h]
      apply Subtype.ext
      dsimp
      omega

/-- A genuine linear isomorphism given by the explicit basis bijection;
the extra root goes to the first tail basis vector and every old vector shifts. -/
def tailBasisAbsorption (p : ℕ) :
    (Option (TailIndex p) →₀ k) ≃ₗ[k] (TailIndex p →₀ k) :=
  Finsupp.domLCongr (tailExtraIndexEquiv p)

@[simp]
theorem tailBasisAbsorption_root (p : ℕ) (a : k) :
    tailBasisAbsorption k p (Finsupp.single none a) = Finsupp.single ⟨p, le_rfl⟩ a :=
  Finsupp.domLCongr_single _ _ _

@[simp]
theorem tailBasisAbsorption_node (p : ℕ) (m : TailIndex p) (a : k) :
    tailBasisAbsorption k p (Finsupp.single (some m) a) =
      Finsupp.single ⟨m.val + 1, by omega⟩ a :=
  Finsupp.domLCongr_single _ _ _

/-- The canonical tail inclusion misses the extra root, even though the
two spaces have the explicit linear isomorphism above. -/
theorem root_not_in_range_canonical_tail (p : ℕ) (a : k) (ha : a ≠ 0) :
    Finsupp.single none a ∉ Set.range
      (fun f : TailIndex p →₀ k => f.embDomain Function.Embedding.some) := by
  rintro ⟨f, h⟩
  have hnone := congrArg (fun f : Option (TailIndex p) →₀ k => f none) h
  exact ha (by simpa only [Finsupp.embDomain_some_none, Finsupp.single_eq_same] using hnone.symm)

end LinearMap.FiniteBranchBackwardLifts
