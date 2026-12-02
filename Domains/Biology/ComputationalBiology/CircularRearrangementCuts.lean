/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

/-!
# Cuts of rearrangements of a circular genome

Draft.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CircularRearrangementCuts

open Equiv Finset

variable {n : ℕ}

/-- Signed positions. -/
abbrev SignedPos (n : ℕ) := ZMod n × Bool

/-- The bar map `i ↦ ī`, `ī ↦ i`. -/
def bar (n : ℕ) : Perm (SignedPos n) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma bar_apply (x : SignedPos n) : bar n x = (x.1, !x.2) := rfl

/-- The hyperoctahedral group: the signed permutations, those commuting with the bar map. -/
def hyperoctahedral (n : ℕ) : Subgroup (Perm (SignedPos n)) :=
  Subgroup.centralizer {bar n}

lemma mem_hyperoctahedral {α : Perm (SignedPos n)} :
    α ∈ hyperoctahedral n ↔ ∀ x, α (bar n x) = bar n (α x) := by
  rw [hyperoctahedral, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Equiv.ext_iff]
  rfl

lemma apply_bar {α : hyperoctahedral n} (x : SignedPos n) :
    α.1 (bar n x) = bar n (α.1 x) :=
  mem_hyperoctahedral.1 α.2 x

/-- The successor `c = (1, …, n)(n̄, …, 1̄)` of signed positions. -/
def nextPos (n : ℕ) : Perm (SignedPos n) where
  toFun x := (if x.2 then x.1 - 1 else x.1 + 1, x.2)
  invFun x := (if x.2 then x.1 + 1 else x.1 - 1, x.2)
  left_inv := by rintro ⟨p, _ | _⟩ <;> simp
  right_inv := by rintro ⟨p, _ | _⟩ <;> simp

@[simp] lemma nextPos_false (p : ZMod n) : nextPos n (p, false) = (p + 1, false) := rfl
@[simp] lemma nextPos_true (p : ZMod n) : nextPos n (p, true) = (p - 1, true) := rfl

/-- The rotation by `i`. -/
def rot (i : ZMod n) : Perm (SignedPos n) where
  toFun x := (x.1 + i, x.2)
  invFun x := (x.1 - i, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The reflection `p ↦ -i - p`, which inverts every region. -/
def refl (i : ZMod n) : Perm (SignedPos n) where
  toFun x := (-i - x.1, !x.2)
  invFun x := (-i - x.1, !x.2)
  left_inv := by rintro ⟨p, b⟩; simp only [Bool.not_not, Prod.mk.injEq, and_true]; ring
  right_inv := by rintro ⟨p, b⟩; simp only [Bool.not_not, Prod.mk.injEq, and_true]; ring

@[simp] lemma rot_apply (i : ZMod n) (x : SignedPos n) : rot i x = (x.1 + i, x.2) := rfl
@[simp] lemma refl_apply (i : ZMod n) (x : SignedPos n) : refl i x = (-i - x.1, !x.2) := rfl

/-- The rotations and reflections, indexed by Mathlib's dihedral group. -/
def dihedralFun : DihedralGroup n → Perm (SignedPos n)
  | .r i => rot i
  | .sr i => refl i

/-- Mathlib's dihedral group acting on signed positions by rotations and reflections. -/
def dihedralPerm (n : ℕ) : DihedralGroup n →* Perm (SignedPos n) where
  toFun := dihedralFun
  map_one' := by
    rw [DihedralGroup.one_def]
    ext ⟨p, b⟩ <;> simp [dihedralFun]
  map_mul' := by
    rintro (i | i) (j | j) <;> ext ⟨p, b⟩ <;>
      simp [dihedralFun, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;> ring

@[simp] lemma dihedralPerm_r (i : ZMod n) : dihedralPerm n (.r i) = rot i := rfl
@[simp] lemma dihedralPerm_sr (i : ZMod n) : dihedralPerm n (.sr i) = refl i := rfl

lemma dihedralPerm_mem (g : DihedralGroup n) : dihedralPerm n g ∈ hyperoctahedral n := by
  rw [mem_hyperoctahedral]
  cases g <;> rintro ⟨p, b⟩ <;> rfl

/-- The dihedral group as signed permutations. -/
def dihedralHom (n : ℕ) : DihedralGroup n →* hyperoctahedral n :=
  (dihedralPerm n).codRestrict _ dihedralPerm_mem

@[simp] lemma dihedralHom_apply (g : DihedralGroup n) :
    (dihedralHom n g).1 = dihedralPerm n g := rfl

/-- The dihedral subgroup `𝒟ₙ` of rotations and flips. -/
def dihedral (n : ℕ) : Subgroup (hyperoctahedral n) := (dihedralHom n).range

lemma dihedralPerm_comm_nextPos (g : DihedralGroup n) (x : SignedPos n) :
    dihedralPerm n g (nextPos n x) = nextPos n (dihedralPerm n g x) := by
  rcases x with ⟨p, _ | _⟩ <;> cases g <;>
    simp only [dihedralPerm_r, dihedralPerm_sr, rot_apply, refl_apply, nextPos_false,
      nextPos_true, Bool.not_false, Bool.not_true, Prod.mk.injEq, and_true] <;> ring

lemma dihedral_comm_nextPos {d : hyperoctahedral n} (hd : d ∈ dihedral n) (x : SignedPos n) :
    d.1 (nextPos n x) = nextPos n (d.1 x) := by
  obtain ⟨g, rfl⟩ := hd
  exact dihedralPerm_comm_nextPos g x

variable [NeZero n]

/-- The cut set: the junctions `i` (between positions `i` and `i + 1`) that `α` separates. -/
def cuts (α : Perm (SignedPos n)) : Finset (ZMod n) :=
  univ.filter fun i => α (nextPos n (i, false)) ≠ nextPos n (α (i, false))

lemma mem_cuts {α : Perm (SignedPos n)} {i : ZMod n} :
    i ∈ cuts α ↔ α (nextPos n (i, false)) ≠ nextPos n (α (i, false)) := by
  simp only [cuts, mem_filter, mem_univ, true_and]

theorem cuts_eq_compl_fix (α : Perm (SignedPos n)) :
    cuts α = univ.filter fun i => (α⁻¹ * (nextPos n)⁻¹ * α * nextPos n) (i, false) ≠ (i, false) := by
  ext i
  rw [mem_cuts, mem_filter_univ, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ne_eq, ne_eq,
    Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]

theorem cuts_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    cuts (d * α).1 = cuts α.1 := by
  ext i
  simp only [mem_cuts, Subgroup.coe_mul, Perm.mul_apply, ← dihedral_comm_nextPos hd]
  exact (d.1).injective.ne_iff

/-- Genomes, or rearrangements up to the left action of `𝒟ₙ`: the cosets `𝒟ₙ α`. -/
abbrev Genome (n : ℕ) := Quotient (QuotientGroup.rightRel (dihedral n))

/-- The cut set of a coset `𝒟ₙ α`. -/
def genomeCuts : Genome n → Finset (ZMod n) :=
  Quotient.lift (fun α => cuts α.1) fun α β h => by
    have hd := QuotientGroup.rightRel_apply.mp h
    calc cuts α.1 = cuts ((β * α⁻¹) * α).1 := (cuts_dihedral_mul hd).symm
      _ = cuts β.1 := by rw [inv_mul_cancel_right]

@[simp] lemma genomeCuts_mk (α : hyperoctahedral n) :
    genomeCuts (Quotient.mk _ α : Genome n) = cuts α.1 := rfl


/-! ### The dihedral subgroup acts freely -/

omit [NeZero n] in
lemma dihedralPerm_eq_of_apply_eq {g h : DihedralGroup n} {x : SignedPos n}
    (e : dihedralPerm n g x = dihedralPerm n h x) : g = h := by
  rcases x with ⟨p, b⟩
  cases g <;> cases h <;>
    simp only [dihedralPerm_r, dihedralPerm_sr, rot_apply, refl_apply, Prod.mk.injEq] at e
  · congr 1; linear_combination e.1
  · exact absurd e.2 (by cases b <;> decide)
  · exact absurd e.2 (by cases b <;> decide)
  · congr 1; linear_combination -e.1

omit [NeZero n] in
lemma dihedralHom_injective : Function.Injective (dihedralHom n) := fun _ _ e =>
  dihedralPerm_eq_of_apply_eq (x := (0, false)) (congrArg (fun d : hyperoctahedral n => d.1 (0, false)) e)

omit [NeZero n] in
theorem card_dihedral : Nat.card (dihedral n) = 2 * n := by
  rw [dihedral, ← Nat.card_congr (MonoidHom.ofInjective dihedralHom_injective).toEquiv,
    DihedralGroup.nat_card]

/-! ### A transversal of the cosets -/

/-- The element of `𝒟ₙ` taking a signed position to `(0, +)`. -/
def toZero (x : SignedPos n) : DihedralGroup n := if x.2 then .sr (-x.1) else .r (-x.1)

omit [NeZero n] in
lemma dihedralPerm_toZero (x : SignedPos n) : dihedralPerm n (toZero x) x = (0, false) := by
  rcases x with ⟨p, _ | _⟩ <;> simp [toZero]

/-- The representative of `𝒟ₙ α` that fixes `(0, +)`. -/
def normalize (α : hyperoctahedral n) : hyperoctahedral n :=
  dihedralHom n (toZero (α.1 (0, false))) * α

omit [NeZero n] in
lemma normalize_apply_zero (α : hyperoctahedral n) : (normalize α).1 (0, false) = (0, false) :=
  dihedralPerm_toZero _

omit [NeZero n] in
lemma normalize_eq_of_mem {α β : hyperoctahedral n} (h : β * α⁻¹ ∈ dihedral n) :
    normalize β = normalize α := by
  obtain ⟨g, hg⟩ := h
  have hβ : β = dihedralHom n g * α := by rw [hg, inv_mul_cancel_right]
  have hβ0 : β.1 (0, false) = dihedralPerm n g (α.1 (0, false)) := by rw [hβ]; rfl
  have key : toZero (β.1 (0, false)) * g = toZero (α.1 (0, false)) := by
    apply dihedralPerm_eq_of_apply_eq (x := α.1 (0, false))
    rw [map_mul, Perm.mul_apply, ← hβ0, dihedralPerm_toZero, dihedralPerm_toZero]
  rw [normalize, normalize, hβ, ← mul_assoc, ← map_mul, ← hβ, key]

/-- Rearrangements that fix `(0, +)`. -/
abbrev Stab (n : ℕ) := {α : hyperoctahedral n // α.1 (0, false) = (0, false)}

/-- Each coset `𝒟ₙ α` has exactly one element fixing `(0, +)`. -/
def genomeEquivStab : Genome n ≃ Stab n where
  toFun := Quotient.lift (fun α => ⟨normalize α, normalize_apply_zero α⟩) fun α β h =>
    Subtype.ext (normalize_eq_of_mem (QuotientGroup.rightRel_apply.mp h)).symm
  invFun s := Quotient.mk _ s.1
  left_inv := by
    rintro ⟨α⟩
    apply Quotient.sound
    change QuotientGroup.rightRel (dihedral n) (normalize α) α
    rw [QuotientGroup.rightRel_apply, normalize, mul_inv_rev, mul_inv_cancel_left]
    exact inv_mem ⟨_, rfl⟩
  right_inv := by
    rintro ⟨α, hα⟩
    apply Subtype.ext
    change normalize α = α
    rw [normalize, hα, toZero]
    simp [DihedralGroup.r_zero]

lemma genomeCuts_eq (q : Genome n) : genomeCuts q = cuts (genomeEquivStab q).1.1 := by
  induction q using Quotient.inductionOn with
  | h α => exact (cuts_dihedral_mul ⟨_, rfl⟩).symm

/-! ### Counting the hyperoctahedral group -/

omit [NeZero n] in
lemma apply_eq (α : hyperoctahedral n) (i : ZMod n) (b : Bool) :
    α.1 (i, b) = ((α.1 (i, false)).1, xor b (α.1 (i, false)).2) := by
  cases b
  · simp
  · have := apply_bar (α := α) (i, false)
    simp only [bar_apply, Bool.not_false] at this
    rw [this]; simp

/-- A signed permutation is a permutation of positions with a sign for each position. -/
def signedEquiv : hyperoctahedral n ≃ (ZMod n → Bool) × Perm (ZMod n) where
  toFun α := (fun i => (α.1 (i, false)).2,
    { toFun := fun i => (α.1 (i, false)).1
      invFun := fun j => (α.1⁻¹ (j, false)).1
      left_inv := fun i => by
        have h : α.1 ((i, (α.1 (i, false)).2)) = ((α.1 (i, false)).1, false) := by
          rw [apply_eq]; simp
        simp only [Perm.inv_eq_iff_eq.mpr h.symm]
      right_inv := fun j => by
        dsimp only
        obtain ⟨⟨z1, z2⟩, hz⟩ : ∃ z, α.1⁻¹ (j, false) = z := ⟨_, rfl⟩
        have h := Perm.inv_eq_iff_eq.mp hz
        rw [hz]
        rw [apply_eq] at h
        exact (Prod.mk.inj h.symm).1 })
  invFun e := ⟨
    { toFun := fun x => (e.2 x.1, xor x.2 (e.1 x.1))
      invFun := fun y => (e.2.symm y.1, xor y.2 (e.1 (e.2.symm y.1)))
      left_inv := fun x => by simp
      right_inv := fun y => by simp },
    mem_hyperoctahedral.2 fun x => by simp⟩
  left_inv α := by
    apply Subtype.ext
    ext ⟨i, b⟩ <;> simp [apply_eq α i b]
  right_inv := by
    rintro ⟨ε, π⟩
    refine Prod.ext ?_ ?_
    · funext i; simp
    · ext i; simp

theorem card_hyperoctahedral : Nat.card (hyperoctahedral n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr signedEquiv, Nat.card_prod, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]

theorem card_genome : Nat.card (Genome n) * (2 * n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _), ← card_dihedral,
    ← card_hyperoctahedral]
  exact (dihedral n).index_mul_card

/-! ### Right multiplication shifts the cut set -/

lemma mem_cuts_mul_rot (α : Perm (SignedPos n)) (s i : ZMod n) :
    i ∈ cuts (α * rot s) ↔ i + s ∈ cuts α := by
  simp only [mem_cuts, Perm.mul_apply, rot_apply, nextPos_false, add_right_comm]

/-- Right multiplication by a signed permutation, on cosets. -/
def mulRight (g : hyperoctahedral n) : Genome n ≃ Genome n where
  toFun := Quotient.map' (· * g) fun a b h => by
    change QuotientGroup.rightRel _ a b at h
    change QuotientGroup.rightRel _ (a * g) (b * g)
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  invFun := Quotient.map' (· * g⁻¹) fun a b h => by
    change QuotientGroup.rightRel _ a b at h
    change QuotientGroup.rightRel _ (a * g⁻¹) (b * g⁻¹)
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  left_inv := by
    rintro ⟨α⟩
    change Quot.mk _ (α * g * g⁻¹) = Quot.mk _ α
    rw [mul_inv_cancel_right]
  right_inv := by
    rintro ⟨α⟩
    change Quot.mk _ (α * g⁻¹ * g) = Quot.mk _ α
    rw [inv_mul_cancel_right]

lemma genomeCuts_mulRight_rot (s : ZMod n) (q : Genome n) :
    genomeCuts (mulRight ⟨rot s, dihedralPerm_mem (.r s)⟩ q) =
      (genomeCuts q).map (Equiv.subRight s).toEmbedding := by
  induction q using Quotient.inductionOn with
  | h α =>
    ext i
    change i ∈ cuts (α.1 * rot s) ↔ _
    rw [mem_cuts_mul_rot, Finset.mem_map_equiv]
    rfl

end Domains.Biology.ComputationalBiology.CircularRearrangementCuts
