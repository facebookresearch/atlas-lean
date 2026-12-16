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
import MathlibExt.Combinatorics.Enumerative.BinomialInversion

/-!
# Cuts of rearrangements of a circular genome

A signed, uni-chromosomal circular genome with `n` oriented regions is a signed permutation
`σ ∈ Hₙ` of the signed positions `±[n]` (the position paradigm), taken up to the rotations and
flips of the circle, which form a dihedral subgroup `𝒟ₙ ≤ Hₙ`: a genome is a coset `𝒟ₙ σ`, and a
rearrangement `α ∈ Hₙ`, a map from positions to positions, is taken up to the left action of
`𝒟ₙ`. With `c = (1, …, n)(n̄, …, 1̄)` the successor of signed positions, `α` cuts the junction
`i` between positions `i` and `i + 1` when `α (c i) ≠ c (α i)`.

Positions are `ZMod n`, so the source's positions `1, …, n` are `1, …, n - 1, 0` here, and
`(p, true)` is the inverted copy `p̄` of `p`.

* `hyperoctahedral`, `dihedral`, `nextPos`, `cuts`, `Genome`: the model;
* `inversion`, `segPerm`, `IsSignedInversion`, `IsSignedTransposition`, `IsBlockInterchange`:
  inversions of a segment and exchanges of two segments;
* `number_of_kCut_rearrangements`: the cut set is `[n] ∖ Fix([α, c])` and depends only on the
  coset, the classes of rearrangements with `2`, `3` and `4` cuts, and the number
  `n.choose k * a(k)` of cosets with `k` cuts.

The count follows the source's proof sketch. Each coset has one element fixing `(0, +)`. The
number of cosets with a given cut set depends only on its size: rotating the cut set changes
nothing, and a junction that is not cut can be contracted, which leaves a rearrangement of one
region fewer with the same cuts. Summing over cut sets gives
`∑ j, n.choose j * a(j) = (n - 1)! 2^(n - 1)`, the number of cosets, and binomial inversion
(`MetaMathlibExt.binomial_inversion_iff`) gives `a(k)`. With one coset per cut set of size `2`
and four per cut set of size `3`, the signed inversions and the signed transpositions are all the
cosets with `2` and `3` cuts; for `4` cuts, the block interchanges give at most `16` of the `25`
cosets of each cut set.

## References

* J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
  *Bulletin of Mathematical Biology* 85 (2023), 107, Section 4 (preprint arXiv:2202.01968).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CircularRearrangementCuts

open Equiv Finset

variable {n : ℕ}

/-- **Signed positions of a circular genome.** The signed positions `±[n]` of a circular genome with
`n` regions: `(p, false)` is position `p : ZMod n` and `(p, true)` its inverted copy `p̄`. -/
abbrev SignedPos (n : ℕ) := ZMod n × Bool

-- The bar map `i ↦ ī`, `ī ↦ i`.
def bar (n : ℕ) : Perm (SignedPos n) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma bar_apply (x : SignedPos n) : bar n x = (x.1, !x.2) := rfl

/-- **Hyperoctahedral group of a circular genome.** The signed permutations `Hₙ` of the signed
positions: the permutations of `±[n]` that commute with the bar map `(p, b) ↦ (p, !b)`. -/
def hyperoctahedral (n : ℕ) : Subgroup (Perm (SignedPos n)) :=
  Subgroup.centralizer {bar n}

lemma mem_hyperoctahedral {α : Perm (SignedPos n)} :
    α ∈ hyperoctahedral n ↔ ∀ x, α (bar n x) = bar n (α x) := by
  rw [hyperoctahedral, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Equiv.ext_iff]
  rfl

lemma apply_bar {α : hyperoctahedral n} (x : SignedPos n) :
    α.1 (bar n x) = bar n (α.1 x) :=
  mem_hyperoctahedral.1 α.2 x

/-- **Successor of signed positions of a circular genome.** The permutation
`c = (1, …, n)(n̄, …, 1̄)` of `±[n]`: `c (p, false) = (p + 1, false)` and
`c (p, true) = (p - 1, true)`. -/
def nextPos (n : ℕ) : Perm (SignedPos n) where
  toFun x := (if x.2 then x.1 - 1 else x.1 + 1, x.2)
  invFun x := (if x.2 then x.1 + 1 else x.1 - 1, x.2)
  left_inv := by rintro ⟨p, _ | _⟩ <;> simp
  right_inv := by rintro ⟨p, _ | _⟩ <;> simp

@[simp] lemma nextPos_false (p : ZMod n) : nextPos n (p, false) = (p + 1, false) := rfl
@[simp] lemma nextPos_true (p : ZMod n) : nextPos n (p, true) = (p - 1, true) := rfl

-- The rotation by `i`.
def rot (i : ZMod n) : Perm (SignedPos n) where
  toFun x := (x.1 + i, x.2)
  invFun x := (x.1 - i, x.2)
  left_inv x := by simp
  right_inv x := by simp

-- The reflection `p ↦ -i - p`, which inverts every region.
def refl (i : ZMod n) : Perm (SignedPos n) where
  toFun x := (-i - x.1, !x.2)
  invFun x := (-i - x.1, !x.2)
  left_inv := by rintro ⟨p, b⟩; simp only [Bool.not_not, Prod.mk.injEq, and_true]; ring
  right_inv := by rintro ⟨p, b⟩; simp only [Bool.not_not, Prod.mk.injEq, and_true]; ring

@[simp] lemma rot_apply (i : ZMod n) (x : SignedPos n) : rot i x = (x.1 + i, x.2) := rfl
@[simp] lemma refl_apply (i : ZMod n) (x : SignedPos n) : refl i x = (-i - x.1, !x.2) := rfl

-- The rotations and reflections, indexed by Mathlib's dihedral group.
def dihedralFun : DihedralGroup n → Perm (SignedPos n)
  | .r i => rot i
  | .sr i => refl i

-- Mathlib's dihedral group acting on signed positions by rotations and reflections.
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

-- The dihedral group as signed permutations.
def dihedralHom (n : ℕ) : DihedralGroup n →* hyperoctahedral n :=
  (dihedralPerm n).codRestrict _ dihedralPerm_mem

@[simp] lemma dihedralHom_apply (g : DihedralGroup n) :
    (dihedralHom n g).1 = dihedralPerm n g := rfl

/-- **Dihedral subgroup of a circular genome.** The subgroup `𝒟ₙ` of `Hₙ` of the rotations
`(p, b) ↦ (p + i, b)` and the flips `(p, b) ↦ (-i - p, !b)`, for `i : ZMod n`: the image of
Mathlib's `DihedralGroup n`, `r i` acting as the rotation and `sr i` as the flip. -/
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

/-- **Cut set of a rearrangement of a circular genome.** The junctions `i : ZMod n`, between
positions `i` and `i + 1`, that `α` separates: those with `α (c (i, false)) ≠ c (α (i, false))`,
where `c` is `nextPos n`. -/
def cuts (α : Perm (SignedPos n)) : Finset (ZMod n) :=
  univ.filter fun i => α (nextPos n (i, false)) ≠ nextPos n (α (i, false))

lemma mem_cuts {α : Perm (SignedPos n)} {i : ZMod n} :
    i ∈ cuts α ↔ α (nextPos n (i, false)) ≠ nextPos n (α (i, false)) := by
  simp only [cuts, mem_filter, mem_univ, true_and]

theorem cuts_eq_compl_fix (α : Perm (SignedPos n)) :
    cuts α =
      univ.filter fun i => (α⁻¹ * (nextPos n)⁻¹ * α * nextPos n) (i, false) ≠ (i, false) := by
  ext i
  rw [mem_cuts, mem_filter_univ, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ne_eq, ne_eq,
    Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]

theorem cuts_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    cuts (d * α).1 = cuts α.1 := by
  ext i
  simp only [mem_cuts, Subgroup.coe_mul, Perm.mul_apply, ← dihedral_comm_nextPos hd]
  exact (d.1).injective.ne_iff

/-- **Circular genomes as dihedral cosets.** The cosets `𝒟ₙ α` of the signed permutations `α`:
rearrangements taken up to the left action of `𝒟ₙ`. -/
abbrev Genome (n : ℕ) := Quotient (QuotientGroup.rightRel (dihedral n))

/-- **Cut set of a coset of rearrangements of a circular genome.** The map `𝒟ₙ α ↦ cuts α` on
cosets. -/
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
  dihedralPerm_eq_of_apply_eq (x := (0, false))
    (congrArg (fun d : hyperoctahedral n => d.1 (0, false)) e)

omit [NeZero n] in
theorem card_dihedral : Nat.card (dihedral n) = 2 * n := by
  rw [dihedral, ← Nat.card_congr (MonoidHom.ofInjective dihedralHom_injective).toEquiv,
    DihedralGroup.nat_card]

/-! ### A transversal of the cosets -/

-- The element of `𝒟ₙ` taking a signed position to `(0, +)`.
def toZero (x : SignedPos n) : DihedralGroup n := if x.2 then .sr (-x.1) else .r (-x.1)

omit [NeZero n] in
lemma dihedralPerm_toZero (x : SignedPos n) : dihedralPerm n (toZero x) x = (0, false) := by
  rcases x with ⟨p, _ | _⟩ <;> simp [toZero]

-- The representative of `𝒟ₙ α` that fixes `(0, +)`.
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

-- Rearrangements that fix `(0, +)`.
abbrev Stab (n : ℕ) := {α : hyperoctahedral n // α.1 (0, false) = (0, false)}

-- Each coset `𝒟ₙ α` has exactly one element fixing `(0, +)`.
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

-- A signed permutation is a permutation of positions with a sign for each position.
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

-- Right multiplication by a signed permutation, on cosets.
def mulRight (g : hyperoctahedral n) : Genome n ≃ Genome n where
  toFun := Quotient.map' (· * g) fun a b h => by
    change QuotientGroup.rightRel _ a b at h
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  invFun := Quotient.map' (· * g⁻¹) fun a b h => by
    change QuotientGroup.rightRel _ a b at h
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


/-! ### Arithmetic of positions -/

omit [NeZero n] in
lemma val_add_one_eq {N : ℕ} [NeZero N] (y : ZMod N) :
    (y + 1).val = if y.val + 1 = N then 0 else y.val + 1 := by
  have hy := y.val_lt
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
  rcases Nat.lt_or_ge 1 N with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have hN : N = 1 := by have := NeZero.pos N; omega
    subst hN
    have : y.val = 0 := by omega
    simp [this]

omit [NeZero n] in
lemma val_sub_one_eq {N : ℕ} [NeZero N] (y : ZMod N) :
    (y - 1).val = if y.val = 0 then N - 1 else y.val - 1 := by
  have h := val_add_one_eq (y - 1)
  rw [sub_add_cancel] at h
  have h1 := (y - 1).val_lt
  split_ifs at h with h2 <;> split_ifs <;> omega

omit [NeZero n] in
lemma zmod_eq_iff {N : ℕ} [NeZero N] {x y : ZMod N} : x = y ↔ x.val = y.val :=
  (ZMod.val_injective N).eq_iff.symm

omit [NeZero n] in
lemma perm_inv_apply_self {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

/-! ### Contracting a junction that is not cut -/

section Contract

variable {m : ℕ} [NeZero m]

-- The first `m` of `m + 1` positions.
def up (p : ZMod m) : ZMod (m + 1) := (p.val : ZMod (m + 1))

-- Inverse of `up` away from the last position.
def down (y : ZMod (m + 1)) : ZMod m := (y.val : ZMod m)

omit [NeZero n] in
lemma val_up (p : ZMod m) : (up p).val = p.val :=
  ZMod.val_cast_of_lt (by have := p.val_lt; omega)

omit [NeZero n] in
lemma down_up (p : ZMod m) : down (up p) = p := by
  rw [down, val_up, ZMod.natCast_zmod_val]

omit [NeZero n] [NeZero m] in
@[deprecated "Use `ZMod.val_neg_one`." (since := "2026-12-15")]
lemma val_neg_one_succ : (-1 : ZMod (m + 1)).val = m := ZMod.val_neg_one m

omit [NeZero n] in
lemma up_down {y : ZMod (m + 1)} (hy : y.val < m) : up (down y) = y := by
  rw [zmod_eq_iff, val_up, down, ZMod.val_natCast, Nat.mod_eq_of_lt hy]

omit [NeZero n] in
lemma up_ne_neg_one (p : ZMod m) : up p ≠ -1 := by
  rw [Ne, zmod_eq_iff, val_up, ZMod.val_neg_one]
  exact ne_of_lt p.val_lt

omit [NeZero n] [NeZero m] in
lemma val_lt_of_ne_neg_one {y : ZMod (m + 1)} (hy : y ≠ -1) : y.val < m := by
  have := y.val_lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
  · exact h
  · exact absurd (zmod_eq_iff.2 (by rw [h, ZMod.val_neg_one])) hy

omit [NeZero n] in
lemma up_injective : Function.Injective (up : ZMod m → ZMod (m + 1)) := fun p q h => by
  rw [← down_up p, h, down_up]

-- `up` as an embedding.
def upEmb : ZMod m ↪ ZMod (m + 1) := ⟨up, up_injective⟩

omit [NeZero n] in
lemma zero_ne_neg_one : (0 : ZMod (m + 1)) ≠ -1 := by
  rw [Ne, zmod_eq_iff, ZMod.val_zero, ZMod.val_neg_one]
  exact (NeZero.pos m).ne

omit [NeZero n] [NeZero m] in
lemma up_zero : up (0 : ZMod m) = 0 := by simp [up]

omit [NeZero n] [NeZero m] in
lemma down_zero : down (0 : ZMod (m + 1)) = 0 := by simp [down]

-- The extension of `β` to `m + 1` positions that fixes the last one.
def extendFun (β : Perm (SignedPos m)) (x : SignedPos (m + 1)) : SignedPos (m + 1) :=
  if x.1 = -1 then x else (up (β (down x.1, x.2)).1, (β (down x.1, x.2)).2)

omit [NeZero n] in
lemma extendFun_extendFun (β : Perm (SignedPos m)) (x : SignedPos (m + 1)) :
    extendFun β⁻¹ (extendFun β x) = x := by
  rcases x with ⟨q, b⟩
  by_cases hq : q = -1
  · simp [extendFun, hq]
  · have h1 : up (β (down q, b)).1 ≠ -1 := up_ne_neg_one _
    simp only [extendFun, hq, h1, ite_false, down_up, Prod.mk.eta, perm_inv_apply_self]
    rw [up_down (val_lt_of_ne_neg_one hq)]

-- The extension of `β` to `m + 1` positions that fixes the last one.
def extend (β : Perm (SignedPos m)) : Perm (SignedPos (m + 1)) where
  toFun := extendFun β
  invFun := extendFun β⁻¹
  left_inv := extendFun_extendFun β
  right_inv x := by simpa using extendFun_extendFun β⁻¹ x

omit [NeZero n] in
lemma extend_apply (β : Perm (SignedPos m)) (x : SignedPos (m + 1)) :
    extend β x = extendFun β x := rfl

omit [NeZero n] in
lemma extend_mem {β : Perm (SignedPos m)} (hβ : β ∈ hyperoctahedral m) :
    extend β ∈ hyperoctahedral (m + 1) := by
  rw [mem_hyperoctahedral] at hβ ⊢
  rintro ⟨q, b⟩
  by_cases hq : q = -1
  · simp [extend_apply, extendFun, hq]
  · have := hβ (down q, b)
    simp only [bar_apply] at this
    simp [extend_apply, extendFun, hq, this]

omit [NeZero n] in
lemma extend_zero {β : Perm (SignedPos m)} (h0 : β (0, false) = (0, false)) :
    extend β (0, false) = (0, false) := by
  simp [extend_apply, extendFun, down_zero, h0, up_zero]

-- The restriction of `α` to the first `m` positions, when `α` fixes the last one.
def restrictFun (α : Perm (SignedPos (m + 1))) (x : SignedPos m) : SignedPos m :=
  (down (α (up x.1, x.2)).1, (α (up x.1, x.2)).2)

omit [NeZero n] in
lemma fst_ne_neg_one {α : Perm (SignedPos (m + 1))} (hα : ∀ b, α (-1, b) = (-1, b))
    (x : SignedPos m) : (α (up x.1, x.2)).1 ≠ -1 := by
  intro h
  have h2 : α (up x.1, x.2) = α (-1, (α (up x.1, x.2)).2) := by
    rw [hα]; exact Prod.ext h rfl
  exact up_ne_neg_one x.1 (congrArg Prod.fst (α.injective h2))

omit [NeZero n] [NeZero m] in
lemma inv_fix {α : Perm (SignedPos (m + 1))} (hα : ∀ b, α (-1, b) = (-1, b)) (b : Bool) :
    α⁻¹ (-1, b) = (-1, b) := by
  rw [Perm.inv_eq_iff_eq, hα]

omit [NeZero n] in
lemma restrictFun_restrictFun {α : Perm (SignedPos (m + 1))}
    (hα : ∀ b, α (-1, b) = (-1, b)) (x : SignedPos m) :
    restrictFun α⁻¹ (restrictFun α x) = x := by
  rcases x with ⟨p, b⟩
  have h1 : (α (up p, b)).1.val < m := val_lt_of_ne_neg_one (fst_ne_neg_one hα (p, b))
  simp only [restrictFun, up_down h1, Prod.mk.eta, perm_inv_apply_self, down_up]

-- The restriction of `α` to the first `m` positions, when `α` fixes the last one.
def restrict (α : Perm (SignedPos (m + 1))) (hα : ∀ b, α (-1, b) = (-1, b)) :
    Perm (SignedPos m) where
  toFun := restrictFun α
  invFun := restrictFun α⁻¹
  left_inv := restrictFun_restrictFun hα
  right_inv x := by
    simpa using restrictFun_restrictFun (α := α⁻¹) (inv_fix hα) x

omit [NeZero n] in
lemma restrict_apply (α : Perm (SignedPos (m + 1))) (hα : ∀ b, α (-1, b) = (-1, b))
    (x : SignedPos m) : restrict α hα x = restrictFun α x := rfl

omit [NeZero n] in
lemma extend_restrict (α : Perm (SignedPos (m + 1))) (hα : ∀ b, α (-1, b) = (-1, b)) :
    extend (restrict α hα) = α := by
  ext1 ⟨q, b⟩
  by_cases hq : q = -1
  · subst hq; simp [extend_apply, extendFun, hα]
  · have h1 : (α (q, b)).1.val < m := by
      have := fst_ne_neg_one hα (down q, b)
      rw [up_down (val_lt_of_ne_neg_one hq)] at this
      exact val_lt_of_ne_neg_one this
    simp only [extend_apply, extendFun, hq, ite_false, restrict_apply, restrictFun,
      up_down (val_lt_of_ne_neg_one hq)]
    rw [up_down h1]

omit [NeZero n] in
lemma restrict_extend (β : Perm (SignedPos m)) (h : ∀ b, extend β (-1, b) = (-1, b)) :
    restrict (extend β) h = β := by
  ext1 ⟨p, b⟩
  simp [restrict_apply, restrictFun, extend_apply, extendFun, up_ne_neg_one, down_up]

omit [NeZero n] in
lemma extend_fix (β : Perm (SignedPos m)) (b : Bool) : extend β (-1, b) = (-1, b) := by
  simp [extend_apply, extendFun]

omit [NeZero n] in
lemma restrict_mem {α : Perm (SignedPos (m + 1))} (hα : ∀ b, α (-1, b) = (-1, b))
    (hH : α ∈ hyperoctahedral (m + 1)) : restrict α hα ∈ hyperoctahedral m := by
  rw [mem_hyperoctahedral] at hH ⊢
  rintro ⟨p, b⟩
  have := hH (up p, b)
  simp only [bar_apply] at this
  simp [restrict_apply, restrictFun, this]

omit [NeZero n] in
lemma restrict_zero {α : Perm (SignedPos (m + 1))} (hα : ∀ b, α (-1, b) = (-1, b))
    (h0 : α (0, false) = (0, false)) : restrict α hα (0, false) = (0, false) := by
  simp [restrict_apply, restrictFun, up_zero, h0, down_zero]

-- Extending by a fixed last position adds an uncut junction and keeps the other cuts.
lemma cuts_extend {β : Perm (SignedPos m)} (hβ : β ∈ hyperoctahedral m)
    (h0 : β (0, false) = (0, false)) : cuts (extend β) = (cuts β).map upEmb := by
  have hb0 : β (0, true) = (0, true) := by
    have := mem_hyperoctahedral.1 hβ (0, false)
    simpa [h0] using this
  ext q
  rw [mem_cuts, Finset.mem_map]
  by_cases hq : q = -1
  · subst hq
    rw [nextPos_false, neg_add_cancel, extend_zero h0, extend_fix, nextPos_false, neg_add_cancel]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro p _ hp
    exact up_ne_neg_one p hp
  · obtain ⟨p, rfl⟩ : ∃ p, up p = q := ⟨down q, up_down (val_lt_of_ne_neg_one hq)⟩
    have hex : (∃ a ∈ cuts β, upEmb a = up p) ↔ p ∈ cuts β := by
      constructor
      · rintro ⟨a, ha, hap⟩; rwa [← up_injective hap]
      · intro hp; exact ⟨p, hp, rfl⟩
    rw [hex, mem_cuts]
    simp only [nextPos_false]
    have ep : extend β (up p, false) = (up (β (p, false)).1, (β (p, false)).2) := by
      rw [extend_apply, extendFun, ite_eq_right (up_ne_neg_one p), down_up]
    rw [ep]
    obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, β (p, false) = y := ⟨_, rfl⟩
    rw [hy]
    have hpv := p.val_lt
    have hy1 := y1.val_lt
    have hy0 : y2 = true → y1.val ≠ 0 := by
      intro h2 h
      have : β (p, false) = β (0, true) := by
        rw [hy, hb0, h2]; exact Prod.ext (zmod_eq_iff.2 (by rw [h, ZMod.val_zero])) rfl
      exact absurd (congrArg Prod.snd (β.injective this)) (by simp)
    by_cases hlast : p.val + 1 = m
    · have hp1 : up p + 1 = -1 := by
        rw [zmod_eq_iff, val_add_one_eq, val_up, ZMod.val_neg_one]; split_ifs <;> omega
      have hp1' : p + 1 = 0 := by
        rw [zmod_eq_iff, val_add_one_eq, ZMod.val_zero]; split_ifs; omega
      rw [hp1, hp1', h0, extend_fix]
      cases y2
      · simp only [nextPos_false, ne_eq, Prod.mk.injEq, and_true]
        rw [zmod_eq_iff, zmod_eq_iff, val_add_one_eq, val_add_one_eq, val_up, ZMod.val_neg_one,
          ZMod.val_zero]
        constructor <;> intro h1 h2 <;> apply h1 <;> split_ifs at h2 ⊢ <;> omega
      · simp
    · have hp1 : up p + 1 = up (p + 1) := by
        rw [zmod_eq_iff, val_add_one_eq, val_up, val_up, val_add_one_eq]
        split_ifs <;> omega
      have ep1 : extend β (up (p + 1), false) =
          (up (β (p + 1, false)).1, (β (p + 1, false)).2) := by
        rw [extend_apply, extendFun, ite_eq_right (up_ne_neg_one _), down_up]
      rw [hp1, ep1]
      obtain ⟨⟨z1, z2⟩, hz⟩ : ∃ z, β (p + 1, false) = z := ⟨_, rfl⟩
      rw [hz]
      have hz1 := z1.val_lt
      have hz0 : z2 = false → z1.val ≠ 0 := by
        intro h2 h
        have : β (p + 1, false) = β (0, false) := by
          rw [hz, h0, h2]; exact Prod.ext (zmod_eq_iff.2 (by rw [h, ZMod.val_zero])) rfl
        have := congrArg Prod.fst (β.injective this)
        rw [zmod_eq_iff, val_add_one_eq, ZMod.val_zero] at this
        split_ifs at this
      cases y2 <;> cases z2
      · have := hz0 rfl
        simp only [nextPos_false, ne_eq, Prod.mk.injEq, and_true]
        rw [zmod_eq_iff, zmod_eq_iff, val_add_one_eq, val_add_one_eq, val_up, val_up]
        constructor <;> intro h1 h2 <;> apply h1 <;> split_ifs at h2 ⊢ <;> omega
      · simp
      · simp
      · have := hy0 rfl
        simp only [nextPos_true, ne_eq, Prod.mk.injEq, and_true]
        rw [zmod_eq_iff, zmod_eq_iff, val_sub_one_eq, val_sub_one_eq, val_up, val_up]
        constructor <;> intro h1 h2 <;> apply h1 <;> split_ifs at h2 ⊢ <;> omega

end Contract


/-! ### Counting cosets by their cut set -/

-- The number of cosets `𝒟ₙ α` with cut set `S`.
noncomputable def genomeCount (n : ℕ) [NeZero n] (S : Finset (ZMod n)) : ℕ :=
  Nat.card {q : Genome n // genomeCuts q = S}

-- The rearrangements fixing `(0, +)` with cut set `S`.
abbrev StabCut (n : ℕ) [NeZero n] (S : Finset (ZMod n)) :=
  {α : Perm (SignedPos n) // α ∈ hyperoctahedral n ∧ α (0, false) = (0, false) ∧ cuts α = S}

lemma genomeCount_eq_card (S : Finset (ZMod n)) : genomeCount n S = Nat.card (StabCut n S) := by
  refine Nat.card_congr ((genomeEquivStab.subtypeEquiv (p := fun q => genomeCuts q = S)
    (q := fun s : Stab n => cuts s.1.1 = S) fun q => by rw [genomeCuts_eq]).trans ?_)
  exact
    { toFun := fun s => ⟨s.1.1.1, s.1.1.2, s.1.2, s.2⟩
      invFun := fun α => ⟨⟨⟨α.1, α.2.1⟩, α.2.2.1⟩, α.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma genomeCount_map_subRight (S : Finset (ZMod n)) (s : ZMod n) :
    genomeCount n (S.map (Equiv.subRight s).toEmbedding) = genomeCount n S := by
  refine (Nat.card_congr ((mulRight ⟨rot s, dihedralPerm_mem (.r s)⟩).subtypeEquiv ?_)).symm
  intro q
  rw [genomeCuts_mulRight_rot, Finset.map_inj]

section Contract

variable {m : ℕ} [NeZero m]

omit [NeZero n] [NeZero m] in
lemma fix_last {α : Perm (SignedPos (m + 1))} (hH : α ∈ hyperoctahedral (m + 1))
    (h0 : α (0, false) = (0, false)) (hc : (-1 : ZMod (m + 1)) ∉ cuts α) (b : Bool) :
    α (-1, b) = (-1, b) := by
  have hf : α (-1, false) = (-1, false) := by
    rw [mem_cuts, not_not, nextPos_false, neg_add_cancel, h0] at hc
    obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, α (-1, false) = y := ⟨_, rfl⟩
    rw [hy] at hc ⊢
    cases y2
    · rw [nextPos_false, Prod.mk.injEq] at hc
      rw [eq_neg_of_add_eq_zero_left hc.1.symm]
    · simp at hc
  cases b
  · exact hf
  · have := mem_hyperoctahedral.1 hH (-1, false)
    simpa [hf] using this

lemma genomeCount_succ_map_up (S : Finset (ZMod m)) :
    genomeCount (m + 1) (S.map upEmb) = genomeCount m S := by
  rw [genomeCount_eq_card, genomeCount_eq_card]
  have hfix : ∀ α : StabCut (m + 1) (S.map upEmb), ∀ b, α.1 (-1, b) = (-1, b) := by
    intro α
    refine fix_last α.2.1 α.2.2.1 ?_
    rw [α.2.2.2, Finset.mem_map]
    rintro ⟨p, _, hp⟩
    exact up_ne_neg_one p hp
  refine Nat.card_congr
    { toFun := fun α => ⟨restrict α.1 (hfix α), restrict_mem (hfix α) α.2.1,
        restrict_zero (hfix α) α.2.2.1, by
          have h := cuts_extend (restrict_mem (hfix α) α.2.1) (restrict_zero (hfix α) α.2.2.1)
          rw [extend_restrict, α.2.2.2, Finset.map_inj] at h
          exact h.symm⟩
      invFun := fun β => ⟨extend β.1, extend_mem β.2.1, extend_zero β.2.2.1, by
        rw [cuts_extend β.2.1 β.2.2.1, β.2.2.2]⟩
      left_inv := fun α => Subtype.ext (extend_restrict _ (hfix α))
      right_inv := fun β => Subtype.ext (restrict_extend _ (extend_fix _)) }

end Contract

omit [NeZero n] in
lemma cuts_eq_empty_one (α : Perm (SignedPos 1)) : cuts α = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => (mem_cuts.1 hi) ?_
  have hc : ∀ x : SignedPos 1, nextPos 1 x = x := fun x => Prod.ext (Subsingleton.elim _ _)
    (by rcases x with ⟨_, _ | _⟩ <;> rfl)
  rw [hc, hc]

lemma card_genome_one : Nat.card (Genome 1) = 1 := by
  have := card_genome (n := 1)
  simpa using this

-- `allCut k` counts the cosets of `H_k` whose `k` junctions are all cut; `allCut 0 = 1`.
noncomputable def allCut : ℕ → ℕ
  | 0 => 1
  | k + 1 => genomeCount (k + 1) univ

omit [NeZero n] in
-- The number of cosets with a given cut set depends only on its size.
theorem genomeCount_eq_allCut : ∀ (N : ℕ) [NeZero N] (S : Finset (ZMod N)),
    genomeCount N S = allCut S.card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro _ S
  obtain _ | k := N
  · exact absurd rfl (NeZero.ne 0)
  by_cases hS : S = univ
  · subst hS
    rw [Finset.card_univ, ZMod.card]
    rfl
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    exact hS (Finset.eq_univ_iff_forall.2 fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  obtain _ | m := k
  · -- one region: the only cut set is empty
    have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => hj ?_
      have hji : j = i := zmod_eq_iff.2 (by have := j.val_lt; have := i.val_lt; omega)
      rwa [hji]
    subst hS0
    rw [Finset.card_empty, allCut, genomeCount]
    have : ∀ q : Genome (0 + 1), genomeCuts q = ∅ := fun q => by
      rw [genomeCuts_eq]; exact cuts_eq_empty_one _
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv this)).trans card_genome_one
  · -- rotate so that the last junction is not cut, then contract it
    set T := S.map (Equiv.subRight (j + 1)).toEmbedding with hT
    have hT1 : (-1 : ZMod (m + 2)) ∉ T := by
      rw [hT, Finset.mem_map_equiv]
      have : (Equiv.subRight (j + 1)).symm (-1) = j := by
        change -1 + (j + 1) = j
        ring
      rwa [this]
    have hTdown : (T.image down).map upEmb = T := by
      ext y
      simp only [Finset.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        change up (down z) ∈ T
        rwa [up_down (val_lt_of_ne_neg_one fun h => hT1 (h ▸ hz))]
      · intro hy
        exact ⟨down y, ⟨y, hy, rfl⟩, up_down (val_lt_of_ne_neg_one fun h => hT1 (h ▸ hy))⟩
    have hcard : (T.image down).card = S.card := by
      rw [← Finset.card_map upEmb, hTdown, hT, Finset.card_map]
    rw [← genomeCount_map_subRight S (j + 1), ← hT, ← hTdown, genomeCount_succ_map_up,
      ih (m + 1) (by omega), hcard]

/-- For nonzero `n` with a `Fintype (Genome n)` instance, the number of cosets with cut set `S`,
counted as a `Finset`, is `genomeCount n S`. -/
private lemma card_filter_genomeCuts [Fintype (Genome n)] (S : Finset (ZMod n)) :
    (univ.filter fun q : Genome n => genomeCuts q = S).card = genomeCount n S := by
  rw [genomeCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For nonzero `n` with a `Fintype (Genome n)` instance, the number of cosets whose cut set lies
in the family `t` is `∑ S ∈ t, genomeCount n S`. -/
private lemma card_filter_genomeCuts_mem [Fintype (Genome n)] (t : Finset (Finset (ZMod n))) :
    (univ.filter fun q : Genome n => genomeCuts q ∈ t).card = ∑ S ∈ t, genomeCount n S := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Genome n)) t genomeCuts]
  exact Finset.sum_congr rfl fun S _ => card_filter_genomeCuts S

theorem sum_choose_mul_allCut :
    ∑ j ∈ range (n + 1), n.choose j * allCut j = Nat.card (Genome n) := by
  classical
  have h1 : Nat.card (Genome n) = ∑ S ∈ (univ : Finset (ZMod n)).powerset, genomeCount n S := by
    rw [← card_filter_genomeCuts_mem, Finset.filter_true_of_mem fun q _ =>
      Finset.mem_powerset.2 (subset_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
  rw [h1]
  simp_rw [genomeCount_eq_allCut]
  rw [Finset.sum_powerset_apply_card, Finset.card_univ, ZMod.card]
  simp [smul_eq_mul]


/-! ### Binomial inversion and the closed formula -/

-- The alternating sum `a(k)` of the source's Proposition 4.7 (OEIS A061714).
def pureOptCount (k : ℕ) : ℤ :=
  (-1) ^ k + ∑ i ∈ range k, (-1) ^ (k - 1 + i) * (k.choose (i + 1) : ℤ) * (i.factorial : ℤ) * 2 ^ i

-- The number of cosets of `H_k`, `(k - 1)! 2^(k - 1)`, with value `1` at `0`.
def cosetTotal : ℕ → ℤ
  | 0 => 1
  | i + 1 => (i.factorial : ℤ) * 2 ^ i

omit [NeZero n] in
lemma pureOptCount_eq_sum (k : ℕ) :
    pureOptCount k = ∑ j ∈ range (k + 1), (-1) ^ (k - j) * (k.choose j : ℤ) * cosetTotal j := by
  rw [Finset.sum_range_succ', pureOptCount, add_comm]
  simp only [cosetTotal, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i < k := Finset.mem_range.1 hi
  have : (-1 : ℤ) ^ (k - 1 + i) = (-1) ^ (k - (i + 1)) := by
    rw [show k - 1 + i = (k - (i + 1)) + 2 * i by omega, pow_add, pow_mul]
    simp
  rw [this]
  ring

omit [NeZero n] in
theorem allCut_eq_pureOptCount (k : ℕ) : (allCut k : ℤ) = pureOptCount k := by
  have key : ∀ m, ∑ j ∈ range (m + 1), (m.choose j : ℤ) * (allCut j : ℤ) = cosetTotal m := by
    intro m
    cases m with
    | zero => simp [allCut, cosetTotal]
    | succ m =>
      have hsum := sum_choose_mul_allCut (n := m + 1)
      have hg := card_genome (n := m + 1)
      have hF : Nat.card (Genome (m + 1)) = m.factorial * 2 ^ m := by
        have e : 2 ^ (m + 1) * (m + 1).factorial = (m.factorial * 2 ^ m) * (2 * (m + 1)) := by
          rw [Nat.factorial_succ, pow_succ]; ring
        rw [e] at hg
        exact Nat.eq_of_mul_eq_mul_right (by omega) hg
      simp only [cosetTotal]
      exact_mod_cast hsum.trans hF
  rw [pureOptCount_eq_sum]
  have := (MetaMathlibExt.binomial_inversion_iff (fun j => (cosetTotal j : ℝ))
    (fun j => (allCut j : ℝ))).mp (fun m => by rw [← key m]; push_cast; rfl) k
  exact_mod_cast this

-- The number of cosets whose cut set has `k` elements.
theorem card_genome_cuts_card (k : ℕ) :
    (Nat.card {q : Genome n // (genomeCuts q).card = k} : ℤ) = n.choose k * pureOptCount k := by
  classical
  rw [← allCut_eq_pureOptCount]
  have h : Nat.card {q : Genome n // (genomeCuts q).card = k} =
      ∑ S ∈ (univ : Finset (ZMod n)).powersetCard k, genomeCount n S := by
    rw [← card_filter_genomeCuts_mem, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Finset.mem_powersetCard, subset_univ, true_and]
  rw [h, Finset.sum_congr rfl fun S hS => by
    rw [genomeCount_eq_allCut n S, (Finset.mem_powersetCard.1 hS).2]]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ZMod.card, smul_eq_mul]
  push_cast
  rfl


/-! ### Segment rearrangements

`swapPerm x p y fx fy` cuts the circle, read from position `0`, into consecutive segments `X`, `P`,
`Y` of lengths `x`, `p`, `y` and the rest `Q`, and reassembles them as `Y' P X' Q`, where `X'` is
`X` inverted if `fx` and `Y'` is `Y` inverted if `fy`. -/

-- Target offset of the region at offset `v`.
def bTarget (x p y : ℕ) (fx fy : Bool) (v : ℕ) : ℕ :=
  if v < x then y + p + (if fx then x - 1 - v else v)
  else if v < x + p then y + (v - x)
  else if v < x + p + y then (if fy then y - 1 - (v - x - p) else v - x - p)
  else v

-- Whether the region at offset `v` is inverted.
def bSign (x p y : ℕ) (fx fy : Bool) (v : ℕ) : Bool :=
  if v < x then fx else if v < x + p then false else if v < x + p + y then fy else false

omit [NeZero n] in
lemma bTarget_lt {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) {v : ℕ} (hv : v < n) :
    bTarget x p y fx fy v < n := by
  unfold bTarget; split_ifs <;> omega

omit [NeZero n] in
lemma bTarget_bTarget {x p y : ℕ} {fx fy : Bool} (v : ℕ) :
    bTarget y p x fy fx (bTarget x p y fx fy v) = v ∧
      bSign y p x fy fx (bTarget x p y fx fy v) = bSign x p y fx fy v := by
  cases fx <;> cases fy <;> simp only [bTarget, bSign] <;> split_ifs <;> simp_all <;> omega

-- The underlying map of `swapPerm`.
def swapFun (x p y : ℕ) (fx fy : Bool) (z : SignedPos n) : SignedPos n :=
  ((bTarget x p y fx fy z.1.val : ℕ), xor z.2 (bSign x p y fx fy z.1.val))

lemma swapFun_swapFun {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) (z : SignedPos n) :
    swapFun y p x fy fx (swapFun x p y fx fy z) = z := by
  rcases z with ⟨i, b⟩
  have hv := i.val_lt
  have hlt := bTarget_lt (fx := fx) (fy := fy) h hv
  obtain ⟨h1, h2⟩ := bTarget_bTarget (x := x) (p := p) (y := y) (fx := fx) (fy := fy) i.val
  simp only [swapFun, ZMod.val_cast_of_lt hlt, h1, h2, ZMod.natCast_zmod_val, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]

-- The segment rearrangement `X P Y Q ↦ Y' P X' Q`, read from position `0`.
def swapPerm (x p y : ℕ) (fx fy : Bool) (h : x + p + y ≤ n) : Perm (SignedPos n) where
  toFun := swapFun x p y fx fy
  invFun := swapFun y p x fy fx
  left_inv := swapFun_swapFun h
  right_inv := swapFun_swapFun (by omega)

lemma swapPerm_mem {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    swapPerm x p y fx fy h ∈ hyperoctahedral n := by
  rw [mem_hyperoctahedral]
  rintro ⟨i, b⟩
  simp [swapPerm, swapFun]

lemma mem_cuts_swapPerm {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) (i : ZMod n) :
    i ∈ cuts (swapPerm x p y fx fy h) ↔
      ¬ (bSign x p y fx fy (if i.val + 1 = n then 0 else i.val + 1) = bSign x p y fx fy i.val ∧
        (if bSign x p y fx fy i.val then
          bTarget x p y fx fy i.val = (if bTarget x p y fx fy
            (if i.val + 1 = n then 0 else i.val + 1) + 1 = n then 0 else
              bTarget x p y fx fy (if i.val + 1 = n then 0 else i.val + 1) + 1)
        else
          bTarget x p y fx fy (if i.val + 1 = n then 0 else i.val + 1) =
            (if bTarget x p y fx fy i.val + 1 = n then 0 else bTarget x p y fx fy i.val + 1))) := by
  have hv := i.val_lt
  set v := i.val with hvdef
  set v' := if v + 1 = n then 0 else v + 1 with hv'
  have hv'lt : v' < n := by rw [hv']; split_ifs <;> omega
  have e1 : (i + 1).val = v' := by rw [val_add_one_eq]
  have t1 := bTarget_lt (fx := fx) (fy := fy) h hv
  have t2 := bTarget_lt (fx := fx) (fy := fy) h hv'lt
  rw [mem_cuts, not_iff_not]
  simp only [swapPerm, coe_fn_mk, swapFun, nextPos_false, e1, Bool.false_xor]
  cases hs : bSign x p y fx fy v
  · simp only [nextPos_false, Prod.mk.injEq, ite_false, Bool.false_eq_true]
    rw [zmod_eq_iff, val_add_one_eq, ZMod.val_cast_of_lt t1, ZMod.val_cast_of_lt t2]
    tauto
  · simp only [nextPos_true, Prod.mk.injEq, ite_true]
    rw [eq_sub_iff_add_eq, zmod_eq_iff, val_add_one_eq, ZMod.val_cast_of_lt t1,
      ZMod.val_cast_of_lt t2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩


lemma cuts_rot_mul (s : ZMod n) (γ : Perm (SignedPos n)) : cuts (rot s * γ) = cuts γ := by
  ext i
  simp only [mem_cuts, Perm.mul_apply]
  rw [← dihedralPerm_r, ← dihedralPerm_comm_nextPos]
  exact (dihedralPerm n (.r s)).injective.ne_iff

/-- **Segment exchange of a circular genome.** Read from position `s`, the circle is cut into
consecutive segments `X`, `P` and `Y` of `x`, `p` and `y` regions and the rest `Q`, and
`segPerm s x p y fx fy` reassembles them as `Y' P X' Q`: `X'` is `X` inverted, in order and
orientation, when `fx` and `X` otherwise, and likewise `Y'` with `fy`. -/
def segPerm (s : ZMod n) (x p y : ℕ) (fx fy : Bool) (h : x + p + y ≤ n) : hyperoctahedral n :=
  ⟨rot s * swapPerm x p y fx fy h * rot (-s),
    mul_mem (mul_mem (dihedralPerm_mem (.r s)) (swapPerm_mem h)) (dihedralPerm_mem (.r (-s)))⟩

lemma mem_cuts_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) (i : ZMod n) :
    i ∈ cuts (segPerm s x p y fx fy h).1 ↔ i - s ∈ cuts (swapPerm x p y fx fy h) := by
  change i ∈ cuts (rot s * swapPerm x p y fx fy h * rot (-s)) ↔ _
  rw [mul_assoc, cuts_rot_mul, mem_cuts_mul_rot, sub_eq_add_neg]

omit [NeZero n] in
lemma bT_X {x p y v : ℕ} {fx fy : Bool} (hv : v < x) :
    bTarget x p y fx fy v = y + p + (if fx then x - 1 - v else v) ∧ bSign x p y fx fy v = fx := by
  simp [bTarget, bSign, hv]

omit [NeZero n] in
lemma bT_P {x p y v : ℕ} {fx fy : Bool} (h1 : x ≤ v) (h2 : v < x + p) :
    bTarget x p y fx fy v = y + (v - x) ∧ bSign x p y fx fy v = false := by
  simp [bTarget, bSign, h2, show ¬ v < x by omega]

omit [NeZero n] in
lemma bT_Y {x p y v : ℕ} {fx fy : Bool} (h1 : x + p ≤ v) (h2 : v < x + p + y) :
    bTarget x p y fx fy v = (if fy then y - 1 - (v - x - p) else v - x - p) ∧
      bSign x p y fx fy v = fy := by
  simp [bTarget, bSign, h2, show ¬ v < x by omega, show ¬ v < x + p by omega]

omit [NeZero n] in
lemma bT_Q {x p y v : ℕ} {fx fy : Bool} (h1 : x + p + y ≤ v) :
    bTarget x p y fx fy v = v ∧ bSign x p y fx fy v = false := by
  simp [bTarget, bSign, show ¬ v < x by omega, show ¬ v < x + p by omega,
    show ¬ v < x + p + y by omega]

-- Cuts of a block interchange `X P Y Q ↦ Y' P X' Q`, by offset from its start.
lemma mem_cuts_swapPerm_interchange {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) (i : ZMod n) :
    i ∈ cuts (swapPerm x p y fx fy h) ↔
      (i.val = n - 1 ∧ ¬(x + p + y = n ∧ fx = true ∧ fy = true)) ∨
        (i.val = x - 1 ∧ ¬(p = 0 ∧ fx = true ∧ fy = true)) ∨ (i.val = x + p - 1 ∧ 0 < p) ∨
          (i.val = x + p + y - 1 ∧ x + p + y < n) := by
  have hv := i.val_lt
  rw [mem_cuts_swapPerm]
  generalize i.val = v at hv ⊢
  rcases Nat.lt_or_ge (v + 1) n with hw | hw
  · rw [ite_eq_right (by omega)]
    rcases Nat.lt_or_ge (v + 1) x with h1 | h1
    · obtain ⟨e1, e2⟩ := bT_X (p := p) (y := y) (fx := fx) (fy := fy) h1
      obtain ⟨e3, e4⟩ := bT_X (p := p) (y := y) (fx := fx) (fy := fy) (show v < x by omega)
      rw [e1, e2, e3, e4]; cases fx <;>
        simp only [Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and, false_and, and_true,
          and_false, not_and, not_false_eq_true] <;> split_ifs <;> omega
    rcases Nat.lt_or_ge v x with h2 | h2
    · obtain ⟨e3, e4⟩ := bT_X (p := p) (y := y) (fx := fx) (fy := fy) h2
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        obtain ⟨e1, e2⟩ := bT_Y (x := x) (p := 0) (y := y) (fx := fx) (fy := fy)
          (v := v + 1) (by omega) (by omega)
        rw [e1, e2, e3, e4]; cases fx <;> cases fy <;>
          simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero, tsub_zero,
            lt_self_iff_false, true_and, false_and, and_true, and_false, and_self,
            not_true_eq_false, not_false_eq_true, false_or, true_iff] <;> (try split_ifs) <;> omega
      · obtain ⟨e1, e2⟩ := bT_P (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
          (v := v + 1) (by omega) (by omega)
        rw [e1, e2, e3, e4]; cases fx <;> cases fy <;>
          simp only [Bool.false_eq_true, ↓reduceIte, true_and, false_and, and_true, and_false,
            and_self, not_false_eq_true, true_iff] <;> (try split_ifs) <;> omega
    rcases Nat.lt_or_ge (v + 1) (x + p) with h3 | h3
    · obtain ⟨e1, e2⟩ := bT_P (x := x) (p := p) (y := y) (fx := fx) (fy := fy) h1 h3
      obtain ⟨e3, e4⟩ := bT_P (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v) h2 (by omega)
      rw [e1, e2, e3, e4];
        simp only [Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and, not_and]
          ; split_ifs <;> omega
    rcases Nat.lt_or_ge v (x + p) with h4 | h4
    · obtain ⟨e1, e2⟩ := bT_Y (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v + 1) (by omega) (by omega)
      obtain ⟨e3, e4⟩ := bT_P (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v) h2 h4
      rw [e1, e2, e3, e4]; cases fy <;>
        simp only [Bool.true_eq_false, Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and,
          false_and, and_true, and_false, not_and, not_false_eq_true, true_iff]
          <;> (try split_ifs) <;> omega
    rcases Nat.lt_or_ge (v + 1) (x + p + y) with h5 | h5
    · obtain ⟨e1, e2⟩ := bT_Y (x := x) (p := p) (y := y) (fx := fx) (fy := fy) h3 h5
      obtain ⟨e3, e4⟩ := bT_Y (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v) h4 (by omega)
      rw [e1, e2, e3, e4]; cases fy <;>
        simp only [Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and, and_true, and_false,
          not_and, not_false_eq_true] <;> split_ifs <;> omega
    rcases Nat.lt_or_ge v (x + p + y) with h6 | h6
    · obtain ⟨e1, e2⟩ := bT_Q (x := x) (p := p) (y := y) (fx := fx) (fy := fy) (v := v + 1) h5
      obtain ⟨e3, e4⟩ := bT_Y (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v) h4 h6
      rw [e1, e2, e3, e4]; cases fy <;>
        simp only [Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and, false_and, and_true,
          and_false, not_and, not_false_eq_true, true_iff] <;> (try split_ifs) <;> omega
    · obtain ⟨e1, e2⟩ := bT_Q (x := x) (p := p) (y := y) (fx := fx) (fy := fy) (v := v + 1) h5
      obtain ⟨e3, e4⟩ := bT_Q (x := x) (p := p) (y := y) (fx := fx) (fy := fy) (v := v) h6
      rw [e1, e2, e3, e4];
        simp only [Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, true_and, and_false, not_and,
          Decidable.not_not, Nat.add_eq_zero_iff, imp_false, one_ne_zero, right_eq_ite_iff]; omega
  · rw [ite_eq_left (by omega)]
    obtain ⟨e1, e2⟩ := bT_X (p := p) (y := y) (fx := fx) (fy := fy) (v := 0) hx
    rcases Nat.lt_or_ge v (x + p + y) with h6 | h6
    · obtain ⟨e3, e4⟩ := bT_Y (x := x) (p := p) (y := y) (fx := fx) (fy := fy)
        (v := v) (by omega) h6
      rw [e1, e2, e3, e4]; cases fx <;> cases fy <;>
        simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero, tsub_zero,
          true_and, false_and, and_true, and_false, and_self, not_false_eq_true, true_iff]
          <;> (try split_ifs) <;> omega
    · obtain ⟨e3, e4⟩ := bT_Q (x := x) (p := p) (y := y) (fx := fx) (fy := fy) (v := v) h6
      rw [e1, e2, e3, e4]; cases fx <;>
        simp only [Bool.true_eq_false, Bool.false_eq_true, Bool.not_eq_true, ↓reduceIte, add_zero,
          tsub_zero, true_and, false_and, and_true, and_false, not_and, not_false_eq_true, true_iff]
          <;> (try split_ifs) <;> omega

-- Cuts of the inversion of the first `ℓ` positions.
lemma mem_cuts_swapPerm_inversion {ℓ : ℕ} (h : ℓ + 0 + 0 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (i : ZMod n) :
    i ∈ cuts (swapPerm ℓ 0 0 true false h) ↔ i.val = n - 1 ∨ i.val = ℓ - 1 := by
  have hv := i.val_lt
  rw [mem_cuts_swapPerm]
  simp only [bTarget, bSign]
  split_ifs <;> simp_all <;> omega


/-! ### Inversions, transpositions and block interchanges -/

lemma sub_val_eq_iff {z s : ZMod n} {m : ℕ} (hm : m < n) :
    (z - s).val = m ↔ z = s + (m : ZMod n) := by
  rw [← ZMod.val_cast_of_lt hm, ← zmod_eq_iff, sub_eq_iff_eq_add', ZMod.natCast_zmod_val]

lemma add_natCast_inj {s : ZMod n} {a b : ℕ} (ha : a < n) (hb : b < n) :
    s + (a : ZMod n) = s + (b : ZMod n) ↔ a = b := by
  rw [add_right_inj, zmod_eq_iff, ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb]

lemma natCast_pred_eq_neg_one : ((n - 1 : ℕ) : ZMod n) = -1 := by
  have := NeZero.pos n
  rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]

/-- **Inversion of a segment of a circular genome.** The rearrangement that inverts the `ℓ`
regions at positions `s, …, s + ℓ - 1`, in order and orientation: `segPerm s ℓ 0 0 true false`. -/
def inversion (s : ZMod n) (ℓ : ℕ) (h : ℓ ≤ n) : hyperoctahedral n :=
  segPerm s ℓ 0 0 true false (by omega)

lemma cuts_inversion (s : ZMod n) {ℓ : ℕ} (h : ℓ ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    cuts (inversion s ℓ h).1 = {s - 1, s + ((ℓ - 1 : ℕ) : ZMod n)} := by
  ext z
  rw [inversion, mem_cuts_segPerm, mem_cuts_swapPerm_inversion _ hℓ hℓn, Finset.mem_insert,
    Finset.mem_singleton, sub_val_eq_iff (by omega), sub_val_eq_iff (by omega),
    natCast_pred_eq_neg_one, ← sub_eq_add_neg]

lemma card_cuts_inversion (s : ZMod n) {ℓ : ℕ} (h : ℓ ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    (cuts (inversion s ℓ h).1).card = 2 := by
  rw [cuts_inversion s h hℓ hℓn, Finset.card_pair]
  rw [sub_eq_add_neg, ← natCast_pred_eq_neg_one, Ne, add_natCast_inj (by omega) (by omega)]
  omega

/-- **Signed inversions of a circular genome.** `α` is a signed inversion when its coset `𝒟ₙ α`
is that of `inversion s ℓ`, the inversion of a segment of `ℓ` regions, for some `s` and some
`0 < ℓ < n`. -/
def IsSignedInversion (α : hyperoctahedral n) : Prop :=
  ∃ (s : ZMod n) (ℓ : ℕ) (h : ℓ ≤ n), 0 < ℓ ∧ ℓ < n ∧
    (Quotient.mk _ α : Genome n) = Quotient.mk _ (inversion s ℓ h)

lemma genome_eq_of_genomeCuts_eq {q q' : Genome n} (h : genomeCuts q = genomeCuts q')
    (h1 : allCut (genomeCuts q).card = 1) : q = q' := by
  have hc : Nat.card {r : Genome n // genomeCuts r = genomeCuts q} = 1 := by
    rw [← h1]; exact genomeCount_eq_allCut n _
  have : Subsingleton {r : Genome n // genomeCuts r = genomeCuts q} :=
    (Finite.card_le_one_iff_subsingleton).1 hc.le
  exact congrArg Subtype.val (Subsingleton.elim (⟨q, rfl⟩ : {r // genomeCuts r = genomeCuts q})
    ⟨q', h.symm⟩)

omit [NeZero n] in
lemma allCut_two : allCut 2 = 1 := by
  have := allCut_eq_pureOptCount 2
  norm_num [pureOptCount, Finset.sum_range_succ] at this
  exact_mod_cast this

omit [NeZero n] in
lemma allCut_three : allCut 3 = 4 := by
  have := allCut_eq_pureOptCount 3
  norm_num [pureOptCount, Finset.sum_range_succ] at this
  exact_mod_cast this

omit [NeZero n] in
lemma allCut_four : allCut 4 = 25 := by
  have := allCut_eq_pureOptCount 4
  norm_num [pureOptCount, Finset.sum_range_succ, Nat.choose_succ_succ, Nat.factorial] at this
  exact_mod_cast this

-- Signed inversions are exactly the rearrangements with two cuts.
theorem card_cuts_eq_two_iff (α : hyperoctahedral n) :
    (cuts α.1).card = 2 ↔ IsSignedInversion α := by
  constructor
  · intro h2
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.1 h2
    set ℓ := (j - i).val with hℓ
    have hℓpos : 0 < ℓ := by
      rw [hℓ, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact fun h => hij h.symm
    have hℓn : ℓ < n := ZMod.val_lt _
    refine ⟨i + 1, ℓ, hℓn.le, hℓpos, hℓn, genome_eq_of_genomeCuts_eq ?_ ?_⟩
    · change cuts α.1 = cuts (inversion (i + 1) ℓ hℓn.le).1
      rw [hS, cuts_inversion _ _ hℓpos hℓn, add_sub_cancel_right, Nat.cast_sub hℓpos, hℓ,
        ZMod.natCast_zmod_val, Nat.cast_one]
      congr 1
      rw [Finset.singleton_inj]
      ring
    · change allCut (cuts α.1).card = 1
      rw [h2, allCut_two]
  · rintro ⟨s, ℓ, h, hℓ, hℓn, hq⟩
    have := congrArg genomeCuts hq
    change cuts α.1 = cuts (inversion s ℓ h).1 at this
    rw [this, card_cuts_inversion s h hℓ hℓn]


lemma sign_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) (z : ZMod n) :
    ((segPerm s x p y fx fy h).1 (z, false)).2 = bSign x p y fx fy (z - s).val := by
  change (rot s (swapFun x p y fx fy (z + -s, false))).2 = _
  simp [swapFun, sub_eq_add_neg]

omit [NeZero n] in
-- Whether two positions keep the same relative orientation is a property of the coset.
lemma sign_eq_iff_of_genome_eq {β γ : hyperoctahedral n}
    (hq : (Quotient.mk _ β : Genome n) = Quotient.mk _ γ) (u v : ZMod n) :
    (β.1 (u, false)).2 = (β.1 (v, false)).2 ↔ (γ.1 (u, false)).2 = (γ.1 (v, false)).2 := by
  have hd : γ * β⁻¹ ∈ dihedral n := QuotientGroup.rightRel_apply.mp (Quotient.exact hq)
  obtain ⟨g, hg⟩ := hd
  have hγ : γ = dihedralHom n g * β := by rw [hg, inv_mul_cancel_right]
  rw [hγ]
  change _ ↔ (dihedralPerm n g (β.1 (u, false))).2 = (dihedralPerm n g (β.1 (v, false))).2
  cases g <;> simp

lemma cuts_transposition (s : ZMod n) {x y : ℕ} {fx fy : Bool} (h : x + 0 + y ≤ n) (hx : 0 < x)
    (hy : 0 < y) (hxy : x + y < n) (hf : ¬(fx = true ∧ fy = true)) :
    cuts (segPerm s x 0 y fx fy h).1 =
      {s - 1, s + ((x - 1 : ℕ) : ZMod n), s + ((x + y - 1 : ℕ) : ZMod n)} := by
  ext z
  rw [mem_cuts_segPerm, mem_cuts_swapPerm_interchange h hx hy hxy, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton, ← sub_val_eq_iff (by omega),
    ← sub_val_eq_iff (by omega), sub_eq_add_neg s, ← natCast_pred_eq_neg_one,
    ← sub_val_eq_iff (by omega)]
  generalize (z - s).val = v
  cases fx <;> cases fy <;> simp_all

lemma card_cuts_transposition (s : ZMod n) {x y : ℕ} {fx fy : Bool} (h : x + 0 + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) (hf : ¬(fx = true ∧ fy = true)) :
    (cuts (segPerm s x 0 y fx fy h).1).card = 3 := by
  rw [cuts_transposition s h hx hy hxy hf, sub_eq_add_neg s, ← natCast_pred_eq_neg_one,
    Finset.card_insert_of_notMem, Finset.card_pair]
  · rw [Ne, add_natCast_inj (by omega) (by omega)]; omega
  · rw [Finset.mem_insert, Finset.mem_singleton, add_natCast_inj (by omega) (by omega),
      add_natCast_inj (by omega) (by omega)]
    omega

/-- **Signed transpositions of a circular genome.** `α` is a signed transposition when its coset
`𝒟ₙ α` is that of `segPerm s x 0 y fx fy` for some `s`, `x, y > 0` with `x + y < n` and flags not
both `true`: two adjacent segments are exchanged, at most one of them inverted, and at least one
region stays in place. -/
def IsSignedTransposition (α : hyperoctahedral n) : Prop :=
  ∃ (s : ZMod n) (x y : ℕ) (fx fy : Bool) (h : x + 0 + y ≤ n), 0 < x ∧ 0 < y ∧ x + y < n ∧
    ¬(fx = true ∧ fy = true) ∧
      (Quotient.mk _ α : Genome n) = Quotient.mk _ (segPerm s x 0 y fx fy h)

omit [NeZero n] in
lemma natCast_sub_sub_one {b : ℕ} (hb : b < n) :
    ((n - b - 1 : ℕ) : ZMod n) = -(b : ZMod n) - 1 := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub hb.le, ZMod.natCast_self, Nat.cast_one]; ring

lemma transposition_of_cuts (i : ZMod n) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n)
    (q : Genome n) (hq : genomeCuts q = {i, i + (a : ZMod n), i + (b : ZMod n)}) :
    ∃ (s : ZMod n) (x y : ℕ) (fx fy : Bool) (h : x + 0 + y ≤ n), 0 < x ∧ 0 < y ∧ x + y < n ∧
      ¬(fx = true ∧ fy = true) ∧ q = Quotient.mk _ (segPerm s x 0 y fx fy h) := by
  classical
  have h1 : a + 0 + (b - a) ≤ n := by omega
  have h4 : (n - b) + 0 + a ≤ n := by omega
  set T : Bool → Bool → hyperoctahedral n := fun fx fy => segPerm (i + 1) a 0 (b - a) fx fy h1
  set T4 := segPerm (i + (b : ZMod n) + 1) (n - b) 0 a true false h4
  -- the four cosets have cut set `{i, i + a, i + b}`
  have hS : ∀ fx fy, ¬(fx = true ∧ fy = true) →
      cuts (T fx fy).1 = {i, i + (a : ZMod n), i + (b : ZMod n)} := by
    intro fx fy hf
    rw [cuts_transposition _ h1 ha (by omega) (by omega) hf, add_sub_cancel_right,
      Nat.cast_sub (by omega : 1 ≤ a), show a + (b - a) - 1 = b - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    congr 2 <;> ring_nf
  have hS4 : cuts T4.1 = {i, i + (a : ZMod n), i + (b : ZMod n)} := by
    rw [cuts_transposition _ h4 (by omega) ha (by omega) (by simp), add_sub_cancel_right,
      show n - b - 1 = n - b - 1 from rfl, natCast_sub_sub_one hb,
      show n - b + a - 1 = n - (b - a) - 1 by omega, natCast_sub_sub_one (by omega : b - a < n),
      Nat.cast_sub hab.le]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h) <;> [right; left; right] <;> [right; skip; left] <;> rw [h] <;> ring
    · rintro (h | h | h) <;> [right; right; left] <;> [left; right; skip] <;> rw [h] <;> ring
  -- their sign patterns at three positions tell them apart
  have sT : ∀ fx fy z, ((T fx fy).1 (z, false)).2 = bSign a 0 (b - a) fx fy (z - (i + 1)).val :=
    fun fx fy z => sign_segPerm _ h1 z
  have v0 : (i + 1 - (i + 1)).val = 0 := by simp
  have v1 : (i + 1 + (a : ZMod n) - (i + 1)).val = a := by
    rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
  have v2 : (i - (i + 1)).val = n - 1 := by
    rw [sub_val_eq_iff (by omega), natCast_pred_eq_neg_one]; ring
  have w0 : (i + 1 - (i + (b : ZMod n) + 1)).val = n - b := by
    rw [sub_val_eq_iff (by omega), Nat.cast_sub hb.le, ZMod.natCast_self]; ring
  have w1 : (i + 1 + (a : ZMod n) - (i + (b : ZMod n) + 1)).val = n - (b - a) := by
    rw [sub_val_eq_iff (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      Nat.cast_sub hab.le]; ring
  have w2 : (i - (i + (b : ZMod n) + 1)).val = n - b - 1 := by
    rw [sub_val_eq_iff (by omega), natCast_sub_sub_one hb]; ring
  have p1 := fun fx fy => sT fx fy (i + 1)
  have p2 := fun fx fy => sT fx fy (i + 1 + (a : ZMod n))
  have p3 := fun fx fy => sT fx fy i
  rw [v0] at p1; rw [v1] at p2; rw [v2] at p3
  have q1 := sign_segPerm (fx := true) (fy := false) (i + (b : ZMod n) + 1) h4 (i + 1)
  have q2 := sign_segPerm (fx := true) (fy := false) (i + (b : ZMod n) + 1) h4
    (i + 1 + (a : ZMod n))
  have q3 := sign_segPerm (fx := true) (fy := false) (i + (b : ZMod n) + 1) h4 i
  rw [w0] at q1; rw [w1] at q2; rw [w2] at q3
  have r1 : ∀ fx fy, ((T fx fy).1 (i + 1, false)).2 = fx := fun fx fy => by
    rw [p1]; simp only [bSign]; split_ifs; rfl
  have r2 : ∀ fx fy, ((T fx fy).1 (i + 1 + (a : ZMod n), false)).2 = fy := fun fx fy => by
    rw [p2]; simp only [bSign]; split_ifs <;> first | rfl | omega
  have r3 : ∀ fx fy, ((T fx fy).1 (i, false)).2 = false := fun fx fy => by
    rw [p3]; simp only [bSign]; split_ifs <;> first | rfl | omega
  have s1 : (T4.1 (i + 1, false)).2 = false := by
    rw [q1]; simp only [bSign]; split_ifs <;> first | rfl | omega
  have s2 : (T4.1 (i + 1 + (a : ZMod n), false)).2 = false := by
    rw [q2]; simp only [bSign]; split_ifs <;> first | rfl | omega
  have s3 : (T4.1 (i, false)).2 = true := by
    rw [q3]; simp only [bSign]; split_ifs <;> first | rfl | omega
  -- the fiber of `{i, i + a, i + b}` has four cosets
  set S : Finset (ZMod n) := {i, i + (a : ZMod n), i + (b : ZMod n)}
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · rw [Ne, add_right_inj, zmod_eq_iff, ZMod.val_cast_of_lt (by omega),
        ZMod.val_cast_of_lt hb]; omega
    · rw [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h | h
      · have := congrArg ZMod.val (add_eq_left.mp h.symm)
        rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at this; omega
      · have := congrArg ZMod.val (add_eq_left.mp h.symm)
        rw [ZMod.val_cast_of_lt hb, ZMod.val_zero] at this; omega
  have hF : (univ.filter fun r : Genome n => genomeCuts r = S).card = 4 := by
    rw [card_filter_genomeCuts, genomeCount_eq_allCut, hcardS, allCut_three]
  set Q : Bool → Bool → Genome n := fun fx fy => Quotient.mk _ (T fx fy)
  set Q4 : Genome n := Quotient.mk _ T4
  have hne : ∀ {β γ : hyperoctahedral n} (u v : ZMod n),
      (β.1 (u, false)).2 = (β.1 (v, false)).2 → (γ.1 (u, false)).2 ≠ (γ.1 (v, false)).2 →
        (Quotient.mk _ β : Genome n) ≠ Quotient.mk _ γ :=
    fun u v h1 h2 hq => h2 ((sign_eq_iff_of_genome_eq hq u v).1 h1)
  have d12 : Q false false ≠ Q true false := hne (i + 1) i (by rw [r1, r3]) (by rw [r1, r3]; simp)
  have d13 : Q false false ≠ Q false true := hne (i + 1) (i + 1 + (a : ZMod n))
    (by rw [r1, r2]) (by rw [r1, r2]; simp)
  have d14 : Q false false ≠ Q4 := hne (i + 1) i (by rw [r1, r3]) (by rw [s1, s3]; simp)
  have d23 : Q true false ≠ Q false true := hne (i + 1 + (a : ZMod n)) i
    (by rw [r2, r3]) (by rw [r2, r3]; simp)
  have d24 : Q true false ≠ Q4 := hne (i + 1 + (a : ZMod n)) i (by rw [r2, r3])
    (by rw [s2, s3]; simp)
  have d34 : Q false true ≠ Q4 := hne (i + 1) i (by rw [r1, r3]) (by rw [s1, s3]; simp)
  have hsub : ({Q false false, Q true false, Q false true, Q4} : Finset (Genome n)) ⊆
      univ.filter fun r : Genome n => genomeCuts r = S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hr with rfl | rfl | rfl | rfl
    · exact hS false false (by simp)
    · exact hS true false (by simp)
    · exact hS false true (by simp)
    · exact hS4
  have hcard4 : ({Q false false, Q true false, Q false true, Q4} : Finset (Genome n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d34]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d23, d24⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d12, d13, d14⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hF, hcard4])
  have hqmem : q ∈ ({Q false false, Q true false, Q false true, Q4} : Finset (Genome n)) := by
    rw [heq, Finset.mem_filter]; exact ⟨mem_univ _, hq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
  rcases hqmem with h | h | h | h
  · exact ⟨_, _, _, false, false, h1, ha, by omega, by omega, by simp, h⟩
  · exact ⟨_, _, _, true, false, h1, ha, by omega, by omega, by simp, h⟩
  · exact ⟨_, _, _, false, true, h1, ha, by omega, by omega, by simp, h⟩
  · exact ⟨_, _, _, true, false, h4, by omega, ha, by omega, by simp, h⟩


-- Signed transpositions are exactly the rearrangements with three cuts.
theorem card_cuts_eq_three_iff (α : hyperoctahedral n) :
    (cuts α.1).card = 3 ↔ IsSignedTransposition α := by
  constructor
  · intro h3
    obtain ⟨i, j, k, hij, hik, hjk, hS⟩ := Finset.card_eq_three.1 h3
    have hj : i + ((j - i).val : ZMod n) = j := by rw [ZMod.natCast_zmod_val]; ring
    have hk : i + ((k - i).val : ZMod n) = k := by rw [ZMod.natCast_zmod_val]; ring
    have ha : 0 < (j - i).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact fun h => hij h.symm
    have hb : 0 < (k - i).val := by
      rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact fun h => hik h.symm
    have hab : (j - i).val ≠ (k - i).val := fun h => hjk (by rw [← hj, ← hk, h])
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact transposition_of_cuts i ha hlt (ZMod.val_lt _) _ (by
        change cuts α.1 = _; rw [hS, hj, hk])
    · exact transposition_of_cuts i hb hlt (ZMod.val_lt _) _ (by
        change cuts α.1 = _; rw [hS, hj, hk, Finset.pair_comm])
  · rintro ⟨s, x, y, fx, fy, h, hx, hy, hxy, hf, hq⟩
    have := congrArg genomeCuts hq
    change cuts α.1 = cuts (segPerm s x 0 y fx fy h).1 at this
    rw [this, card_cuts_transposition s h hx hy hxy hf]

/-- **Block interchanges of a circular genome.** `α` is a block interchange when its coset
`𝒟ₙ α` is that of `segPerm s x p y fx fy` for some `s`, `x, y > 0`, `p` with `x + p + y ≤ n`
and flags, with `x + y < n`: two disjoint segments are swapped, with or without inverting either
or both, and they leave at least one region out. -/
def IsBlockInterchange (α : hyperoctahedral n) : Prop :=
  ∃ (s : ZMod n) (x p y : ℕ) (fx fy : Bool) (h : x + p + y ≤ n), 0 < x ∧ 0 < y ∧ x + y < n ∧
    (Quotient.mk _ α : Genome n) = Quotient.mk _ (segPerm s x p y fx fy h)

lemma card_cuts_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    (cuts (segPerm s x p y fx fy h).1).card =
      ((range n).filter fun v : ℕ => ((v : ℕ) : ZMod n) ∈ cuts (swapPerm x p y fx fy h)).card := by
  have e1 : cuts (segPerm s x p y fx fy h).1 =
      (cuts (swapPerm x p y fx fy h)).map (Equiv.addLeft s).toEmbedding := by
    ext i
    rw [mem_cuts_segPerm, Finset.mem_map_equiv]
    change _ ↔ -s + i ∈ _
    rw [neg_add_eq_sub]
  have e2 : (cuts (swapPerm x p y fx fy h)).map ⟨ZMod.val, ZMod.val_injective n⟩ =
      (range n).filter fun v : ℕ => ((v : ℕ) : ZMod n) ∈ cuts (swapPerm x p y fx fy h) := by
    ext v
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.val_lt, by rwa [ZMod.natCast_zmod_val]⟩
    · rintro ⟨hv, hz⟩; exact ⟨_, hz, ZMod.val_cast_of_lt hv⟩
  rw [e1, Finset.card_map, ← e2, Finset.card_map]

lemma card_cuts_interchange (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) :
    (cuts (segPerm s x p y fx fy h).1).card =
      if p = 0 ∨ x + p + y = n then (if fx = true ∧ fy = true then 2 else 3) else 4 := by
  rw [card_cuts_segPerm]
  have key : ∀ v ∈ range n, ((v : ℕ) : ZMod n) ∈ cuts (swapPerm x p y fx fy h) ↔
      (v = n - 1 ∧ ¬(x + p + y = n ∧ fx = true ∧ fy = true)) ∨
        (v = x - 1 ∧ ¬(p = 0 ∧ fx = true ∧ fy = true)) ∨ (v = x + p - 1 ∧ 0 < p) ∨
          (v = x + p + y - 1 ∧ x + p + y < n) := fun v hv => by
    rw [mem_cuts_swapPerm_interchange h hx hy hxy, ZMod.val_cast_of_lt (Finset.mem_range.1 hv)]
  rw [Finset.filter_congr key]
  by_cases hp : p = 0
  · subst hp
    have hq : x + 0 + y ≠ n := by omega
    by_cases hf : fx = true ∧ fy = true
    · rw [ite_eq_left (Or.inl rfl), ite_eq_left hf,
        show ((range n).filter fun v => _) = {n - 1, x + y - 1} by
          ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]; constructor <;> intro hv <;> simp_all; omega]
      rw [Finset.card_pair (by omega)]
    · rw [ite_eq_left (Or.inl rfl), ite_eq_right hf,
        show ((range n).filter fun v => _) = {n - 1, x - 1, x + y - 1} by
          ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]; constructor <;> intro hv <;> simp_all; omega]
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  · by_cases hq : x + p + y = n
    · by_cases hf : fx = true ∧ fy = true
      · rw [ite_eq_left (Or.inr hq), ite_eq_left hf,
          show ((range n).filter fun v => _) = {x - 1, x + p - 1} by
            ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton]; constructor <;> intro hv <;> simp_all <;> omega]
        rw [Finset.card_pair (by omega)]
      · rw [ite_eq_left (Or.inr hq), ite_eq_right hf,
          show ((range n).filter fun v => _) = {n - 1, x - 1, x + p - 1} by
            ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
              Finset.mem_singleton]; constructor <;> intro hv <;> simp_all <;> omega]
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    · rw [ite_eq_right (by omega),
        show ((range n).filter fun v => _) = {n - 1, x - 1, x + p - 1, x + p + y - 1} by
          ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]; constructor <;> intro hv <;> simp_all <;> omega]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]


lemma mem_cuts_interchange_of_four (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) (h4 : ¬(p = 0 ∨ x + p + y = n)) (z : ZMod n) :
    z ∈ cuts (segPerm s x p y fx fy h).1 ↔
      (z - s).val = n - 1 ∨ (z - s).val = x - 1 ∨ (z - s).val = x + p - 1 ∨
        (z - s).val = x + p + y - 1 := by
  have e1 : ¬(x + p + y = n ∧ fx = true ∧ fy = true) := fun hh => h4 (Or.inr hh.1)
  have e2 : ¬(p = 0 ∧ fx = true ∧ fy = true) := fun hh => h4 (Or.inl hh.1)
  rw [mem_cuts_segPerm, mem_cuts_swapPerm_interchange h hx hy hxy]
  simp only [e1, e2, not_false_eq_true, and_true]
  have : 0 < p := by omega
  have : x + p + y < n := by omega
  simp only [*, and_true]

lemma interchange_params_eq (s : ZMod n) {x p y x' p' y' : ℕ} {fx fy : Bool}
    (h : x + p + y ≤ n) (h' : x' + p' + y' ≤ n) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n)
    (hx' : 0 < x') (hy' : 0 < y') (hxy' : x' + y' < n) (h4 : ¬(p = 0 ∨ x + p + y = n))
    (h4' : ¬(p' = 0 ∨ x' + p' + y' = n))
    (he : cuts (segPerm s x p y fx fy h).1 = cuts (segPerm s x' p' y' fx fy h').1) :
    x = x' ∧ p = p' ∧ y = y' := by
  have key : ∀ m < n, (m = n - 1 ∨ m = x - 1 ∨ m = x + p - 1 ∨ m = x + p + y - 1 ↔
      m = n - 1 ∨ m = x' - 1 ∨ m = x' + p' - 1 ∨ m = x' + p' + y' - 1) := fun m hm => by
    have := congrArg (fun T => s + (m : ZMod n) ∈ T) he
    simp only [eq_iff_iff, mem_cuts_interchange_of_four s h hx hy hxy h4,
      mem_cuts_interchange_of_four s h' hx' hy' hxy' h4', add_sub_cancel_left,
      ZMod.val_cast_of_lt hm] at this
    exact this
  have o1 : 0 < p ∧ x + p + y < n := by omega
  have o2 : 0 < p' ∧ x' + p' + y' < n := by omega
  have d1 := (key (x - 1) (by omega)).1 (Or.inr (Or.inl rfl))
  have d4 := (key (x' - 1) (by omega)).2 (Or.inr (Or.inl rfl))
  have ex : x = x' := by clear key; omega
  subst ex
  have d2 := (key (x + p - 1) (by omega)).1 (Or.inr (Or.inr (Or.inl rfl)))
  have d5 := (key (x + p' - 1) (by omega)).2 (Or.inr (Or.inr (Or.inl rfl)))
  have ep : p = p' := by clear key; omega
  subst ep
  have d3 := (key (x + p + y - 1) (by omega)).1 (Or.inr (Or.inr (Or.inr rfl)))
  have d6 := (key (x + p + y' - 1) (by omega)).2 (Or.inr (Or.inr (Or.inr rfl)))
  have ey : y = y' := by clear key; omega
  exact ⟨rfl, rfl, ey⟩

-- The two-cut block interchanges are inversions of the union of the two segments.
lemma genome_interchange_eq_inversion_left (s : ZMod n) {x y : ℕ} (h : x + 0 + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) :
    (Quotient.mk _ (segPerm s x 0 y true true h) : Genome n) =
      Quotient.mk _ (inversion s (x + y) hxy.le) := by
  refine genome_eq_of_genomeCuts_eq ?_ ?_
  · change cuts (segPerm s x 0 y true true h).1 = cuts (inversion s (x + y) hxy.le).1
    rw [cuts_inversion s hxy.le (by omega) hxy]
    ext z
    rw [mem_cuts_segPerm, mem_cuts_swapPerm_interchange h hx hy hxy, Finset.mem_insert,
      Finset.mem_singleton, ← sub_val_eq_iff (by omega), sub_eq_add_neg s,
      ← natCast_pred_eq_neg_one, ← sub_val_eq_iff (by omega)]
    generalize (z - s).val = v
    simp only [and_true, not_true_eq_false, and_false, false_or, lt_irrefl]
    constructor <;> intro hv <;> omega
  · change allCut (cuts (segPerm s x 0 y true true h).1).card = 1
    rw [card_cuts_interchange s h hx hy hxy, ite_eq_left (Or.inl rfl), ite_eq_left ⟨rfl, rfl⟩,
      allCut_two]

lemma genome_interchange_eq_inversion_right (s : ZMod n) {x p y : ℕ} (h : x + p + y ≤ n)
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y < n) (hq : x + p + y = n) :
    (Quotient.mk _ (segPerm s x p y true true h) : Genome n) =
      Quotient.mk _ (inversion (s + ((x + p : ℕ) : ZMod n)) (y + x) (by omega)) := by
  refine genome_eq_of_genomeCuts_eq ?_ ?_
  · change cuts (segPerm s x p y true true h).1 =
      cuts (inversion (s + ((x + p : ℕ) : ZMod n)) (y + x) (by omega)).1
    rw [cuts_inversion _ (by omega) (by omega) (by omega)]
    have e1 : s + ((x + p : ℕ) : ZMod n) - 1 = s + ((x + p - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have e2 : s + ((x + p : ℕ) : ZMod n) + ((y + x - 1 : ℕ) : ZMod n) =
        s + ((x - 1 : ℕ) : ZMod n) := by
      have : ((x + p : ℕ) : ZMod n) + ((y + x - 1 : ℕ) : ZMod n) =
          ((x - 1 : ℕ) : ZMod n) + (n : ZMod n) := by
        rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
      rw [add_assoc, this, ZMod.natCast_self, add_zero]
    rw [e1, e2]
    ext z
    rw [mem_cuts_segPerm, mem_cuts_swapPerm_interchange h hx hy hxy, Finset.mem_insert,
      Finset.mem_singleton, ← sub_val_eq_iff (by omega), ← sub_val_eq_iff (by omega)]
    generalize (z - s).val = v
    simp only [hq, and_true, not_true_eq_false, and_false, false_or, lt_irrefl, or_false]
    have hp : 0 < p := by omega
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact Or.inr h1
      · exact Or.inl h1
    · rintro (h1 | h1)
      · exact Or.inr ⟨h1, hp⟩
      · exact Or.inl ⟨h1, by omega⟩
  · change allCut (cuts (segPerm s x p y true true h).1).card = 1
    rw [card_cuts_interchange s h hx hy hxy, ite_eq_left (Or.inr hq), ite_eq_left ⟨rfl, rfl⟩,
      allCut_two]

-- Not every rearrangement with four cuts is a block interchange.
theorem exists_four_cuts_not_blockInterchange (hn : 4 ≤ n) :
    ∃ α : hyperoctahedral n, (cuts α.1).card = 4 ∧ ¬ IsBlockInterchange α := by
  classical
  set S : Finset (ZMod n) := (range 4).image fun m : ℕ => (m : ZMod n) with hSdef
  have hS : S.card = 4 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have := congrArg ZMod.val hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  set F := univ.filter fun q : Genome n => genomeCuts q = S
  have hF : F.card = 25 := by
    rw [card_filter_genomeCuts, genomeCount_eq_allCut, hS, allCut_four]
  -- the block interchanges with cut set `S`, by their parameters
  set g : ZMod n × ℕ × ℕ × ℕ × Bool × Bool → Genome n := fun t =>
    if ht : t.2.1 + t.2.2.1 + t.2.2.2.1 ≤ n then
      Quotient.mk _ (segPerm t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 ht)
    else Quotient.mk _ 1
  set P := (univ ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ univ ×ˢ univ).filter
    fun t : ZMod n × ℕ × ℕ × ℕ × Bool × Bool =>
      ∃ ht : t.2.1 + t.2.2.1 + t.2.2.2.1 ≤ n, 0 < t.2.1 ∧ 0 < t.2.2.2.1 ∧
        t.2.1 + t.2.2.2.1 < n ∧
          cuts (segPerm t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 ht).1 = S
  have hP : P.card ≤ 16 := by
    have : (S ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)).card = 16 := by
      rw [Finset.card_product, Finset.card_product, hS]; rfl
    rw [← this]
    refine Finset.card_le_card_of_injOn (fun t => (t.1 - 1, t.2.2.2.2.1, t.2.2.2.2.2)) ?_ ?_
    · rintro ⟨s, x, p, y, fx, fy⟩ ht
      obtain ⟨-, ⟨hh, hx, hy, hxy, hc⟩⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      have h4 : ¬(p = 0 ∨ x + p + y = n) := by
        intro h0
        have := card_cuts_interchange s hh hx hy hxy (fx := fx) (fy := fy)
        rw [hc, hS, ite_eq_left h0] at this
        split_ifs at this <;> omega
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
      rw [← hc, mem_cuts_interchange_of_four s hh hx hy hxy h4, sub_sub_cancel_left,
        show (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) from natCast_pred_eq_neg_one.symm,
        ZMod.val_cast_of_lt (by omega)]
      exact Or.inl rfl
    · rintro ⟨s, x, p, y, fx, fy⟩ ht ⟨s', x', p', y', fx', fy'⟩ ht' he
      simp only [Prod.mk.injEq, sub_left_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨-, ⟨hh, hx, hy, hxy, hc⟩⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      obtain ⟨-, ⟨hh', hx', hy', hxy', hc'⟩⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
      have h4 : ∀ {x p y : ℕ} (hh : x + p + y ≤ n), 0 < x → 0 < y → x + y < n →
          cuts (segPerm s x p y fx fy hh).1 = S → ¬(p = 0 ∨ x + p + y = n) := by
        intro x p y hh hx hy hxy hc h0
        have := card_cuts_interchange s hh hx hy hxy (fx := fx) (fy := fy)
        rw [hc, hS, ite_eq_left h0] at this
        split_ifs at this <;> omega
      obtain ⟨rfl, rfl, rfl⟩ := interchange_params_eq s hh hh' hx hy hxy hx' hy' hxy'
        (h4 hh hx hy hxy hc) (h4 hh' hx' hy' hxy' hc') (hc.trans hc'.symm)
      rfl
  set B := F.filter fun q => ∃ α : hyperoctahedral n, q = Quotient.mk _ α ∧ IsBlockInterchange α
  have hB : B ⊆ P.image g := by
    intro q hq
    obtain ⟨hqF, α, rfl, s, x, p, y, fx, fy, hh, hx, hy, hxy, he⟩ := Finset.mem_filter.1 hq
    rw [Finset.mem_image]
    refine ⟨(s, x, p, y, fx, fy), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨?_, hh, hx, hy, hxy, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]
        omega
      · have := (Finset.mem_filter.1 hqF).2
        rw [he] at this
        exact this
    · simp only [g, dite_eq_left hh]
      exact he.symm
  have hBc : B.card < F.card := by
    have := (Finset.card_le_card hB).trans (Finset.card_image_le.trans hP)
    omega
  obtain ⟨q, hqF, hqB⟩ : ∃ q ∈ F, q ∉ B := by
    by_contra hc
    have : F ⊆ B := fun q hq => by_contra fun h => hc ⟨q, hq, h⟩
    exact absurd (Finset.card_le_card this) (by omega)
  obtain ⟨α, rfl⟩ := Quotient.exists_rep q
  refine ⟨α, ?_, fun hα => hqB (Finset.mem_filter.2 ⟨hqF, α, rfl, hα⟩)⟩
  have := (Finset.mem_filter.1 hqF).2
  change cuts α.1 = S at this
  rw [this, hS]


/-! ### The statement -/

omit [NeZero n] in
lemma dihedral_mulEquiv : Nonempty (DihedralGroup n ≃* dihedral n) :=
  ⟨MonoidHom.ofInjective dihedralHom_injective⟩

/-- **Classification and number of k-cut rearrangements of a circular genome.** For `n ≥ 1`
regions, with `Hₙ` the signed permutations, `𝒟ₙ` the rotations and flips and `c` the successor of
signed positions:

* `𝒟ₙ` has order `2n` and is isomorphic to Mathlib's `DihedralGroup n`;
* the cut set of `α` is the set of `i` with `(α⁻¹ c⁻¹ α c) (i, false) ≠ (i, false)`, that is,
  `[n] ∖ Fix([α, c])`, and for `α ∈ Hₙ` and `d ∈ 𝒟ₙ`, `α` and `d * α` have the same cut set;
* `α ∈ Hₙ` has `2` cuts if and only if it is a signed inversion, and `3` cuts if and only if it
  is a signed transposition;
* the segment exchange `segPerm s x p y fx fy` with `x, y > 0` and `x + y < n`, a block
  interchange, has `2`, `3` or `4` cuts, and `2` if and only if its segments are adjacent
  (`p = 0` or `x + p + y = n`) and both inverted; then its coset is that of the inversion of the
  union of the two segments, `inversion s (x + y)` when `p = 0` and the inversion of the `y + x`
  regions from position `s + (x + p)` when `x + p + y = n`;
* for `n ≥ 4`, some `α ∈ Hₙ` with `4` cuts is not a block interchange;
* for `2 ≤ k ≤ n`, the number of cosets `𝒟ₙ α` with `k` cuts is `n.choose k * a(k)`, where
  `a(k) = (-1)^k + ∑_{i < k} (-1)^(k-1+i) * k.choose (i + 1) * i! * 2^i`;
* for `k ≥ 1`, `a(k)` is the number of cosets of `H_k` whose `k` junctions are all cut, and this
  number is `1` for `k = 2` and `4` for `k = 3`. (These values are OEIS A061714, which also counts
  the pure `k`-opt moves of a tour; that identification is not proved here.)

J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes", *Bull. Math.
Biol.* 85 (2023), 107, Section 4: Definition 4.1, Propositions 4.2, 4.5 and 4.7, Lemma 4.6. -/
theorem number_of_kCut_rearrangements :
    Nat.card (dihedral n) = 2 * n ∧ Nonempty (DihedralGroup n ≃* dihedral n) ∧
    (∀ α : Perm (SignedPos n), cuts α =
      univ.filter fun i => (α⁻¹ * (nextPos n)⁻¹ * α * nextPos n) (i, false) ≠ (i, false)) ∧
    (∀ d α : hyperoctahedral n, d ∈ dihedral n → cuts (d * α).1 = cuts α.1) ∧
    (∀ α : hyperoctahedral n, (cuts α.1).card = 2 ↔ IsSignedInversion α) ∧
    (∀ α : hyperoctahedral n, (cuts α.1).card = 3 ↔ IsSignedTransposition α) ∧
    (∀ (s : ZMod n) (x p y : ℕ) (fx fy : Bool) (h : x + p + y ≤ n), 0 < x → 0 < y →
      x + y < n →
        ((cuts (segPerm s x p y fx fy h).1).card = 2 ∨
          (cuts (segPerm s x p y fx fy h).1).card = 3 ∨
            (cuts (segPerm s x p y fx fy h).1).card = 4) ∧
        ((cuts (segPerm s x p y fx fy h).1).card = 2 ↔
          (p = 0 ∨ x + p + y = n) ∧ fx = true ∧ fy = true)) ∧
    (∀ (s : ZMod n) (x y : ℕ) (h : x + 0 + y ≤ n) (hxy : x + y < n), 0 < x → 0 < y →
      (Quotient.mk _ (segPerm s x 0 y true true h) : Genome n) =
        Quotient.mk _ (inversion s (x + y) hxy.le)) ∧
    (∀ (s : ZMod n) (x p y : ℕ) (h : x + p + y ≤ n) (hn : x + p + y = n), 0 < x → 0 < y →
      x + y < n → (Quotient.mk _ (segPerm s x p y true true h) : Genome n) =
        Quotient.mk _ (inversion (s + ((x + p : ℕ) : ZMod n)) (y + x) (by omega))) ∧
    (4 ≤ n → ∃ α : hyperoctahedral n, (cuts α.1).card = 4 ∧ ¬ IsBlockInterchange α) ∧
    (∀ k, 2 ≤ k → k ≤ n → (Nat.card {q : Genome n // (genomeCuts q).card = k} : ℤ) =
      n.choose k * ((-1) ^ k + ∑ i ∈ range k,
        (-1) ^ (k - 1 + i) * (k.choose (i + 1) : ℤ) * (i.factorial : ℤ) * 2 ^ i)) ∧
    (∀ k : ℕ, (Nat.card {q : Genome (k + 1) // genomeCuts q = univ} : ℤ) =
      (-1) ^ (k + 1) + ∑ i ∈ range (k + 1),
        (-1) ^ (k + i) * ((k + 1).choose (i + 1) : ℤ) * (i.factorial : ℤ) * 2 ^ i) ∧
    Nat.card {q : Genome 2 // genomeCuts q = univ} = 1 ∧
    Nat.card {q : Genome 3 // genomeCuts q = univ} = 4 := by
  refine ⟨card_dihedral, dihedral_mulEquiv, cuts_eq_compl_fix, fun d α hd => cuts_dihedral_mul hd,
    card_cuts_eq_two_iff, card_cuts_eq_three_iff, ?_, ?_, ?_, exists_four_cuts_not_blockInterchange,
    ?_, ?_, ?_, ?_⟩
  · intro s x p y fx fy h hx hy hxy
    rw [card_cuts_interchange s h hx hy hxy]
    constructor
    · split_ifs <;> simp
    · split_ifs with h1 h2 <;> simp_all
  · intro s x y h hxy hx hy
    exact genome_interchange_eq_inversion_left s h hx hy hxy
  · intro s x p y h hn hx hy hxy
    exact genome_interchange_eq_inversion_right s h hx hy hxy hn
  · intro k _ _
    exact card_genome_cuts_card k
  · intro k
    have := allCut_eq_pureOptCount (k + 1)
    rw [allCut] at this
    rw [genomeCount] at this
    rw [this, pureOptCount]
    simp only [Nat.add_sub_cancel]
  · exact allCut_two
  · exact allCut_three

end Domains.Biology.ComputationalBiology.CircularRearrangementCuts
