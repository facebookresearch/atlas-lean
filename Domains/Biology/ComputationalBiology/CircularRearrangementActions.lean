/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CircularRearrangementCuts
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Distinct inversion and transposition actions on a circular genome

Work in progress.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CircularRearrangementActions

open Equiv (Perm)
open Finset Domains.Biology.ComputationalBiology.CircularRearrangementCuts

variable {n : ℕ}

/-! ### Orientations of the regions and arcs between junctions -/

lemma bar_eq_nextPos_bar_iff (x y : SignedPos n) :
    bar n x = nextPos n (bar n y) ↔ nextPos n x = y := by
  rcases x with ⟨p, _ | _⟩ <;> rcases y with ⟨q, _ | _⟩ <;>
    simp [eq_sub_iff_add_eq, sub_eq_iff_eq_add]

-- The flip `i ↦ c - i` of the junctions.
def junctionRefl (c : ZMod n) : Perm (ZMod n) where
  toFun i := c - i
  invFun i := c - i
  left_inv i := by simp
  right_inv i := by simp

@[simp] lemma junctionRefl_apply (c i : ZMod n) : junctionRefl c i = c - i := rfl

-- Whether `α` sends position `p` to an inverted position.
def signAt (α : Perm (SignedPos n)) (p : ZMod n) : Bool := (α (p, false)).2

lemma signAt_mul_rot (α : Perm (SignedPos n)) (s p : ZMod n) :
    signAt (α * rot s) p = signAt α (p + s) := rfl

lemma signAt_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j p : ZMod n) :
    signAt (α * CircularRearrangementCuts.refl j) p = !signAt α (-j - p) := by
  have := mem_hyperoctahedral.1 hα (-j - p, false)
  simp only [bar_apply, Bool.not_false] at this
  simp only [signAt, Perm.mul_apply, CircularRearrangementCuts.refl_apply, Bool.not_false, this]

lemma signAt_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    ∃ b : Bool, ∀ p, signAt (d * α).1 p = xor b (signAt α.1 p) := by
  obtain ⟨g, rfl⟩ := hd
  cases g with
  | r s => exact ⟨false, fun p => by simp [signAt]⟩
  | sr j => exact ⟨true, fun p => by simp [signAt]⟩

-- For each ordered pair `(i, j)` of distinct junctions of `S`, the length `(j - i).val` of the
-- arc from position `i + 1` to position `j`, with whether its two end positions have
-- different orientations under `σ`.
noncomputable def pairData (S : Finset (ZMod n)) (σ : ZMod n → Bool) : Multiset (ℕ × Bool) :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else {((j - i).val, xor (σ (i + 1)) (σ j))}

lemma pairData_xor (S : Finset (ZMod n)) (σ : ZMod n → Bool) (b : Bool) :
    pairData S (fun p => xor b (σ p)) = pairData S σ := by
  unfold pairData
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases b <;> simp

lemma pairData_map_subRight (S : Finset (ZMod n)) (σ : ZMod n → Bool) (s : ZMod n) :
    pairData (S.map (Equiv.subRight s).toEmbedding) (fun p => σ (p + s)) = pairData S σ := by
  unfold pairData
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_left_inj, sub_sub_sub_cancel_right,
    sub_add_cancel]
  rw [show i - s + 1 + s = i + 1 by ring]

lemma pairData_map_junctionRefl (S : Finset (ZMod n)) (σ : ZMod n → Bool) (c : ZMod n) :
    pairData (S.map (junctionRefl c).toEmbedding) (fun p => !σ (c + 1 - p)) = pairData S σ := by
  unfold pairData
  simp_rw [Finset.sum_map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, junctionRefl_apply, sub_right_inj, sub_sub_sub_cancel_left]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij,
      show c + 1 - (c - j + 1) = j by ring, show c + 1 - (c - i) = i + 1 by ring]
    cases σ j <;> cases σ (i + 1) <;> rfl

variable [NeZero n]

/-! ### Right multiplication by the dihedral group moves the cut set -/

lemma mem_cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j i : ZMod n) :
    i ∈ cuts (α * CircularRearrangementCuts.refl j) ↔ -j - 1 - i ∈ cuts α := by
  have hb : ∀ x, α (bar n x) = bar n (α x) := mem_hyperoctahedral.1 hα
  rw [mem_cuts, mem_cuts, not_iff_not]
  have e1 : CircularRearrangementCuts.refl j (nextPos n (i, false)) =
      bar n (-j - 1 - i, false) := by
    show ((-j - (i + 1), !false) : SignedPos n) = (-j - 1 - i, !false)
    congr 1; ring
  have e2 : CircularRearrangementCuts.refl j (i, false) =
      bar n (nextPos n (-j - 1 - i, false)) := by
    show ((-j - i, !false) : SignedPos n) = (-j - 1 - i + 1, !false)
    congr 1; ring
  rw [Perm.mul_apply, Perm.mul_apply, e1, e2, hb, hb, bar_eq_nextPos_bar_iff]
  exact eq_comm

lemma cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j : ZMod n) :
    cuts (α * CircularRearrangementCuts.refl j) =
      (cuts α).map (junctionRefl (-j - 1)).toEmbedding := by
  ext i
  rw [mem_cuts_mul_refl hα, Finset.mem_map_equiv]
  rfl

lemma cuts_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    cuts (α * rot s) = (cuts α).map (Equiv.subRight s).toEmbedding := by
  ext i
  rw [mem_cuts_mul_rot, Finset.mem_map_equiv]
  rfl

-- Cut sets of `d₁ α d₂` are images of that of `α` under a rotation or a flip of the junctions.
theorem cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) :
    ∃ c : ZMod n, cuts (d₁ * α * d₂).1 = (cuts α.1).image (· + c) ∨
      cuts (d₁ * α * d₂).1 = (cuts α.1).image (c - ·) := by
  rw [mul_assoc, cuts_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s =>
    refine ⟨-s, Or.inl ?_⟩
    change cuts (α.1 * rot s) = _
    rw [cuts_mul_rot, Finset.map_eq_image]
    congr 1
    funext x
    exact sub_eq_add_neg x s
  | sr j =>
    refine ⟨-j - 1, Or.inr ?_⟩
    change cuts (α.1 * CircularRearrangementCuts.refl j) = _
    rw [cuts_mul_refl α.2, Finset.map_eq_image]
    rfl

lemma card_cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : (cuts (d₁ * α * d₂).1).card = (cuts α.1).card := by
  obtain ⟨c, h | h⟩ := cuts_mul_mul (α := α) hd₁ hd₂ <;> rw [h]
  · exact Finset.card_image_of_injective _ (add_left_injective c)
  · exact Finset.card_image_of_injective _ (sub_right_injective (b := c))

/-! ### An invariant of the double coset -/

-- The arcs between cuts of `α`, with their relative orientation.
noncomputable def actionData (α : Perm (SignedPos n)) : Multiset (ℕ × Bool) :=
  pairData (cuts α) (signAt α)

lemma actionData_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    actionData (d * α).1 = actionData α.1 := by
  obtain ⟨b, hb⟩ := signAt_dihedral_mul (α := α) hd
  unfold actionData
  rw [cuts_dihedral_mul hd, funext hb, pairData_xor]

lemma actionData_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    actionData (α * rot s) = actionData α := by
  unfold actionData
  rw [cuts_mul_rot, show signAt (α * rot s) = fun p => signAt α (p + s) from
    funext fun p => signAt_mul_rot α s p]
  exact pairData_map_subRight _ _ s

lemma actionData_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j : ZMod n) :
    actionData (α * CircularRearrangementCuts.refl j) = actionData α := by
  unfold actionData
  rw [cuts_mul_refl hα]
  have : signAt (α * CircularRearrangementCuts.refl j) =
      fun p => !signAt α (-j - 1 + 1 - p) := by
    funext p
    rw [signAt_mul_refl hα, show -j - 1 + 1 - p = -j - p by ring]
  rw [this]
  exact pairData_map_junctionRefl _ _ _

theorem actionData_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : actionData (d₁ * α * d₂).1 = actionData α.1 := by
  rw [mul_assoc, actionData_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s => exact actionData_mul_rot α.1 s
  | sr j => exact actionData_mul_refl α.2 j


/-! ### Rearrangement actions -/

/-- **Rearrangement actions on a circular genome.** The double cosets `𝒟ₙ α 𝒟ₙ` of the signed
permutations `α ∈ Hₙ`, as Mathlib's `DoubleCoset.Quotient`. -/
abbrev Action (n : ℕ) := DoubleCoset.Quotient (dihedral n : Set (hyperoctahedral n)) (dihedral n)

-- The action `𝒟ₙ α 𝒟ₙ` of `α`.
abbrev actionOf (α : hyperoctahedral n) : Action n := DoubleCoset.mk (dihedral n) (dihedral n) α

lemma actionOf_eq_actionOf_iff {α β : hyperoctahedral n} :
    actionOf α = actionOf β ↔ ∃ d₁ ∈ dihedral n, ∃ d₂ ∈ dihedral n, β = d₁ * α * d₂ :=
  DoubleCoset.eq

lemma actionOf_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : actionOf (d₁ * α * d₂) = actionOf α :=
  (actionOf_eq_actionOf_iff.2 ⟨d₁, hd₁, d₂, hd₂, rfl⟩).symm

lemma actionOf_eq_of_genome_eq {α β : hyperoctahedral n}
    (h : (Quotient.mk _ α : Genome n) = Quotient.mk _ β) : actionOf α = actionOf β := by
  have hd : β * α⁻¹ ∈ dihedral n := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [show β = (β * α⁻¹) * α * 1 by rw [mul_one, inv_mul_cancel_right]]
  exact (actionOf_mul_mul hd (one_mem _)).symm

/-- **Number of cuts of a rearrangement action on a circular genome.** The map
`𝒟ₙ α 𝒟ₙ ↦ |cuts α|` on rearrangement actions. -/
def Action.cutCount : Action n → ℕ :=
  Quotient.lift (s := DoubleCoset.setoid _ _) (fun α : hyperoctahedral n => (cuts α.1).card)
    fun α β h => by
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := DoubleCoset.rel_iff.1 h
      exact (card_cuts_mul_mul hd₁ hd₂).symm

@[simp] lemma cutCount_actionOf (α : hyperoctahedral n) :
    (actionOf α).cutCount = (cuts α.1).card := rfl

-- The invariant `actionData` on actions.
noncomputable def Action.data : Action n → Multiset (ℕ × Bool) :=
  Quotient.lift (s := DoubleCoset.setoid _ _) (fun α : hyperoctahedral n => actionData α.1)
    fun α β h => by
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := DoubleCoset.rel_iff.1 h
      exact (actionData_mul_mul hd₁ hd₂).symm

@[simp] lemma data_actionOf (α : hyperoctahedral n) :
    (actionOf α).data = actionData α.1 := rfl

/-! ### Rotations, flips and arithmetic of positions -/

-- The rotation by `s` and the flip `p ↦ -j - p` as elements of `𝒟ₙ`.
def rotD (s : ZMod n) : hyperoctahedral n := dihedralHom n (.r s)
def reflD (j : ZMod n) : hyperoctahedral n := dihedralHom n (.sr j)

lemma rotD_mem (s : ZMod n) : rotD s ∈ dihedral n := ⟨_, rfl⟩
lemma reflD_mem (j : ZMod n) : reflD j ∈ dihedral n := ⟨_, rfl⟩

omit [NeZero n] in
lemma rot_zero : rot (0 : ZMod n) = 1 := by
  ext x <;> simp

lemma segPerm_eq_conj (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    segPerm s x p y fx fy h = rotD s * segPerm 0 x p y fx fy h * rotD (-s) := by
  apply Subtype.ext
  change rot s * swapPerm x p y fx fy h * rot (-s) =
    rot s * (rot 0 * swapPerm x p y fx fy h * rot (-0)) * rot (-s)
  rw [neg_zero, rot_zero, one_mul, mul_one]

lemma actionOf_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    actionOf (segPerm s x p y fx fy h) = actionOf (segPerm 0 x p y fx fy h) := by
  rw [segPerm_eq_conj]
  exact actionOf_mul_mul (rotD_mem s) (rotD_mem (-s))

omit [NeZero n] in
lemma natCast_sub_eq_of_add_eq {a b c : ℕ} (h : c + b = a) :
    (a : ZMod n) - (b : ZMod n) = (c : ZMod n) := by
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, h]

omit [NeZero n] in
lemma natCast_sub_eq_of_add_eq_add {a b c : ℕ} (h : c + b = a + n) :
    (a : ZMod n) - (b : ZMod n) = (c : ZMod n) := by
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, h, Nat.cast_add, ZMod.natCast_self, add_zero]

lemma natCast_ne_natCast {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun e => h (by
  have := congrArg ZMod.val e
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this)

lemma val_natCast_sub_natCast {a b c : ℕ} (hc : c < n) (h : c + b = a ∨ c + b = a + n) :
    ((a : ZMod n) - (b : ZMod n)).val = c := by
  rcases h with h | h
  · rw [natCast_sub_eq_of_add_eq h, ZMod.val_cast_of_lt hc]
  · rw [natCast_sub_eq_of_add_eq_add h, ZMod.val_cast_of_lt hc]

omit [NeZero n] in
lemma bSign_ff (x p y v : ℕ) : bSign x p y false false v = false := by
  unfold bSign; split_ifs <;> rfl

-- The flip `p ↦ k - p` of positions, which flips the junctions by `i ↦ k - 1 - i`.
lemma cuts_mul_reflD {α : hyperoctahedral n} (k : ℕ) :
    cuts (α * reflD (-(k : ZMod n))).1 =
      (cuts α.1).map (junctionRefl ((k + n - 1 : ℕ) : ZMod n)).toEmbedding := by
  have : -(-(k : ZMod n)) - 1 = ((k + n - 1 : ℕ) : ZMod n) := by
    have := NeZero.pos n
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  change cuts (α.1 * CircularRearrangementCuts.refl _) = _
  rw [cuts_mul_refl α.2, this]

lemma signAt_mul_reflD {α : hyperoctahedral n} (k : ℕ) (p : ZMod n) :
    signAt (α * reflD (-(k : ZMod n))).1 p = !signAt α.1 ((k : ZMod n) - p) := by
  change signAt (α.1 * CircularRearrangementCuts.refl _) p = _
  rw [signAt_mul_refl α.2, neg_neg]

/-! ### The arc data of the rearrangements with two and three cuts -/

lemma pairData_pair {a b : ZMod n} (hab : a ≠ b) (σ : ZMod n → Bool) :
    pairData {a, b} σ =
      {((b - a).val, xor (σ (a + 1)) (σ b)), ((a - b).val, xor (σ (b + 1)) (σ a))} := by
  unfold pairData
  rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
  simp only [ite_true, ite_eq_right hab, ite_eq_right (Ne.symm hab), zero_add, add_zero]
  rfl

lemma pairData_triple {a b c : ZMod n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (σ : ZMod n → Bool) :
    pairData {a, b, c} σ =
      {((b - a).val, xor (σ (a + 1)) (σ b)), ((c - a).val, xor (σ (a + 1)) (σ c)),
        ((a - b).val, xor (σ (b + 1)) (σ a)), ((c - b).val, xor (σ (b + 1)) (σ c)),
        ((a - c).val, xor (σ (c + 1)) (σ a)), ((b - c).val, xor (σ (c + 1)) (σ b))} := by
  unfold pairData
  have h1 : a ∉ ({b, c} : Finset (ZMod n)) := by simp [hab, hac]
  rw [Finset.sum_insert h1, Finset.sum_pair hbc, Finset.sum_insert h1, Finset.sum_pair hbc,
    Finset.sum_insert h1, Finset.sum_pair hbc, Finset.sum_insert h1, Finset.sum_pair hbc]
  simp only [ite_true, ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc,
    ite_eq_right (Ne.symm hab), ite_eq_right (Ne.symm hac), ite_eq_right (Ne.symm hbc),
    zero_add, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_assoc]

-- The base-`0` segment exchange `X Y Q ↦ Y' X' Q`, with `|X| = x` and `|Y| = y`.
def exch (x y : ℕ) (fx fy : Bool) (h : x + y < n) : hyperoctahedral n :=
  segPerm 0 x 0 y fx fy (by omega)

-- The junctions after positions `n - 1`, `x - 1` and `x + y - 1`.
def cut3 (n x y : ℕ) : Finset (ZMod n) :=
  {((n - 1 : ℕ) : ZMod n), ((x - 1 : ℕ) : ZMod n), ((x + y - 1 : ℕ) : ZMod n)}

lemma cuts_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) : cuts (exch x y fx fy h).1 = cut3 n x y := by
  rw [exch, cuts_transposition 0 _ hx hy h hf, zero_sub, zero_add, zero_add,
    ← natCast_pred_eq_neg_one]
  rfl

lemma signAt_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) {k : ℕ} (hk : k < n) :
    signAt (exch x y fx fy h).1 (k : ZMod n) = bSign x 0 y fx fy k := by
  rw [signAt, exch, sign_segPerm, sub_zero, ZMod.val_cast_of_lt hk]

lemma actionData_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) :
    actionData (exch x y fx fy h).1 =
      {(x, false), (x + y, xor fx fy), (n - x, fy), (y, false), (n - x - y, false),
        (n - y, fx)} := by
  have hn := NeZero.pos n
  unfold actionData
  rw [cuts_exch h hx hy hf, cut3, pairData_triple
    (natCast_ne_natCast (by omega) (by omega) (by omega))
    (natCast_ne_natCast (by omega) (by omega) (by omega))
    (natCast_ne_natCast (by omega) (by omega) (by omega))]
  have p0 : ((n - 1 : ℕ) : ZMod n) + 1 = ((0 : ℕ) : ZMod n) := by
    rw [natCast_pred_eq_neg_one]; simp
  have px : ((x - 1 : ℕ) : ZMod n) + 1 = ((x : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hx, Nat.cast_one, sub_add_cancel]
  have pxy : ((x + y - 1 : ℕ) : ZMod n) + 1 = ((x + y : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [p0, px, pxy, signAt_exch h hn, signAt_exch h (by omega), signAt_exch h (by omega),
    signAt_exch h (by omega), signAt_exch h (by omega), signAt_exch h h,
    val_natCast_sub_natCast (c := x) (by omega) (by omega),
    val_natCast_sub_natCast (c := x + y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - x) (by omega) (by omega),
    val_natCast_sub_natCast (c := y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - x - y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - y) (by omega) (by omega)]
  simp only [bSign, add_zero, show ¬ (n - 1 < x) by omega, show ¬ (n - 1 < x + y) by omega,
    show x - 1 < x by omega, show ¬ (x + y - 1 < x) by omega, show x + y - 1 < x + y by omega,
    show (0 : ℕ) < x from hx, show ¬ (x < x) from lt_irrefl x, show x < x + y by omega,
    show ¬ (x + y < x) by omega, lt_irrefl, ite_true, ite_false]
  cases fx <;> cases fy <;> rfl

lemma actionData_inversion {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    actionData (inversion 0 ℓ hℓn.le).1 = {(ℓ, false), (n - ℓ, false)} := by
  have hn := NeZero.pos n
  unfold actionData
  rw [cuts_inversion 0 hℓn.le hℓ hℓn, zero_sub, zero_add, ← natCast_pred_eq_neg_one,
    pairData_pair (natCast_ne_natCast (by omega) (by omega) (by omega))]
  have p0 : ((n - 1 : ℕ) : ZMod n) + 1 = ((0 : ℕ) : ZMod n) := by
    rw [natCast_pred_eq_neg_one]; simp
  have pl : ((ℓ - 1 : ℕ) : ZMod n) + 1 = ((ℓ : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hℓ, Nat.cast_one, sub_add_cancel]
  have hs : ∀ k : ℕ, k < n → signAt (inversion 0 ℓ hℓn.le).1 (k : ZMod n) =
      bSign ℓ 0 0 true false k := fun k hk => by
    rw [signAt, inversion, sign_segPerm, sub_zero, ZMod.val_cast_of_lt hk]
  rw [p0, pl, hs 0 hn, hs _ (by omega), hs _ hℓn, hs _ (by omega),
    val_natCast_sub_natCast (c := ℓ) hℓn (by omega),
    val_natCast_sub_natCast (c := n - ℓ) (by omega) (by omega)]
  simp only [bSign, add_zero, hℓ, show ℓ - 1 < ℓ by omega, lt_irrefl, show ¬ (n - 1 < ℓ) by omega,
    ite_true, ite_false]
  rfl

end Domains.Biology.ComputationalBiology.CircularRearrangementActions
