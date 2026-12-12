/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Words
public import MathlibExt.GroupTheory.Coxeter.TypeA

/-!
# Permutations of leaves in the finite presentation of Thompson's group `V`

Let `g` be six elements of a group `G` whose families `x n`, `t n`, `u n` satisfy the relation
families `Gens.Families`. A permutation of the `k` leaves of a code acts through a homomorphism
`S k : Equiv.Perm (Fin k) →* G` sending the adjacent transposition `(m, m + 1)` to `t m` when
`m + 3 ≤ k` and to `u m` for the last one, `m = k - 2`. It is the lift of these elements along the
Coxeter system of type `A_{k-2}` on `Equiv.Perm (Fin k)`
(`CoxeterMatrix.coxeterSystemPerm`); the relations `C1`–`C6` are the Coxeter relations.

Splitting position `j` of a code with `k` leaves into two gives a code with `k + 1` leaves;
`ins j l b` is the new position of the old position `l` (the left child of `j` for `b = false` and
the right child for `b = true`). A permutation `σ` of the old positions induces the permutation
`dbl σ m` of the new positions obtained by splitting position `m` and its image `σ m`. The main
result, `Gens.naturality`, says that splitting commutes with permuting:
`E k (σ m) * S (k + 1) (dbl σ m) = S k σ * E k m`.

## Main definitions and results

* `ThompsonV.Gens.S`: the homomorphism `Equiv.Perm (Fin k) →* G`, with `Gens.S_swap` giving the
  images of the adjacent transpositions.
* `ThompsonV.Gens.ins`, `ThompsonV.Gens.dbl`: the positions and the permutation after a split,
  with `Gens.dbl_ins`, `Gens.dbl_one` and `Gens.dbl_mul`.
* `ThompsonV.Gens.naturality`: splitting commutes with the action of permutations.
-/

@[expose] public section

namespace ThompsonV

namespace Gens

variable {G : Type*} [Group G] (g : Gens G)

/-! ### The homomorphism `S k` -/

/-- The image of the adjacent transposition `(m, m + 1)` of `Fin k` under `S k`: `t m` when
`m + 3 ≤ k` and `u m` otherwise. -/
def swapImage (k m : ℕ) : G := if m + 3 ≤ k then g.t m else g.u m

variable {g}

private lemma mul_sq_eq_one {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b = b * a) :
    (a * b) ^ 2 = 1 := by
  rw [pow_two, mul_assoc, ← mul_assoc b, ← h, mul_assoc, hb, mul_one, ha]

private lemma pow_mul_comm_eq_one {a b : G} {n : ℕ} (h : (a * b) ^ n = 1) : (b * a) ^ n = 1 := by
  have h' : b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ := by simp
  rw [h', conj_pow, h, mul_one, mul_inv_cancel]

/-- Each `swapImage k m` is an involution (`C1`, `C2`). -/
theorem Families.swapImage_mul_self (hg : g.Families) (k m : ℕ) :
    g.swapImage k m * g.swapImage k m = 1 := by
  unfold swapImage
  split_ifs
  · rw [← pow_two, hg.C1]
  · rw [← pow_two, hg.C2]

/-- The braid relation between neighbouring images (`C3`, `C4`). -/
theorem Families.swapImage_braid (hg : g.Families) {k m : ℕ} (h : m + 3 ≤ k) :
    (g.swapImage k m * g.swapImage k (m + 1)) ^ 3 = 1 := by
  unfold swapImage
  rw [ite_eq_left h]
  split_ifs
  · exact hg.C3 m
  · exact hg.C4 m

/-- Images of transpositions at distance at least two commute (`C5`, `C6`). -/
theorem Families.swapImage_comm (hg : g.Families) {k a b : ℕ} (hab : a + 2 ≤ b) (hb : b + 1 < k) :
    g.swapImage k a * g.swapImage k b = g.swapImage k b * g.swapImage k a := by
  unfold swapImage
  rw [ite_eq_left (by omega : a + 3 ≤ k)]
  split_ifs
  · exact hg.C5 a b hab
  · exact hg.C6 a b hab

/-- The elements `swapImage (n + 1) i`, `i < n`, satisfy the Coxeter relations of type `Aₙ`. -/
theorem Families.isLiftable_swapImage (hg : g.Families) (n : ℕ) :
    (CoxeterMatrix.A n).IsLiftable (fun i : Fin n => g.swapImage (n + 1) i) := by
  intro i j
  dsimp only
  rw [show (CoxeterMatrix.A n).M i j = if i = j then 1
    else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 from rfl]
  have hi := i.2
  have hj := j.2
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, pow_one, hg.swapImage_mul_self]
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [ite_eq_right hij]
    split_ifs with hadj
    · rcases hadj with h | h
      · refine pow_mul_comm_eq_one ?_
        rw [← h]
        exact hg.swapImage_braid (by omega)
      · rw [← h]
        exact hg.swapImage_braid (by omega)
    · refine mul_sq_eq_one (hg.swapImage_mul_self _ _) (hg.swapImage_mul_self _ _) ?_
      rcases Nat.lt_or_gt_of_ne hij' with h | h
      · exact hg.swapImage_comm (by omega) (by omega)
      · exact (hg.swapImage_comm (by omega) (by omega)).symm

variable (g)

/-- The homomorphism `S_k : Equiv.Perm (Fin k) →* G` by which permutations of the `k` leaves of a
code act: it sends the adjacent transposition `(m, m + 1)` to `t m` when `m + 3 ≤ k` and to `u m`
for `m = k - 2` (`S_swap`). For `k = n + 1` it is the lift along the Coxeter system of type `Aₙ`
on `Equiv.Perm (Fin (n + 1))`. -/
noncomputable def S (hg : g.Families) : (k : ℕ) → Equiv.Perm (Fin k) →* G
  | 0 => 1
  | n + 1 => (CoxeterMatrix.coxeterSystemPerm n).lift ⟨_, hg.isLiftable_swapImage n⟩

/-- `S k` sends the adjacent transposition `(m, m + 1)` to `t m` when `m + 3 ≤ k` and to `u m`
otherwise. -/
theorem S_swap (hg : g.Families) (k m : ℕ) (hm : m + 1 < k) :
    g.S hg k (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩) = if m + 3 ≤ k then g.t m else g.u m := by
  obtain _ | n := k
  · omega
  · have h : (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩ : Equiv.Perm (Fin (n + 1))) =
        (CoxeterMatrix.coxeterSystemPerm n).simple ⟨m, by omega⟩ := by
      rw [CoxeterMatrix.coxeterSystemPerm_simple]
      rfl
    rw [h]
    exact CoxeterSystem.lift_apply_simple _ (hg.isLiftable_swapImage n) _

/-! ### Splitting a position -/

/-- The new index, after splitting index `j` of `Fin k` into two, of the old index `l`; `b` chooses
the child (`false` for the left one, `true` for the right one) when `l = j`. -/
def ins {k : ℕ} (j l : Fin k) (b : Bool) : Fin (k + 1) :=
  if l < j then l.castSucc else if j < l then l.succ else if b then j.succ else j.castSucc

private lemma val_ins {k : ℕ} (j l : Fin k) (b : Bool) :
    (ins j l b : ℕ) =
      if (l : ℕ) < j then (l : ℕ) else if (j : ℕ) < l then (l : ℕ) + 1
      else if b then (j : ℕ) + 1 else (j : ℕ) := by
  unfold ins
  simp only [Fin.lt_def]
  split_ifs <;> simp

private lemma val_predAbove {k : ℕ} (j : Fin k) (q : Fin (k + 1)) :
    (j.predAbove q : ℕ) = if (q : ℕ) ≤ j then (q : ℕ) else (q : ℕ) - 1 := by
  by_cases h : j.castSucc < q
  · rw [Fin.predAbove_of_castSucc_lt j q h, Fin.val_pred]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    rw [ite_eq_right (by omega)]
  · rw [Fin.predAbove_of_le_castSucc j q (not_lt.mp h), Fin.coe_castPred]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    rw [ite_eq_left (by omega)]

/-- Every new index arises from an old one: `ins j` is surjective, with the explicit preimage
`(j.predAbove q, j < q)`. -/
theorem ins_predAbove {k : ℕ} (j : Fin k) (q : Fin (k + 1)) :
    ins j (j.predAbove q) (decide ((j : ℕ) < q)) = q := by
  apply Fin.ext
  rw [val_ins, val_predAbove]
  split_ifs <;> simp_all <;> omega

/-- Every new index is of the form `ins j l b`. -/
theorem ins_surjective {k : ℕ} (j : Fin k) (q : Fin (k + 1)) : ∃ l b, ins j l b = q :=
  ⟨_, _, ins_predAbove j q⟩

/-- `Fin.predAbove j` recovers the old index from the new one. -/
theorem predAbove_ins {k : ℕ} (j l : Fin k) (b : Bool) : j.predAbove (ins j l b) = l := by
  apply Fin.ext
  rw [val_predAbove, val_ins]
  split_ifs <;> omega

/-- The two children of the split index `j` are told apart by comparing them with `j`. -/
theorem decide_lt_ins_self {k : ℕ} (j : Fin k) (b : Bool) : decide ((j : ℕ) < ins j j b) = b := by
  cases b <;> simp [val_ins]

/-- Away from the split index the choice of child is irrelevant. -/
theorem ins_of_ne {k : ℕ} {j l : Fin k} (h : l ≠ j) (b b' : Bool) : ins j l b = ins j l b' := by
  apply Fin.ext
  have h' : (l : ℕ) ≠ j := fun e => h (Fin.ext e)
  rw [val_ins, val_ins]
  split_ifs <;> omega

/-- The key computation behind `dbl`: if `τ m = n`, the map
`q ↦ ins n (τ (m.predAbove q)) (m < q)` sends `ins m p b` to `ins n (τ p) b`. -/
theorem ins_apply_predAbove_ins {k : ℕ} {τ : Equiv.Perm (Fin k)} {m n : Fin k} (h : τ m = n)
    (p : Fin k) (b : Bool) :
    ins n (τ (m.predAbove (ins m p b))) (decide ((m : ℕ) < ins m p b)) = ins n (τ p) b := by
  rw [predAbove_ins]
  by_cases hp : p = m
  · subst hp
    rw [decide_lt_ins_self]
  · exact ins_of_ne (fun e => hp (τ.injective (e.trans h.symm))) _ _

/-- The permutation induced by `σ` on the code obtained by splitting position `m`: it sends
`ins m p b` to `ins (σ m) (σ p) b` (`dbl_ins`). -/
def dbl {k : ℕ} (σ : Equiv.Perm (Fin k)) (m : Fin k) : Equiv.Perm (Fin (k + 1)) where
  toFun q := ins (σ m) (σ (m.predAbove q)) (decide ((m : ℕ) < q))
  invFun q := ins m (σ⁻¹ ((σ m).predAbove q)) (decide ((σ m : ℕ) < q))
  left_inv q := by
    obtain ⟨p, b, rfl⟩ := ins_surjective m q
    have h : σ⁻¹ (σ m) = m := by simp
    simp only [ins_apply_predAbove_ins rfl, ins_apply_predAbove_ins h]
    simp
  right_inv q := by
    obtain ⟨p, b, rfl⟩ := ins_surjective (σ m) q
    have h : σ⁻¹ (σ m) = m := by simp
    simp only [ins_apply_predAbove_ins h, ins_apply_predAbove_ins rfl]
    simp

/-- `dbl σ m` sends `ins m p b` to `ins (σ m) (σ p) b`. -/
theorem dbl_ins {k : ℕ} (σ : Equiv.Perm (Fin k)) (m p : Fin k) (b : Bool) :
    dbl σ m (ins m p b) = ins (σ m) (σ p) b :=
  ins_apply_predAbove_ins rfl p b

/-- Splitting a position of the identity permutation gives the identity permutation. -/
@[simp]
theorem dbl_one {k : ℕ} (m : Fin k) : dbl 1 m = 1 := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [dbl_ins]
  rfl

/-- `dbl` is compatible with composition: splitting `m` for `σ * τ` is splitting `m` for `τ`
followed by splitting `τ m` for `σ`. -/
theorem dbl_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (m : Fin k) :
    dbl (σ * τ) m = dbl σ (τ m) * dbl τ m := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [Equiv.Perm.mul_apply, dbl_ins, dbl_ins, dbl_ins]
  rfl

/-! ### Splitting at an adjacent transposition -/

private lemma val_swap_apply {k : ℕ} (a b x : Fin k) :
    ((Equiv.swap a b x : Fin k) : ℕ) =
      if (x : ℕ) = a then (b : ℕ) else if (x : ℕ) = b then (a : ℕ) else (x : ℕ) := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- Splitting a position `m < s` turns the transposition `(s, s + 1)` into `(s + 1, s + 2)`. -/
private lemma dbl_swap_of_lt {k s : ℕ} (hs : s + 1 < k) {m : Fin k} (hm : (m : ℕ) < s) :
    dbl (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) m =
      Equiv.swap ⟨s + 1, by omega⟩ ⟨s + 1 + 1, by omega⟩ := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [dbl_ins]
  apply Fin.ext
  simp only [val_ins, val_swap_apply]
  split_ifs <;> omega

/-- Splitting a position `m > s + 1` leaves the transposition `(s, s + 1)` as it is. -/
private lemma dbl_swap_of_gt {k s : ℕ} (hs : s + 1 < k) {m : Fin k} (hm : s + 1 < (m : ℕ)) :
    dbl (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) m =
      Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [dbl_ins]
  apply Fin.ext
  simp only [val_ins, val_swap_apply]
  split_ifs <;> omega

/-- Splitting position `s` turns `(s, s + 1)` into the cycle `s ↦ s + 1 ↦ s + 2 ↦ s`. -/
private lemma dbl_swap_left {k s : ℕ} (hs : s + 1 < k) {m : Fin k} (hm : (m : ℕ) = s) :
    dbl (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) m =
      Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ *
        Equiv.swap ⟨s + 1, by omega⟩ ⟨s + 1 + 1, by omega⟩ := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [dbl_ins, Equiv.Perm.mul_apply]
  apply Fin.ext
  have hp := p.2
  rcases (by omega : (p : ℕ) < s ∨ (p : ℕ) = s ∨ (p : ℕ) = s + 1 ∨ s + 1 < (p : ℕ)) with
    hp | hp | hp | hp <;> cases b <;>
  simp (disch := omega) only [val_ins, val_swap_apply, ite_eq_left, ite_eq_right, ↓reduceIte,
    Bool.false_eq_true]

/-- Splitting position `s + 1` turns `(s, s + 1)` into the cycle `s ↦ s + 2 ↦ s + 1 ↦ s`. -/
private lemma dbl_swap_right {k s : ℕ} (hs : s + 1 < k) {m : Fin k} (hm : (m : ℕ) = s + 1) :
    dbl (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) m =
      Equiv.swap ⟨s + 1, by omega⟩ ⟨s + 1 + 1, by omega⟩ *
        Equiv.swap ⟨s, by omega⟩ ⟨s + 1, by omega⟩ := by
  ext q : 1
  obtain ⟨p, b, rfl⟩ := ins_surjective m q
  rw [dbl_ins, Equiv.Perm.mul_apply]
  apply Fin.ext
  have hp := p.2
  rcases (by omega : (p : ℕ) < s ∨ (p : ℕ) = s ∨ (p : ℕ) = s + 1 ∨ s + 1 < (p : ℕ)) with
    hp | hp | hp | hp <;> cases b <;>
  simp (disch := omega) only [val_ins, val_swap_apply, ite_eq_left, ite_eq_right, ↓reduceIte,
    Bool.false_eq_true]

/-! ### Naturality -/

/-- Naturality for an adjacent transposition `(s, s + 1)`; the four cases `m < s`, `m > s + 1`,
`m = s` and `m = s + 1` are the relations `N1`/`N2`, `N3`, `N4`/`N5` and `N6`/`N7`. -/
private theorem naturality_swap (hg : g.Families) {k s : ℕ} (hs : s + 1 < k) (m : Fin k) :
    g.E k ((Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩ : Equiv.Perm (Fin k)) m) *
        g.S hg (k + 1) (dbl (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) m) =
      g.S hg k (Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩) * g.E k m := by
  have hm := m.2
  rw [g.S_swap hg k s hs]
  rcases lt_trichotomy (m : ℕ) s with h | h | h
  · -- `m < s`
    have hσ : ((Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩ : Equiv.Perm (Fin k)) m : ℕ) = m := by
      rw [val_swap_apply]
      split_ifs <;> simp_all
    rw [hσ, dbl_swap_of_lt hs h, g.S_swap hg (k + 1) (s + 1) (by omega)]
    unfold E
    rw [ite_eq_left (by omega)]
    split_ifs with h1 h2 h2
    · rw [← hg.N1 m s h]; simp [mul_assoc]
    · omega
    · omega
    · rw [← hg.N2 m s h]; simp [mul_assoc]
  · rcases (by omega : (m : ℕ) = s ∨ s < (m : ℕ)) with h | h
    · -- `m = s`
      have hσ : ((Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩ : Equiv.Perm (Fin k)) m : ℕ) = s + 1 := by
        rw [val_swap_apply]
        simp [h]
      rw [hσ, dbl_swap_left hs h, map_mul, g.S_swap hg (k + 1) s (by omega),
        g.S_swap hg (k + 1) (s + 1) (by omega), ite_eq_left (by omega : s + 3 ≤ k + 1)]
      unfold E
      rw [h, ite_eq_left (by omega : s + 2 ≤ k)]
      split_ifs <;> first
        | omega
        | (rw [← mul_assoc]; exact hg.N4 s)
        | (rw [one_mul]; exact hg.N5 s)
    · omega
  · rcases (by omega : (m : ℕ) = s + 1 ∨ s + 1 < (m : ℕ)) with h' | h'
    · -- `m = s + 1`
      have hσ : ((Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩ : Equiv.Perm (Fin k)) m : ℕ) = s := by
        rw [val_swap_apply]
        simp [h']
      rw [hσ, dbl_swap_right hs h', map_mul, g.S_swap hg (k + 1) s (by omega),
        g.S_swap hg (k + 1) (s + 1) (by omega), ite_eq_left (by omega : s + 3 ≤ k + 1)]
      unfold E
      rw [h', ite_eq_left (by omega : s + 2 ≤ k)]
      split_ifs <;> first
        | omega
        | (rw [← mul_assoc]; exact hg.N6 s)
        | (rw [← mul_assoc, mul_one]; exact hg.N7 s)
    · -- `m > s + 1`
      have hσ : ((Equiv.swap ⟨s, by omega⟩ ⟨s + 1, hs⟩ : Equiv.Perm (Fin k)) m : ℕ) = m := by
        rw [val_swap_apply]
        split_ifs <;> simp_all
      rw [hσ, dbl_swap_of_gt hs h', g.S_swap hg (k + 1) s (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega)]
      unfold E
      split_ifs with h1
      · exact (Commute.inv_left (hg.N3 s m (by omega))).eq
      · rw [one_mul, mul_one]

/-- **Naturality of splitting.** Splitting position `m` of a code with `k` leaves and then
permuting the new positions by `dbl σ m` equals permuting by `σ` and then splitting position
`σ m`: `E k (σ m) * S (k + 1) (dbl σ m) = S k σ * E k m`, given the relation families
`ThompsonV.Gens.Families`. This lemma is derived here. -/
theorem naturality (hg : g.Families) {k : ℕ} (σ : Equiv.Perm (Fin k)) (m : Fin k) :
    g.E k (σ m) * g.S hg (k + 1) (dbl σ m) = g.S hg k σ * g.E k m := by
  obtain _ | n := k
  · exact m.elim0
  · have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hmem using Submonoid.closure_induction generalizing m with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      exact g.naturality_swap hg (k := n + 1) (s := i) (Nat.succ_lt_succ i.2) m
    | one => simp
    | mul σ τ _ _ hσ hτ =>
      rw [dbl_mul, map_mul, map_mul, Equiv.Perm.mul_apply, ← mul_assoc, hσ (τ m), mul_assoc, hτ m,
        ← mul_assoc]

end Gens

end ThompsonV
