/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The maximum in permutations avoiding 321 and vincular 2143

Delete the maximum at a given cut. If the previous maximum precedes the cut,
its increasing suffix permits reinsertion. Otherwise both sides of the cut
are increasing and the previous maximum is last. These two cases give a count
by earlier slots and a count by two increasing blocks, respectively.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

/-- The vincular pattern `2143`: a classical `2143`
occurrence at positions `i₁ < i₂ < i₃ < i₄` with
`i₂ = i₁ + 1`, i.e. `σ(i₁ + 1) < σ(i₁) < σ(i₄) < σ(i₃)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 1 (vincular
pattern `2143`). -/
def HasVincular2143 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i i' j k : Fin n, i'.val = i.val + 1 ∧ i' < j ∧ j < k ∧
    σ i' < σ i ∧ σ i < σ k ∧ σ k < σ j

namespace MaxPosition

noncomputable section

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Good {n : ℕ} (σ : Perm n) := ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ
private abbrev pos {n : ℕ} (σ : Perm (n + 1)) := σ.symm (Fin.last n)
private def Split {n : ℕ} (σ : Perm n) (u : ℕ) :=
  ∀ a b : Fin n, a < b → (b.val < u ∨ u ≤ a.val) → σ a < σ b

-- As in Avoid3214123, conjugate minimum insertion by reversal of the value order.
private noncomputable def ins : (n : ℕ) → Fin (n + 1) × Perm n ≃ Perm (n + 1)
  | 0 =>
    { toFun := fun _ => 1
      invFun := fun _ => (0, 1)
      left_inv := fun _ => Prod.ext (Subsingleton.elim (α := Fin 1) ..) (Subsingleton.elim ..)
      right_inv := fun _ => Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) .. }
  | _ + 1 =>
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.equivCongr (Equiv.refl _) Fin.revPerm).trans
      (Equiv.symmEquiv _ _))).trans <| Equiv.Perm.decomposeFin'.symm.trans <|
      (Equiv.symmEquiv _ _).trans (Equiv.equivCongr (Equiv.refl _) Fin.revPerm)

private theorem ins_at {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) :
    ins n (p, τ) p = Fin.last n := by
  cases n with
  | zero => exact Subsingleton.elim (α := Fin 1) ..
  | succ n => simp [ins]

private theorem ins_skip {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) (i : Fin n) :
    ins n (p, τ) (p.succAbove i) = (τ i).castSucc := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h := Equiv.Perm.decomposeFin'Symm_symm_succAbove p (τ.trans Fin.revPerm).symm (τ i).rev
    simpa [ins, Equiv.symmEquiv, Fin.rev_succ] using congrArg Fin.rev h

private theorem skip_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases hi : i.castSucc < p
  · simp [Fin.succAbove_of_castSucc_lt _ _ hi, show i.val < p.val from hi]
  · simp [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi), show ¬ i.val < p.val from hi]

private theorem at_pos {n : ℕ} (σ : Perm (n + 1)) : σ (pos σ) = Fin.last n :=
  σ.apply_symm_apply _

private theorem pos_ins {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) : pos (ins n (p, τ)) = p :=
  (ins n (p, τ)).injective ((at_pos _).trans (ins_at p τ).symm)

private theorem desc {n : ℕ} {σ : Perm n} (h : ¬ HasPattern σ pat321) {a b c : Fin n}
    (ab : a < b) (bc : b < c) (cb : σ c < σ b) (ba : σ b < σ a) : False :=
  h ((hasPattern_pat321_iff σ).2 ⟨a, b, c, ab, bc, cb, ba⟩)

private theorem suffix {n : ℕ} {σ : Perm (n + 1)} (h : ¬ HasPattern σ pat321)
    {a b : Fin (n + 1)} (ha : pos σ < a) (ab : a < b) : σ a < σ b := by
  rcases (σ.injective.ne ab.ne).lt_or_gt with hlt | hgt
  · exact hlt
  · apply False.elim (desc h ha ab hgt ?_)
    exact lt_of_le_of_ne (at_pos σ ▸ Fin.le_last _) (σ.injective.ne ha.ne')

-- Adjacency of the first two witnesses can be lost under insertion only when
-- the inserted maximum then starts a decreasing triple with the last two witnesses.
private theorem good_delete {n : ℕ} (p : Fin (n + 1)) (τ : Perm n)
    (h : Good (ins n (p, τ))) : Good τ := by
  let f := p.succAbove
  have hp {a b : Fin n} (ab : a < b) : f a < f b := Fin.succAbove_lt_succAbove_iff.2 ab
  have hv {a b : Fin n} (ab : τ a < τ b) : ins n (p, τ) (f a) < ins n (p, τ) (f b) := by
    simpa only [f, ins_skip, Fin.castSucc_lt_castSucc_iff] using ab
  constructor
  · rw [hasPattern_pat321_iff]
    rintro ⟨a, b, c, ab, bc, cb, ba⟩
    exact desc h.1 (hp ab) (hp bc) (hv cb) (hv ba)
  · rintro ⟨a, b, c, d, adj, bc, cd, ba, ad, dc⟩
    by_cases hc : p < f c
    · apply desc h.1 hc (hp cd) (hv dc)
      change ins n (p, τ) (p.succAbove c) < ins n (p, τ) p
      rw [ins_at, ins_skip]
      exact Fin.castSucc_lt_last _
    · apply h.2 ⟨f a, f b, f c, f d, ?_, hp bc, hp cd, hv ba, hv ad, hv dc⟩
      have hc' : c.val < p.val := by
        by_contra! e
        exact hc ((Fin.lt_succAbove_iff_le_castSucc ..).2 e)
      have hb : b.val < p.val := lt_trans bc hc'
      simpa only [f, skip_val, ite_eq_left hb, ite_eq_left (show a.val < p.val by omega)] using adj

private theorem good_right {n : ℕ} (p : Fin (n + 2)) (τ : Perm (n + 1))
    (hq : (pos τ).val < p.val) (h : Good τ) : Good (ins _ (p, τ)) := by
  let σ := ins (n + 1) (p, τ)
  let f := p.succAbove
  have hv {a b : Fin (n + 1)} : σ (f a) < σ (f b) ↔ τ a < τ b := by
    simp only [σ, f, ins_skip, Fin.castSucc_lt_castSucc_iff]
  have below {a b : Fin (n + 2)} (ab : σ a < σ b) : a ≠ p := by
    intro ha
    rw [ha, show σ p = Fin.last (n + 1) from ins_at p τ] at ab
    exact (not_lt_of_ge (Fin.le_last _)) ab
  constructor
  · rw [hasPattern_pat321_iff]
    rintro ⟨a, b, c, ab, bc, cb, ba⟩
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (below ba)
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (below cb)
    have bc' := Fin.succAbove_lt_succAbove_iff.1 bc
    by_cases ha : a = p
    · subst a
      have hb : p.val ≤ b.val := (Fin.lt_succAbove_iff_le_castSucc ..).1 ab
      exact (suffix h.1 (Nat.lt_of_lt_of_le hq hb) bc').not_gt (hv.1 cb)
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
      exact desc h.1 (Fin.succAbove_lt_succAbove_iff.1 ab) bc' (hv.1 cb) (hv.1 ba)
  · rintro ⟨a, b, c, d, adj, bc, cd, ba, ad, dc⟩
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (below ad)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (below ba)
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (below dc)
    have ab : a < b := Fin.succAbove_lt_succAbove_iff.1
      (show p.succAbove a < p.succAbove b by omega)
    have adj' : b.val = a.val + 1 := by
      simp only [skip_val] at adj
      split_ifs at adj <;> omega
    by_cases hc : c = p
    · subst c
      have hd : pos τ < d := Nat.lt_of_lt_of_le hq ((Fin.lt_succAbove_iff_le_castSucc ..).1 cd)
      have hb : b < pos τ := by
        by_contra! he
        rcases lt_trichotomy a (pos τ) with ha | ha | ha
        · have heq : b = pos τ := Fin.ext (by omega)
          have v := hv.1 ba
          rw [heq, at_pos] at v
          exact (not_lt_of_ge (Fin.le_last _)) v
        · have v := hv.1 ad
          rw [ha, at_pos] at v
          exact (not_lt_of_ge (Fin.le_last _)) v
        · exact (suffix h.1 ha ab).not_gt (hv.1 ba)
      exact h.2 ⟨a, b, pos τ, d, adj', hb, hd, hv.1 ba, hv.1 ad,
        lt_of_le_of_ne (at_pos τ ▸ Fin.le_last _) (τ.injective.ne hd.ne')⟩
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hc
      exact h.2 ⟨a, b, c, d, adj', Fin.succAbove_lt_succAbove_iff.1 bc,
        Fin.succAbove_lt_succAbove_iff.1 cd, hv.1 ba, hv.1 ad, hv.1 dc⟩

-- Strict increase on adjacent prefix positions implies strict increase on the whole prefix.
private theorem prefix_of_adj {n : ℕ} (τ : Perm (n + 1)) (u : ℕ)
    (h : ∀ a b : Fin (n + 1), b.val = a.val + 1 → b.val < u → τ a < τ b)
    {a b : Fin (n + 1)} (ab : a < b) (hb : b.val < u) : τ a < τ b := by
  induction b using Fin.induction with
  | zero => exact ((not_lt_of_ge (Fin.zero_le a)) ab).elim
  | succ b ih =>
    have e := h b.castSucc b.succ rfl hb
    rcases lt_or_eq_of_le (show a ≤ b.castSucc from Nat.le_of_lt_succ ab) with ha | rfl
    · exact (ih ha (Nat.lt_trans (Nat.lt_succ_self b.val) hb)).trans e
    · exact e

private theorem split_of_good_left {n : ℕ} (p : Fin (n + 2)) (τ : Perm (n + 1))
    (hq : p.val ≤ (pos τ).val) (h : Good (ins _ (p, τ))) : Split τ p.val := by
  let σ := ins (n + 1) (p, τ)
  let f := p.succAbove
  have hv {a b : Fin (n + 1)} : σ (f a) < σ (f b) ↔ τ a < τ b := by
    simp only [σ, f, ins_skip, Fin.castSucc_lt_castSucc_iff]
  have hq' : p < f (pos τ) := (Fin.lt_succAbove_iff_le_castSucc ..).2 hq
  intro a b ab side
  rcases side with hb | ha
  · refine prefix_of_adj τ p.val (fun i j adj hj => ?_) ab hb
    have hi : i.val < p.val := by omega
    rcases (τ.injective.ne (show i ≠ j by intro e; subst j; omega)).lt_or_gt with v | v
    · exact v
    · apply False.elim (h.2 ⟨f i, f j, p, f (pos τ), ?_, ?_, hq', hv.2 v, ?_, ?_⟩)
      · simpa only [f, skip_val, ite_eq_left hi, ite_eq_left hj] using adj
      · change (p.succAbove j).val < p.val
        simp [skip_val, hj]
      · apply hv.2
        apply lt_of_le_of_ne (at_pos τ ▸ Fin.le_last _) (τ.injective.ne ?_)
        intro e
        subst i
        omega
      · dsimp only [σ, f]
        rw [ins_skip, ins_at]
        exact Fin.castSucc_lt_last _
  · apply hv.1
    apply suffix h.1 _ (Fin.succAbove_lt_succAbove_iff.2 ab)
    rw [pos_ins]
    exact (Fin.lt_succAbove_iff_le_castSucc ..).2 ha

private theorem good_of_split {n : ℕ} (σ : Perm n) (u : ℕ) (h : Split σ u) : Good σ := by
  have cross {a b : Fin n} (ab : a < b) (ba : σ b < σ a) : a.val < u ∧ u ≤ b.val := by
    have hn : ¬ (b.val < u ∨ u ≤ a.val) := fun e => (h a b ab e).not_gt ba
    omega
  constructor
  · rw [hasPattern_pat321_iff]
    rintro ⟨a, b, c, ab, bc, cb, ba⟩
    exact (cross bc cb).1.not_ge (cross ab ba).2
  · rintro ⟨a, b, c, d, adj, bc, cd, ba, -, dc⟩
    have h₁ := (cross (show a < b by omega) ba).2
    have h₂ := (cross cd dc).1
    omega

-- A maximum ending either block may be removed without changing the other comparisons.
private theorem split_ins_iff {n : ℕ} (p : Fin (n + 1)) (τ : Perm n) (u : ℕ)
    (hp : p.val + 1 = u ∨ p.val = n ∧ u ≤ n) :
    Split (ins n (p, τ)) u ↔ Split τ (if p.val < u then u - 1 else u) := by
  let σ := ins n (p, τ)
  have hv {a b : Fin n} : σ (p.succAbove a) < σ (p.succAbove b) ↔ τ a < τ b := by
    simp only [σ, ins_skip, Fin.castSucc_lt_castSucc_iff]
  have side (a b : Fin n) : ((p.succAbove b).val < u ∨ u ≤ (p.succAbove a).val) ↔
      (b.val < (if p.val < u then u - 1 else u) ∨ (if p.val < u then u - 1 else u) ≤ a.val) := by
    simp only [skip_val]
    split_ifs <;> omega
  constructor
  · intro h a b ab hs
    exact hv.1 (h _ _ (Fin.succAbove_lt_succAbove_iff.2 ab) ((side _ _).2 hs))
  · intro h a b ab hs
    by_cases ha : a = p
    · subst a
      exfalso
      omega
    by_cases hb : b = p
    · subst b
      rw [ins_at]
      apply lt_of_le_of_ne (Fin.le_last _)
      rw [← ins_at p τ]
      exact (ins n (p, τ)).injective.ne ab.ne
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hb
    exact hv.2 (h _ _ (Fin.succAbove_lt_succAbove_iff.1 ab) ((side _ _).1 hs))

private theorem good_ins {n : ℕ} (p : Fin (n + 2)) (τ : Perm (n + 1)) :
    Good (ins _ (p, τ)) ↔ if (pos τ).val < p.val then Good τ else Split τ p.val := by
  split_ifs with hq
  · exact ⟨good_delete p τ, good_right p τ hq⟩
  · exact ⟨split_of_good_left p τ (by omega), fun h => good_of_split _ (p.val + 1)
      ((split_ins_iff p τ (p.val + 1) (Or.inl rfl)).2 (by simpa using h))⟩

private theorem split_pos {n : ℕ} {σ : Perm (n + 1)} {u : ℕ} (h : Split σ u) :
    (pos σ).val + 1 = u ∨ pos σ = Fin.last n := by
  by_contra! bad
  have hn : (pos σ).val ≠ n := fun he => bad.2 (Fin.ext he)
  let b : Fin (n + 1) := ⟨(pos σ).val + 1, by omega⟩
  have e := h (pos σ) b (Nat.lt_succ_self _)
    (by change (pos σ).val + 1 < u ∨ u ≤ (pos σ).val; omega)
  rw [at_pos] at e
  exact (not_lt_of_ge (Fin.le_last _)) e

private theorem card_parts {α : Type} [Finite α] (P Q R : α → Prop)
    (h : ∀ x, P x ↔ Q x ∨ R x) (hd : ∀ x, Q x → R x → False) :
    Nat.card {x // P x} = Nat.card {x // Q x} + Nat.card {x // R x} := by
  let f : {x // Q x} ⊕ {x // R x} → {x // P x} := Sum.elim
    (fun x => ⟨x.val, (h _).2 (Or.inl x.2)⟩) (fun x => ⟨x.val, (h _).2 (Or.inr x.2)⟩)
  rw [← Nat.card_sum]
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y eq
    have e := congrArg Subtype.val eq
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      change x = y at e <;> subst y
    · rfl
    · exact (hd x hx hy).elim
    · exact (hd x hy hx).elim
    · rfl
  · rintro ⟨x, hx⟩
    rcases (h x).1 hx with hQ | hR
    · exact ⟨Sum.inl ⟨x, hQ⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, hR⟩, rfl⟩

private theorem card_at {n : ℕ} (p : Fin (n + 1)) (P : Perm (n + 1) → Prop) :
    Nat.card {σ // P σ ∧ (pos σ).val = p.val} = Nat.card {τ // P (ins n (p, τ))} := by
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun τ => ⟨ins n (p, τ.val), τ.2, congrArg Fin.val (pos_ins p τ.val)⟩)
    ⟨?_, ?_⟩
  · intro a b e
    exact Subtype.ext (congrArg Prod.snd ((ins n).injective (congrArg Subtype.val e)))
  · rintro ⟨σ, hs, hp⟩
    obtain ⟨⟨q, τ⟩, rfl⟩ := (ins n).surjective σ
    rw [pos_ins] at hp
    have e : q = p := Fin.ext hp
    subst q
    exact ⟨⟨τ, hs⟩, rfl⟩

private noncomputable def row (n j : ℕ) := Nat.card {σ : Perm (n + 1) // Good σ ∧ (pos σ).val = j}
private noncomputable def below (n j : ℕ) := Nat.card {σ : Perm (n + 1) // Good σ ∧ (pos σ).val < j}
private noncomputable def blocks (n j : ℕ) :=
  if j ≤ n then Nat.card {σ : Perm n // Split σ j} else 0

private theorem below_zero (n : ℕ) : below n 0 = 0 :=
  Nat.card_eq_zero.2 (Or.inl ⟨fun σ => Nat.not_lt_zero _ σ.2.2⟩)

private theorem below_succ (n j : ℕ) : below n (j + 1) = below n j + row n j := by
  apply card_parts
  · intro σ
    grind
  · intro σ h₁ h₂
    exact h₁.2.ne h₂.2

-- With the old maximum on the right, deleting it leaves just two increasing blocks.
private theorem right_count (n j : ℕ) :
    Nat.card {τ : Perm (n + 1) // Split τ j ∧ j ≤ (pos τ).val} = blocks n j := by
  unfold blocks
  split_ifs with hj
  · let p := Fin.last n
    calc
      _ = Nat.card {τ : Perm (n + 1) // Split τ j ∧ (pos τ).val = p.val} := by
        apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
        refine and_congr_right fun h => ⟨fun he => ?_, fun he => by change _ = n at he; omega⟩
        rcases split_pos h with e | e
        · omega
        · exact congrArg Fin.val e
      _ = _ := by
        rw [card_at]
        apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
        simpa [p, Nat.not_lt_of_ge hj] using split_ins_iff p τ j (Or.inr ⟨rfl, hj⟩)
  · apply Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)
    rintro ⟨τ, -, h⟩
    have := (pos τ).isLt
    omega

private theorem row_form (n j : ℕ) (hj : j ≤ n + 1) :
    row (n + 1) j = below n j + blocks n j := by
  let p : Fin (n + 2) := ⟨j, by omega⟩
  change Nat.card {σ : Perm (n + 2) // Good σ ∧ (pos σ).val = p.val} = _
  rw [card_at, ← right_count]
  unfold below
  apply card_parts
  · intro τ
    rw [good_ins]
    change (if (pos τ).val < j then Good τ else Split τ j) ↔ _
    split_ifs <;> grind
  · intro τ h₁ h₂
    exact h₁.2.not_ge h₂.2

private theorem blocks_zero (n : ℕ) : blocks n 0 = 1 := by
  simp only [blocks, Nat.zero_le, ite_true]
  induction n with
  | zero =>
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨1, fun a => Fin.elim0 a⟩,
      fun _ => Subtype.ext (Subsingleton.elim ..)⟩
  | succ n ih =>
    calc
      _ = Nat.card {τ : Perm (n + 1) // Split τ 0 ∧ 0 ≤ (pos τ).val} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun τ =>
          (and_iff_left (Nat.zero_le (pos τ).val)).symm)
      _ = blocks n 0 := right_count n 0
      _ = 1 := by simpa only [blocks, Nat.zero_le, ite_true] using ih

private theorem blocks_succ (n j : ℕ) (hj : j ≤ n) :
    blocks (n + 1) (j + 1) = blocks n j + blocks n (j + 1) := by
  rw [blocks, ite_eq_left (by omega), ← right_count n (j + 1)]
  let p : Fin (n + 1) := ⟨j, by omega⟩
  have left : Nat.card {σ : Perm (n + 1) // Split σ (j + 1) ∧ (pos σ).val = p.val} =
      blocks n j := by
    rw [card_at, blocks, ite_eq_left hj]
    apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simpa [p] using split_ins_iff p τ (j + 1) (Or.inl rfl)
  rw [← left]
  apply card_parts
  · intro σ
    constructor
    · intro hs
      rcases split_pos hs with he | he
      · exact Or.inl ⟨hs, by change _ = j; omega⟩
      · by_cases h : j = n
        · exact Or.inl ⟨hs, by rw [he]; exact h.symm⟩
        · exact Or.inr ⟨hs, by rw [he]; change _ ≤ n; omega⟩
    · exact fun h => h.elim And.left And.left
  · intro σ h₁ h₂
    have h₁' : (pos σ).val = j := h₁.2
    have h₂' := h₂.2
    omega

private theorem row_first (n : ℕ) : row n 0 = 1 := by
  cases n with
  | zero =>
    apply Nat.card_eq_one_iff_exists.2
    have s : Split (1 : Perm 1) 0 := fun _ _ ab _ => ab
    exact ⟨⟨1, good_of_split _ _ s, rfl⟩, fun _ => Subtype.ext (Equiv.ext fun _ =>
      Subsingleton.elim (α := Fin 1) ..)⟩
  | succ n => rw [row_form _ _ (by omega), below_zero, blocks_zero, zero_add]

private theorem row_last (n : ℕ) : row (n + 1) (n + 1) = below n (n + 1) := by
  rw [row_form _ _ le_rfl, blocks, ite_eq_right (by omega), add_zero]

-- Summing Pascal's rule up to a slot gives the prefix identity needed at the next length.
private theorem pascal (n : ℕ) :
    (∀ j < n, row (n + 1) (j + 1) = row n j + row n (j + 1)) ∧
    (∀ j ≤ n, below (n + 1) (j + 1) = below n j + below n (j + 1)) := by
  induction n with
  | zero =>
    refine ⟨fun j hj => by omega, fun j hj => ?_⟩
    have : j = 0 := by omega
    simp [this, below_succ, below_zero, row_first]
  | succ n ih =>
    have hr (j : ℕ) (hj : j < n + 1) :
        row (n + 2) (j + 1) = row (n + 1) j + row (n + 1) (j + 1) := by
      rw [row_form (n + 1) (j + 1) (by omega), blocks_succ n j (by omega), ih.2 j (by omega),
        row_form n j (by omega), row_form n (j + 1) (by omega)]
      omega
    refine ⟨hr, fun j hj => ?_⟩
    induction j with
    | zero => simp [below_succ, below_zero, row_first]
    | succ j h =>
      have prev := h (by omega)
      have next := hr j (by omega)
      rw [below_succ (n + 2) (j + 1), prev, next, below_succ (n + 1) (j + 1),
        below_succ (n + 1) j]
      omega

private abbrev diag (n : ℕ) := row n n

private theorem diag_rec (n : ℕ) : diag (n + 2) + diag n = 3 * diag (n + 1) := by
  unfold diag
  rw [row_last (n + 1), below_succ (n + 1) (n + 1), (pascal n).2 n le_rfl,
    row_last n, below_succ n n]
  omega

private theorem diag_one : diag 1 = 1 := by
  rw [diag, row_last 0, below_succ, below_zero, row_first, zero_add]

private theorem diag_fib (n : ℕ) : diag (n + 1) = Nat.fib (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact diag_one
  | one =>
    have h := diag_rec 0
    have h₀ : diag 0 = 1 := row_first 0
    change diag 2 + diag 0 = 3 * diag 1 at h
    rw [h₀, diag_one] at h
    change diag 2 = 2
    omega
  | more n h₁ h₂ =>
    have h := diag_rec (n + 1)
    have f₁ : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
    have f₂ : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
    have f₃ : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h₂
    rw [show 2 * (n + 2) + 1 = 2 * n + 5 by omega]
    change diag (n + 2) = Nat.fib (2 * n + 3) at h₂
    change diag (n + 3) = Nat.fib (2 * n + 5)
    change diag (n + 3) + diag (n + 1) = 3 * diag (n + 2) at h
    omega

private noncomputable def count (n k : ℕ) := Nat.card {σ : Perm n //
  ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ ∧
    ∃ j : Fin n, j.val + 1 = k ∧ (σ j).val + 1 = n}

private theorem count_succ (n j : ℕ) : count (n + 1) (j + 1) = row n j := by
  apply Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
  constructor
  · rintro ⟨h, v, i, hi, he⟩
    have e : σ i = Fin.last n := Fin.ext (by change _ = n; omega)
    have ei : i = pos σ := σ.injective (e.trans (at_pos σ).symm)
    exact ⟨⟨h, v⟩, by simpa only [ei, Nat.add_right_cancel_iff] using hi⟩
  · rintro ⟨⟨h, v⟩, he⟩
    exact ⟨h, v, pos σ, by rw [he], by simp only [at_pos, Fin.val_last]⟩

private theorem count_zero (n : ℕ) : count n 0 = 0 := by
  apply Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)
  rintro ⟨σ, -, -, j, hj, -⟩
  omega

private theorem count_out {n k : ℕ} (hk : n < k) : count n k = 0 := by
  apply Nat.card_eq_zero.2 (Or.inl ⟨?_⟩)
  rintro ⟨σ, -, -, j, hj, -⟩
  have := j.isLt
  omega

private theorem diag_two : diag 2 = 2 := diag_fib 1

-- The diagonal correction to the row-polynomial recurrence, including the empty row.
private def delta : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => (diag (n + 1) : ℚ) - diag n

private theorem count_step (n j : ℕ) :
    (count (n + 1) (j + 1) : ℚ) = count n (j + 1) + count n j +
      (if j = n then delta (n + 1) else 0) := by
  rcases lt_trichotomy j n with hj | he | hj
  · rw [ite_eq_right hj.ne, add_zero]
    cases n with
    | zero => omega
    | succ n =>
      cases j with
      | zero => simp [count_succ, row_first, count_zero]
      | succ j =>
        simp only [count_succ]
        have h := (pascal n).1 j (by omega)
        exact_mod_cast h.trans (add_comm ..)
  · subst j
    rw [ite_eq_left rfl, count_out (show n < n + 1 by omega), Nat.cast_zero, zero_add]
    cases n with
    | zero => simp [count_zero, count_succ, row_first, delta]
    | succ n =>
      rw [count_succ, count_succ]
      change (diag (n + 1) : ℚ) = diag n + ((diag (n + 1) : ℚ) - diag n)
      ring
  · simp [ite_eq_right hj.ne', count_out hj, count_out (show n < j + 1 by omega),
      count_out (show n + 1 < j + 1 by omega)]

private theorem delta_rec (n : ℕ) : delta (n + 4) + delta (n + 2) = 3 * delta (n + 3) := by
  have h (k : ℕ) : (diag (k + 2) : ℚ) + diag k = 3 * diag (k + 1) := by
    exact_mod_cast diag_rec k
  simp only [delta]
  linarith [h n, h (n + 1)]

private abbrev Poly := Polynomial ℚ
private abbrev Series := PowerSeries Poly
private abbrev t : Series := PowerSeries.C Polynomial.X
private noncomputable def polyRow (n : ℕ) : Poly :=
  ∑ k ∈ Finset.Icc 1 n, (count n k : Poly) * Polynomial.X ^ k
private noncomputable def G : Series := PowerSeries.mk polyRow
private noncomputable def H : Series := PowerSeries.mk fun n =>
  Polynomial.C (delta n) * Polynomial.X ^ n
private noncomputable def lag (F : Series) := F * PowerSeries.X
private noncomputable def shift (F : Series) := lag (F * t)

private theorem poly_coeff (n j : ℕ) : (polyRow n).coeff j = count n j := by
  have mon (a k : ℕ) : (a : Poly) * Polynomial.X ^ k = Polynomial.monomial k (a : ℚ) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]
  simp only [polyRow, mon, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hj : j ∈ Finset.Icc 1 n
  · rw [ite_eq_left hj]
  · have hz : count n j = 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact count_zero n
      · exact count_out (by by_contra! h; exact hj (Finset.mem_Icc.mpr ⟨hp, h⟩))
    rw [ite_eq_right hj, hz, Nat.cast_zero]

private theorem lag_coeff_zero (F : Series) : PowerSeries.coeff 0 (lag F) = 0 := by
  rw [lag, ← pow_one (PowerSeries.X : Series), PowerSeries.coeff_mul_X_pow']
  simp

private theorem lag_coeff_succ (F : Series) (n : ℕ) :
    PowerSeries.coeff (n + 1) (lag F) = PowerSeries.coeff n F := by
  rw [lag, ← pow_one (PowerSeries.X : Series), PowerSeries.coeff_mul_X_pow']
  simp

private theorem shift_coeff_zero (F : Series) : PowerSeries.coeff 0 (shift F) = 0 :=
  lag_coeff_zero _

private theorem shift_coeff_succ (F : Series) (n : ℕ) :
    PowerSeries.coeff (n + 1) (shift F) = PowerSeries.coeff n F * Polynomial.X := by
  rw [shift, lag_coeff_succ, PowerSeries.coeff_mul_C]

private theorem first_factor : G - lag G - shift G = H := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [map_sub, lag_coeff_zero, shift_coeff_zero, G, H, polyRow, delta]
  | succ n =>
    simp only [map_sub, lag_coeff_succ, shift_coeff_succ, G, H, PowerSeries.coeff_mk,
      Polynomial.C_mul_X_pow_eq_monomial]
    apply AddMonoidAlgebra.ext
    ext j
    rw [show polyRow n * Polynomial.X = polyRow n * Polynomial.X ^ 1 by rw [pow_one]]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', Polynomial.coeff_monomial,
      poly_coeff]
    cases j with
    | zero => simp [count_zero]
    | succ j =>
      have e := count_step n j
      by_cases eq : j = n
      · subst j
        simp at e ⊢
        linarith
      · simp [eq] at e ⊢
        linarith

-- Clearing the quadratic denominator of the diagonal correction is its order-two recurrence.
private theorem second_factor :
    H - (shift H + shift H + shift H) + shift (shift H) =
      shift 1 - (shift (shift 1) + shift (shift 1) + shift (shift 1)) +
      (shift (shift (shift 1)) + shift (shift (shift 1))) := by
  apply PowerSeries.ext
  intro n
  match n with
  | 0 | 1 | 2 | 3 =>
    norm_num [map_add, map_sub, shift_coeff_zero, shift_coeff_succ, H, PowerSeries.coeff_one,
      delta, diag_one, diag_two, show diag 0 = 1 from row_first 0, pow_succ]
  | n + 4 =>
    have h := congrArg (Polynomial.C : ℚ →+* Poly) (delta_rec n)
    simp only [map_add, map_mul, map_ofNat] at h
    simp only [map_add, map_sub, shift_coeff_succ, H, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, zero_mul, sub_zero, add_zero]
    simp only [pow_succ]
    linear_combination Polynomial.X ^ (n + 4) * h

private theorem generating : (1 - PowerSeries.X - t * PowerSeries.X) *
    (1 - 3 * t * PowerSeries.X + t ^ 2 * PowerSeries.X ^ 2) * G =
    t * PowerSeries.X * (1 - t * PowerSeries.X) * (1 - 2 * t * PowerSeries.X) := by
  calc
    _ = (G - lag G - shift G) *
        (1 - 3 * t * PowerSeries.X + t ^ 2 * PowerSeries.X ^ 2) := by unfold shift lag; ring
    _ = H - (shift H + shift H + shift H) + shift (shift H) := by
      rw [first_factor]
      unfold shift lag
      ring
    _ = _ := by rw [second_factor]; unfold shift lag; ring

end

end MaxPosition

open MaxPosition

/-- **Proposition 5**: with `a(n, k)` the number of
`σ ∈ Sₙ(321, 2143)` (vincular `2143`) with `σ(k) = n`
(1-based), `a(n, 1) = 1` for `n ≥ 1`, `a(n, n) = F_{2n-3}`
for `n > 1`, `a(n, k) = a(n-1, k-1) + a(n-1, k)` for
`1 < k < n`, and `g(x, t) = Σ_{n ≥ 1} Σ_{k=1}^n a(n, k) tᵏ xⁿ`
satisfies
`(1 - x - tx)(1 - 3tx + t²x²) g = tx(1 - tx)(1 - 2tx)`
in `ℚ[t][[x]]`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 5. -/
theorem avoid_321_vincular2143_max_position :
    let a : ℕ → ℕ → ℕ := fun n k => Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ ∧
        ∃ j : Fin n, j.val + 1 = k ∧ (σ j).val + 1 = n}
    let t : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X
    (∀ n : ℕ, 1 ≤ n → a n 1 = 1) ∧
      (∀ n : ℕ, 1 < n → a n n = Nat.fib (2 * n - 3)) ∧
      (∀ n k : ℕ, 1 < k → k < n → a n k = a (n - 1) (k - 1) + a (n - 1) k) ∧
      (1 - PowerSeries.X - t * PowerSeries.X) *
          (1 - 3 * t * PowerSeries.X + t ^ 2 * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun n => ∑ k ∈ Finset.Icc 1 n,
            (a n k : Polynomial ℚ) * Polynomial.X ^ k) =
        t * PowerSeries.X * (1 - t * PowerSeries.X) * (1 - 2 * t * PowerSeries.X) := by
  refine ⟨?_, ?_, ?_, generating⟩
  · rintro (_ | n) hn
    · omega
    · exact (count_succ n 0).trans (row_first n)
  · rintro (_ | _ | n) hn
    · omega
    · omega
    · change count (n + 2) (n + 2) = _
      rw [count_succ, show 2 * (n + 2) - 3 = 2 * n + 1 by omega]
      exact diag_fib n
  · rintro (_ | n) (_ | _ | j) hk hn
    · omega
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      change count (m + 2) (j + 2) = count (m + 1) (j + 1) + count (m + 1) (j + 2)
      simp only [count_succ]
      exact (pascal m).1 j (by omega)

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
