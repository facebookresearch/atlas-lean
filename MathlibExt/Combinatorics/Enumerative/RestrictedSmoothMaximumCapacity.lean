/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothWordCount
import all MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
import Mathlib.Tactic.IntervalCases

/-!
# Maximum capacity without adjacent ones

Count the columns reaching each water depth. A deepest basin needs a record ramp before it
and two transitions through the intermediate depths. If two deepest columns are adjacent,
one of them is at height at least two, requiring an extra record. Otherwise the deepest
columns occupy at most every other slot between the ramps. A basin with an alternating
floor attains the resulting bound. This proves equation (41) in Mansour and Shattuck,
*Enumeration of Catalan and Smooth Words According to Capacity*, Theorem 9, pp. 29–31.
It constructs a maximizing word; it does not count all maximizers as in equation (42).
-/

namespace MetaMathlibExt
namespace RestrictedBasins
open Finset Polynomial

private abbrev depth {n} (w : Fin n → ℕ) := capDepth w
private abbrev layer {n} (w : Fin n → ℕ) (k : ℕ) := univ.filter fun i => k < depth w i

private lemma adj {n} {w : Fin n → ℕ} (hw : w ∈ restrictedSmoothWords n) {i j : Fin n}
    (hij : j.val = i.val + 1) : depth w i ≤ depth w j + 1 ∧ depth w j ≤ depth w i + 1 := by
  have hl : beforeCap w j = max (w i) (beforeCap w i) := by
    have e : (univ.filter (· < j)) = insert i (univ.filter (· < i)) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [beforeCap, e, sup_insert]
  have hr : afterCap w i = max (w j) (afterCap w j) := by
    have e : (univ.filter (i < ·)) = insert j (univ.filter (j < ·)) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
    rw [afterCap, e, sup_insert]
  have hs := ((mem_restrictedSmoothWords_iff _).mp hw).2.2 i j hij
  change min _ _ - _ ≤ min _ _ - _ + 1 ∧ min _ _ - _ ≤ min _ _ - _ + 1
  rw [hl, hr]; omega

private lemma ends {n} (w : Fin (n + 1) → ℕ) : depth w 0 = 0 ∧ depth w (Fin.last n) = 0 := by
  have left : beforeCap w 0 = 0 := by simp [beforeCap]
  have right : afterCap w (Fin.last n) = 0 := by
    apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro j hj
    exact ((Fin.le_last j).not_gt (mem_filter.mp hj).2).elim
  simp [depth, capDepth, left, right]

private lemma lipschitz {n} (f : Fin n → ℕ)
    (hf : ∀ i j : Fin n, j.val = i.val + 1 → f j ≤ f i + 1) {i j : Fin n} (h : i ≤ j) :
    f j + i.val ≤ f i + j.val := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have dec : Antitone (fun k : Fin (n + 1) => (f k : ℤ) - k.val) := by
      apply Fin.antitone_iff_succ_le.mpr; intro k
      have step := hf k.castSucc k.succ rfl
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    have le := dec h; dsimp only at le; omega

private lemma walls {n} {w : Fin n → ℕ} {i : Fin n} {d : ℕ} (hd : 0 < d) (hi : depth w i = d) :
    ∃ l r, l < i ∧ i < r ∧ w i + d ≤ w l ∧ w i + d ≤ w r := by
  have hb : d + w i ≤ beforeCap w i := by change min _ _ - _ = d at hi; omega
  have ha : d + w i ≤ afterCap w i := by change min _ _ - _ = d at hi; omega
  have nonempty {s : Finset (Fin n)} (h : 0 < s.sup w) : s.Nonempty := by
    by_contra he; simp [not_nonempty_iff_eq_empty.mp he] at h
  obtain ⟨l, hl, el⟩ := exists_mem_eq_sup _ (nonempty (show 0 < beforeCap w i by omega)) w
  obtain ⟨r, hr, er⟩ := exists_mem_eq_sup _ (nonempty (show 0 < afterCap w i by omega)) w
  change beforeCap w i = w l at el
  change afterCap w i = w r at er
  exact ⟨l, r, (mem_filter.mp hl).2, (mem_filter.mp hr).2, by omega, by omega⟩

-- A layer below the deepest column misses all first records up to height H, one right-hand
-- zero, and one positive column on each side at each intermediate depth.
private lemma budget {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ restrictedSmoothWords (n + 1))
    {d H k} {q : Fin (n + 1)} (hq : depth w q = d) (hd : 0 < d) (hk : k < d) (hh : H ≤ w q + d) :
    (layer w k).card + H + 2 * k + 1 ≤ n + 1 := by
  obtain ⟨l, r, hl, _, hL, _⟩ := walls hd hq
  have prop := (mem_restrictedSmoothWords_iff _).mp hw
  have hcat : w ∈ catalanWords (n + 1) := (mem_catalanWords_iff _).mpr
    ⟨prop.1, prop.2.1, fun i j e => (prop.2.2 i j e).1⟩
  have recs (a : Fin H) : ∃ i : Fin (n + 1), i < q ∧ w i = a.val + 1 ∧ depth w i = 0 := by
    obtain ⟨i, hi, e, pre⟩ := first_record w hcat l (k := a.val + 1)
      (by omega) (by have := a.isLt; omega)
    exact ⟨i, hi.trans_lt hl, e, record_depth_zero w i (fun j hj => (pre j hj).trans_eq e.symm)⟩
  choose recIdx recBefore recVal recDry using recs
  have hz := ends w
  have left (a : Fin k) : ∃ i : Fin (n + 1), i < q ∧ depth w i = a.val + 1 := by
    obtain ⟨i, _, e, pre⟩ := first_crossing (depth w) (fun i j e => (adj hw e).2) 0 (a.val + 1)
      (by rw [hz.1]; omega) ⟨q, Fin.zero_le _, by have := a.isLt; omega⟩
    refine ⟨i, ?_, e⟩
    by_contra! h; rcases eq_or_lt_of_le h with eq | lt
    · subst i; have := a.isLt; omega
    · have := pre q (Fin.zero_le _) lt; have := a.isLt; omega
  have right (a : Fin (k + 1)) : ∃ i : Fin (n + 1), q < i ∧ depth w i = a.val := by
    by_cases zero : a.val = 0
    · refine ⟨Fin.last n, lt_of_le_of_ne (Fin.le_last _) ?_, hz.2.trans zero.symm⟩
      intro e; rw [e, hz.2] at hq; omega
    let rev (i : Fin (n + 1)) := depth w i.rev
    have hs (i j : Fin (n + 1)) (e : j.val = i.val + 1) : rev j ≤ rev i + 1 :=
      (adj hw (i := j.rev) (j := i.rev) (by
        simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega)).1
    obtain ⟨i, _, ei, pre⟩ := first_crossing rev hs 0 a.val
      (by rw [show rev 0 = 0 by simpa [rev] using hz.2]; omega)
      ⟨q.rev, Fin.zero_le _, by simp only [rev, Fin.rev_rev, hq]; have := a.isLt; omega⟩
    have lt : i < q.rev := by
      by_contra! h; rcases eq_or_lt_of_le h with eq | lt
      · subst i; simp only [rev, Fin.rev_rev, hq] at ei; have := a.isLt; omega
      · have e := pre q.rev (Fin.zero_le _) lt; simp only [rev, Fin.rev_rev, hq] at e
        have := a.isLt; omega
    exact ⟨i.rev, by simpa using Fin.rev_lt_rev.mpr lt, ei⟩
  choose L Llt Lv using left; choose R Rgt Rv using right
  let S := univ.filter (fun i => ¬ k < depth w i)
  let f : Fin H ⊕ (Fin k ⊕ Fin (k + 1)) → S := Sum.elim
    (fun a => ⟨recIdx a, mem_filter.mpr ⟨mem_univ _, by simp [recDry]⟩⟩)
    (Sum.elim (fun a => ⟨L a, mem_filter.mpr ⟨mem_univ _, by rw [Lv]; have := a.isLt; omega⟩⟩)
      (fun a => ⟨R a, mem_filter.mpr ⟨mem_univ _, by rw [Rv]; have := a.isLt; omega⟩⟩))
  have inj : Function.Injective f := by
    intro a b he; have e := congrArg Subtype.val he
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at e
    · have := (recVal a).symm.trans ((congrArg w e).trans (recVal b))
      simp [Fin.ext (by omega : a.val = b.val)]
    · have := (recDry a).symm.trans ((congrArg (depth w) e).trans (Lv b)); omega
    · have := recBefore a; rw [e] at this; exact (this.asymm (Rgt b)).elim
    · have := (Lv a).symm.trans ((congrArg (depth w) e).trans (recDry b)); omega
    · have := (Lv a).symm.trans ((congrArg (depth w) e).trans (Lv b))
      simp [Fin.ext (by omega : a.val = b.val)]
    · have := Llt a; rw [e] at this; exact (this.asymm (Rgt b)).elim
    · have := Rgt a; rw [e] at this; exact (this.asymm (recBefore b)).elim
    · have := Rgt a; rw [e] at this; exact (this.asymm (Llt b)).elim
    · have := (Rv a).symm.trans ((congrArg (depth w) e).trans (Rv b)); simp [Fin.ext this]
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at count
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (fun i => k < depth w i)
  change (layer w k).card + S.card = _ at h; rw [card_fin] at h; omega

private lemma span {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ restrictedSmoothWords (n + 1))
    {d} {q : Fin (n + 1)} (hd : 0 < d) (hq : depth w q = d) :
    2 * d ≤ q.val ∧ q.val + d ≤ n := by
  obtain ⟨l, r, hl, hr, hlw, hrw⟩ := walls hd hq
  have hp := (mem_restrictedSmoothWords_iff w).mp hw
  have inc {i j : Fin (n + 1)} (e : i ≤ j) := lipschitz w (fun a b h => (hp.2.2 a b h).1) e
  have rev (i j : Fin (n + 1)) (e : j.val = i.val + 1) : w j.rev ≤ w i.rev + 1 :=
    (hp.2.2 j.rev i.rev (by simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega)).2.1
  have A := inc (Fin.zero_le l); have B := inc hr.le
  have C := lipschitz (fun i => w i.rev) rev (Fin.rev_le_rev.mpr hl.le)
  simp only [Fin.val_rev, Fin.rev_rev] at C
  have := hp.2.1 0 rfl; have := hp.1 q; have := l.isLt; have := q.isLt; have := r.isLt
  simp only [Fin.val_zero, add_zero] at A; omega

private lemma layer_sum {n d} (w : Fin n → ℕ) (bound : ∀ i, depth w i ≤ d) :
    ∑ k ∈ range d, (layer w k).card = wordCapacity w := by
  simp only [layer, card_filter]; rw [sum_comm]; apply sum_congr rfl; intro i _
  have eqn : (range d).filter (fun k => k < depth w i) = range (depth w i) := by
    ext k; simp only [mem_filter, mem_range]; have := bound i; omega
  have h := congrArg Finset.card eqn; simpa only [card_filter, card_range] using h

private lemma separated {n d : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ restrictedSmoothWords (n + 1))
    (bound : ∀ i, depth w i ≤ d + 1)
    (iso : ∀ i j : Fin (n + 1), j.val = i.val + 1 → depth w i = d + 1 → depth w j ≠ d + 1) :
    (layer w d).card ≤ (n + 1 - 3 * (d + 1) + 1) / 2 := by
  let f (i : Fin (n + 1)) := (i.val - 2 * (d + 1)) / 2
  have eqn (i) (hi : i ∈ layer w d) : depth w i = d + 1 := by
    have := (mem_filter.mp hi).2; have := bound i; omega
  apply le_trans (card_le_card_of_injOn (s := layer w d)
    (t := range ((n + 1 - 3 * (d + 1) + 1) / 2)) f ?_ ?_) (card_range _).le
  · intro i hi; have h := span hw (by omega) (eqn i hi); apply mem_range.mpr; dsimp [f]; omega
  · intro i hi j hj e
    have I := eqn i hi; have J := eqn j hj
    have A := span hw (by omega) I; have B := span hw (by omega) J
    dsimp [f] at e; apply Fin.ext
    by_contra ne; rcases lt_or_gt_of_ne ne with lt | lt
    · exact iso i j (by omega) I J
    · exact iso j i (by omega) J I

private lemma total_budget {n d H b : ℕ} {w : Fin (n + 1) → ℕ} (bound : ∀ i, depth w i ≤ d + 1)
    (layers : ∀ k ≤ d, (layer w k).card + H + 2 * k + 1 + (if k = d then b else 0) ≤ n + 1) :
    wordCapacity w + (d + 1) * H + (d + 1) ^ 2 + b ≤ (d + 1) * (n + 1) := by
  have h := sum_le_sum (s := range (d + 1))
    (fun k hk => layers k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq', mem_range, Nat.lt_succ_self, ite_true, layer_sum w bound] at h
  have tr := sum_range_id_mul_two (d + 1); rw [Nat.add_sub_cancel] at tr
  rw [← Finset.mul_sum (range (d + 1)) (fun k : ℕ => k) 2] at h
  nlinarith only [h, tr]

private def target (m p : ℕ) : ℤ := 8 * (m : ℤ) ^ 2 + (2 * (p : ℤ) - 3) * m +
  if p ≤ 3 then 0 else if p = 4 then 1 else 2 ^ (p - 5)

-- Complete the square in the depth for each of the two layer bounds. Rounding the
-- resulting upper bound down gives the eight residue classes.
private lemma optimize {m p : ℕ} (hp : p ≤ 7) (d c : ℤ)
    (h : 2 * c ≤ 2 * d * (8 * (m : ℤ) + p - 2 * d - 2) ∨
      2 * c ≤ 2 * d * (8 * (m : ℤ) + p - 2 * d - 1) - (8 * (m : ℤ) + p - 3 * d) + 1) :
    c ≤ target m p := by
  unfold target; have hm : (0 : ℤ) ≤ m := by positivity
  rcases h with h | h
  · have sq := sq_nonneg (4 * (d - 2 * (m : ℤ)) - ((p : ℤ) - 2))
    interval_cases p <;> norm_num at * <;> nlinarith only [h, sq, hm]
  · have sq := sq_nonneg (8 * (d - 2 * (m : ℤ)) - (2 * (p : ℤ) + 1))
    interval_cases p <;> norm_num at * <;> nlinarith only [h, sq]

private lemma upper {m p : ℕ} (hp : p ≤ 7) {n : ℕ} (hn : n + 1 = 8 * m + p)
    (w : Fin (n + 1) → ℕ) (hw : w ∈ restrictedSmoothWords (n + 1)) :
    (wordCapacity w : ℤ) ≤ target m p := by
  let D := univ.sup (depth w)
  have bound (i : Fin (n + 1)) : depth w i ≤ D := le_sup (mem_univ i)
  obtain ⟨q, _, eqn⟩ := exists_mem_eq_sup univ univ_nonempty (depth w)
  change D = depth w q at eqn
  cases eD : D with
  | zero =>
    have eqc : wordCapacity w = 0 := by
      apply sum_eq_zero; intro i _; exact Nat.eq_zero_of_le_zero ((bound i).trans_eq eD)
    rw [eqc]; apply optimize hp 0; exact Or.inl (by norm_num)
  | succ d =>
    have hb (i) := (bound i).trans_eq eD
    have eqd := eqn.symm.trans eD
    have pos := ((mem_restrictedSmoothWords_iff w).mp hw).1
    have sz : (n : ℤ) + 1 = 8 * (m : ℤ) + p := by exact_mod_cast hn
    apply optimize hp ((d : ℤ) + 1)
    by_cases deep : ∃ i, depth w i = d + 1 ∧ 2 ≤ w i
    · obtain ⟨i, hi, hh⟩ := deep
      have tot := total_budget (H := d + 3) (b := 0) hb (fun k hk => by
        simpa using budget hw hi (by omega) (Nat.lt_succ_of_le hk) (H := d + 3) (by omega))
      have h := (Nat.cast_le (α := ℤ)).mpr tot; push_cast at h; left; nlinarith only [h, sz]
    · have iso (i j : Fin (n + 1)) (e : j.val = i.val + 1)
          (I : depth w i = d + 1) (J : depth w j = d + 1) : False := by
        have s := ((mem_restrictedSmoothWords_iff w).mp hw).2.2 i j e
        have h1 (k) (h : depth w k = d + 1) : w k = 1 := by
          have h' : ¬ 2 ≤ w k := fun hh => deep ⟨k, h, hh⟩; have := pos k; omega
        exact s.2.2 ⟨h1 i I, h1 j J⟩
      have sep := separated hw hb iso
      have A := span hw (by omega) eqd
      let b := (n + 1 - 3 * (d + 1)) / 2
      have tot := total_budget (H := d + 2) (b := b) hb (fun k hk => by
        by_cases e : k = d
        · subst k; simp only [ite_true]; dsimp [b]; omega
        · simp only [ite_eq_right e, add_zero]
          exact budget hw eqd (by omega) (by omega) (by have := pos q; omega))
      have h := (Nat.cast_le (α := ℤ)).mpr tot; push_cast at h
      have bh : n + 1 ≤ 3 * (d + 1) + 2 * b + 1 := by dsimp [b]; omega
      have hh := (Nat.cast_le (α := ℤ)).mpr bh; push_cast at hh
      right; nlinarith only [h, hh, sz]

-- The three ramps have length d each. The central floor has L entries, alternating 1, 2.
private def ridge (d L j : ℕ) := if j < d then j + 1 else if j < 2 * d then 2 * d + 1 - j
  else if j < 2 * d + L then 1 + (j - 2 * d) % 2 else 2 + (j - (2 * d + L))

private lemma ridge_mem (d L : ℕ) (hd : 0 < d) (hL : 0 < L) :
    (fun i : Fin (3 * d + L) => ridge d L i.val) ∈ restrictedSmoothWords (3 * d + L) := by
  apply (mem_restrictedSmoothWords_iff _).mpr
  refine ⟨fun i => ?_, fun i hi => ?_, fun i j step => ?_⟩
  · dsimp [ridge]; split_ifs <;> omega
  · simp [ridge, hi, hd]
  · simp only [ridge]; split_ifs <;> omega

private def credit (d L i : ℕ) : ℤ := if i < d then 0 else (d + 1 : ℕ) - (ridge d L i : ℤ)

private lemma ridge_credit (d L : ℕ) (hd : 0 < d) (hL : 0 < L) (i : Fin (3 * d + L)) :
    credit d L i ≤ (depth (fun j : Fin (3 * d + L) => ridge d L j.val) i : ℤ) := by
  let w (j : Fin (3 * d + L)) := ridge d L j.val
  let a : Fin (3 * d + L) := ⟨d, by omega⟩
  let b : Fin (3 * d + L) := ⟨3 * d + L - 1, by omega⟩
  have ha : w a = d + 1 := by dsimp [w, a, ridge]; split_ifs <;> omega
  have hb : w b = d + 1 := by dsimp [w, b, ridge]; split_ifs <;> omega
  by_cases lt : i.val < d
  · simp [credit, lt]
  rw [credit, ite_eq_right lt]; change ((d + 1 : ℕ) : ℤ) - w i ≤ (depth w i : ℤ)
  by_cases e : i = a ∨ i = b
  · rcases e with rfl | rfl <;> simp [ha, hb]
  have la : a < i := by
    change d < i.val; apply lt_of_le_of_ne (by omega); intro z; exact e (Or.inl (Fin.ext z.symm))
  have rb : i < b := by
    change i.val < 3 * d + L - 1; apply lt_of_le_of_ne (by have := i.isLt; omega)
    intro z; exact e (Or.inr (Fin.ext z))
  have left : d + 1 ≤ beforeCap w i := ha ▸ (le_sup (f := w) (mem_filter.mpr ⟨mem_univ a, la⟩))
  have right : d + 1 ≤ afterCap w i := hb ▸ (le_sup (f := w) (mem_filter.mpr ⟨mem_univ b, rb⟩))
  change _ ≤ ((min (beforeCap w i) (afterCap w i) - w i : ℕ) : ℤ); omega

private lemma parity_sum (L : ℕ) : ∑ j ∈ range L, ((j % 2 : ℕ) : ℤ) = (L / 2 : ℕ) := by
  induction L with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; omega

private lemma ridge_score (d L : ℕ) (hd : 0 < d) (hL : 0 < L) :
    (d : ℤ) * (d - 1) + (L : ℤ) * d - (L / 2 : ℕ) ≤
      (wordCapacity (fun j : Fin (3 * d + L) => ridge d L j.val) : ℤ) := by
  have h := sum_le_sum (s := (univ : Finset (Fin (3 * d + L))))
    (fun i _ => ridge_credit d L hd hL i)
  change _ ≤ ∑ i : Fin (3 * d + L), (depth _ i : ℤ) at h
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (credit d L)] at h
  change _ ≤ (wordCapacity _ : ℤ) at h
  refine le_trans (le_of_eq ?_) h
  have h₁ {k : ℕ} (hk : k < d) : credit d L k = 0 := by simp [credit, hk]
  have h₂ {k : ℕ} (hk : k < d) : credit d L (d + k) = (k : ℤ) := by
    unfold credit ridge; split_ifs <;> omega
  have h₃ {k : ℕ} (hk : k < L) : credit d L (2 * d + k) = (d : ℤ) - (k % 2 : ℕ) := by
    unfold credit ridge; split_ifs <;> omega
  have h₄ {k : ℕ} (hk : k < d) : credit d L (2 * d + L + k) = (d : ℤ) - 1 - k := by
    unfold credit ridge; split_ifs <;> omega
  rw [show 3 * d + L = (2 * d + L) + d by omega, sum_range_add, sum_range_add _ (2 * d) L,
    show 2 * d = d + d by omega, sum_range_add _ d d]
  simp only [← two_mul d, sum_congr rfl (fun i (hi : i ∈ range d) => h₁ (mem_range.mp hi)),
    sum_congr rfl (fun i (hi : i ∈ range d) => h₂ (mem_range.mp hi)),
    sum_congr rfl (fun i (hi : i ∈ range L) => h₃ (mem_range.mp hi)),
    sum_congr rfl (fun i (hi : i ∈ range d) => h₄ (mem_range.mp hi)), sum_const_zero,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, parity_sum]
  ring

-- The maximizing depth can be chosen to be 2m, 2m + 1 or 2m + 2. The remaining
-- length after the three ramps is exactly the length of the alternating floor.
private lemma attained {m p : ℕ} (hp : p ≤ 7) (h : ¬(m = 0 ∧ p ≤ 3)) :
    ∃ w ∈ restrictedSmoothWords (8 * m + p), target m p ≤ (wordCapacity w : ℤ) := by
  let s := if p ≤ 1 then 0 else if p ≤ 6 then 1 else 2
  let d := 2 * m + s
  let L := 8 * m + p - 3 * d
  have hd : 0 < d := by dsimp [d, s]; split_ifs <;> omega
  have hL : 0 < L := by dsimp [L, d, s]; split_ifs <;> omega
  have len : 3 * d + L = 8 * m + p := by dsimp [L, d, s]; split_ifs <;> omega
  suffices val : target m p ≤ (d : ℤ) * (d - 1) + (L : ℤ) * d - (L / 2 : ℕ) by
    rw [← len]; exact ⟨_, ridge_mem d L hd hL, val.trans (ridge_score d L hd hL)⟩
  have e : (3 : ℤ) * d + L = 8 * (m : ℤ) + p := by exact_mod_cast len
  have lengthZ : (L : ℤ) = 2 * (m : ℤ) + (p : ℤ) - 3 * (s : ℤ) := by
    dsimp only [d] at e; push_cast at e; linarith
  dsimp only [d, s] at lengthZ ⊢
  interval_cases p <;> norm_num [target] at lengthZ ⊢ <;> rw [lengthZ] <;> ring_nf <;> omega

end RestrictedBasins

open RestrictedBasins Finset in
/-- **Maximum capacity of restricted smooth words.** Let $m \ge 0$ and $0 \le p \le 7$ with
$n = 8m + p \ge 1$. The degree of the capacity distribution of the restricted smooth words of
length $n$, that is, the largest capacity of a restricted smooth word of length $n$, equals
$8m^2 + (2p - 3)m + e_p$, where $e_p = 0$ for $p \le 3$, $e_4 = 1$ and $e_p = 2^{p-5}$ for
$5 \le p \le 7$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 9 (`integers-2025-A5-thm-9`). -/
public theorem restrictedSmoothWords_capacity_natDegree (m p : ℕ) (hp : p ≤ 7)
    (hn : 1 ≤ 8 * m + p) :
    ((capacityDist (restrictedSmoothWords (8 * m + p))).natDegree : ℤ) =
      8 * (m : ℤ) ^ 2 + (2 * (p : ℤ) - 3) * m +
        if p ≤ 3 then 0 else if p = 4 then 1 else 2 ^ (p - 5) := by
  classical
  let S := restrictedSmoothWords (8 * m + p)
  have cap (w) (hw : w ∈ S) : (wordCapacity w : ℤ) ≤ target m p := by
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 8 * m + p ≠ 0)
    have U := upper hp hn'.symm
    revert hw; rw [show S = restrictedSmoothWords (8 * m + p) from rfl]; revert w
    rw [hn']; exact U
  have degree_upper : (capacityDist S).natDegree ≤ (target m p).toNat := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
    rw [capacityDist_coeff_eq_card, show S.filter (fun w => k = wordCapacity w) = ∅ by
      apply eq_empty_iff_forall_notMem.mpr; intro w hw
      obtain ⟨hw, e⟩ := mem_filter.mp hw; have := cap w hw; omega]; simp
  change ((capacityDist S).natDegree : ℤ) = target m p
  by_cases zero : m = 0 ∧ p ≤ 3
  · have z : target m p = 0 := by simp [target, zero.1, zero.2]
    omega
  obtain ⟨w, hw, lower⟩ := attained hp zero
  have eqn : (wordCapacity w : ℤ) = target m p := le_antisymm (cap w hw) lower
  have nz : (capacityDist S).coeff (wordCapacity w) ≠ 0 := by
    rw [capacityDist_coeff_eq_card, Nat.cast_ne_zero]; apply Nat.ne_of_gt
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, rfl⟩⟩
  have high := Polynomial.le_natDegree_of_ne_zero nz
  omega

end MetaMathlibExt
