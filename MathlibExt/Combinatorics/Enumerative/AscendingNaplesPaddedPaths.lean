/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord
public import Mathlib.Data.Fintype.Pi
import all MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
import all MathlibExt.Combinatorics.Enumerative.DescendingNaplesDyckPath
import all MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord

/-! # Ascending Naples preferences as padded Dyck paths with bounded recovery time -/

namespace MetaMathlibExt

open DyckStep descendingNaplesCount_eq_card_kDyckPath

/-- **Number of ascending $k$-Naples parking functions.** For natural numbers $n$ and $k$,
$I_{n,k}$ is the number of $k$-Naples parking functions $(a_1, \dots, a_n)$ of length $n$ that
are weakly increasing, that is, $a_1 \le a_2 \le \dots \le a_n$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, [Section 4, p. 12](https://math.colgate.edu/~integers/y44/y44.pdf#page=12). -/
@[expose] public def ascendingNaplesCount (n k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun α =>
    (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction k α).card

private abbrev Recovery {n : ℕ} (p : Fin (2 * n) → Bool) (k : ℕ) : Prop :=
  ∀ i < 2 * n, latticeHeight p (i + 1) < 0 →
    ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * n ∧ 0 < latticeHeight p j

private def DownTest (n k : ℕ) (l : List DyckStep) : Prop :=
  ∀ i, i + (k + 1) < 2 * (n + k) → l[i]? = some D → dyckStepHeight l (i + 1) < k →
    ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * (n + k) ∧ (k : ℤ) < dyckStepHeight l j

private lemma height_next {d : ℕ} (p : Fin d → Bool) (i : Fin d) :
    latticeHeight p (i.val + 1) = latticeHeight p i + (if p i then 1 else -1) := by
  classical
  unfold latticeHeight
  have hsum := Finset.sum_ite_eq' (Finset.univ : Finset (Fin d)) i
    (fun a ↦ (if p a then 1 else -1 : ℤ))
  simp only [Finset.mem_univ, ite_true] at hsum
  rw [← hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases e : j = i
  · simp [e]
  · have hn : j.val ≠ i.val := fun h ↦ e (Fin.ext h)
    by_cases h : j.val < i.val <;> simp [e, h, show (j.val < i.val + 1) ↔ j.val < i.val by omega]

private lemma height_middle {n k : ℕ} (p : Fin (2 * n) → Bool) {i : ℕ} (hi : i ≤ 2 * n) :
    dyckStepHeight (pad k (steps p)) (k + i) = (k : ℤ) + latticeHeight p i := by
  rw [dyckStepHeight_take_pad, length_steps, dyckStepHeight_steps, Nat.add_sub_cancel_left,
    Nat.sub_eq_zero_of_le hi, Nat.zero_min, Nat.cast_zero, sub_zero, Nat.min_eq_right (by omega)]

private lemma down_middle {n k : ℕ} (p : Fin (2 * n) → Bool) (i : Fin (2 * n)) :
    (pad k (steps p))[k + i.val]? = some D ↔ p i = false := by
  rw [pad, List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa only [length_steps] using i.isLt)]
  simp only [steps, List.getElem?_ofFn, dite_eq_left i.isLt, Option.some.injEq]
  cases e : p i <;> decide

private lemma recover_iff_pad {n k : ℕ} {p : Fin (2 * n) → Bool} (hp : IsKDyckPath n k p) :
    Recovery p k ↔ DownTest n k (pad k (steps p)) := by
  constructor
  · intro h i hi hd hneg
    have hk : k ≤ i := by
      by_contra! e
      rw [pad, List.getElem?_append_left (by simpa using e), List.getElem?_replicate] at hd
      simp [e] at hd
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    have ht : t + 1 ≤ 2 * n := by omega
    rw [Nat.add_assoc, height_middle p ht] at hneg
    obtain ⟨j, hj, htime, hend, hpos⟩ := h t (by omega) (by omega)
    exact ⟨k + j, by omega, by omega, by omega, by rw [height_middle p hend]; omega⟩
  · intro h
    have down (i : Fin (2 * n)) (hd : p i = false) (hneg : latticeHeight p (i.val + 1) < 0) :
        ∃ j, i.val + 1 < j ∧ j ≤ i.val + 1 + 2 * k ∧ j ≤ 2 * n ∧ 0 < latticeHeight p j := by
      have hi := i.isLt
      have hlast : i.val + 1 ≠ 2 * n := by intro e; rw [e, hp.1] at hneg; omega
      obtain ⟨j, hj, htime, hend, hpos⟩ := h (k + i.val) (by omega) ((down_middle p i).mpr hd)
        (by rw [Nat.add_assoc, height_middle p (by omega)]; omega)
      have hjk : k ≤ j := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have ht : t ≤ 2 * n := by
        by_contra! hlate
        rw [dyckStepHeight_take_pad, Nat.add_sub_cancel_left,
          dyckStepHeight_steps_eq_zero_of_le hp.1 hlate.le] at hpos
        omega
      rw [height_middle p ht] at hpos
      exact ⟨t, by omega, by omega, ht, by omega⟩
    intro i
    induction i with
    | zero =>
      intro hi hneg
      have hs := height_next p (⟨0, hi⟩ : Fin (2 * n))
      have hz : latticeHeight p 0 = 0 := by simp [latticeHeight]
      change latticeHeight p 1 = latticeHeight p 0 + _ at hs
      have hd : p ⟨0, hi⟩ = false := by cases e : p ⟨0, hi⟩ <;> simp_all
      exact down ⟨0, hi⟩ hd hneg
    | succ i ih =>
      intro hi hneg
      cases hd : p ⟨i + 1, hi⟩ with
      | false => exact down ⟨i + 1, hi⟩ hd hneg
      | true =>
        have hs := height_next p (⟨i + 1, hi⟩ : Fin (2 * n))
        change latticeHeight p (i + 1 + 1) = latticeHeight p (i + 1) + _ at hs
        rw [hd] at hs; simp only [ite_true] at hs
        obtain ⟨j, hj, htime, hend, hpos⟩ := ih (by omega) (by omega)
        refine ⟨j, ?_, by omega, hend, hpos⟩
        by_contra! hle
        have eqn : j = i + 1 + 1 := by omega
        rw [eqn] at hpos; omega

-- Reversing the preferences gives the weakly decreasing sequence used by the
-- existing path encoder. The parking condition bounds its displacement at every index.
private lemma reversed_good {n k : ℕ} {α : Fin n → ℕ} (hm : Monotone α)
    (hp : IsNaplesParkingFunction k α) : Good k (fun i ↦ α i.rev) := by
  refine ⟨fun i ↦ hp.1 i.rev, fun i j hij ↦ hm (Fin.rev_le_rev.mpr hij), ?_⟩
  intro i
  obtain ⟨t, ht, htg, hprev⟩ := previousGoodIndex α i.rev.val
  obtain ⟨u, hu, hug, hnext⟩ := nextGoodIndex i.rev.isLt (fun j ↦ (hp.1 j).2)
  have gaps := (isNaplesParkingFunction_iff_shortGoodGaps hp.1 hm).mp hp
  have htu := gaps t u htg hug (by omega) (fun x hx hx' ↦ by
    by_cases e : x ≤ i.rev.val
    · exact hprev x hx e
    · exact hnext x (by omega) hx')
  rcases hug with h | ⟨j, hj, hj'⟩
  · omega
  · have hle : i.rev ≤ j := by change i.rev.val ≤ j.val; omega
    have := hm hle
    simp only [Fin.val_rev] at ht hu
    omega

private lemma path_encode_rev {n k : ℕ} {α : Fin n → ℕ} (h : Good k α) :
    preferencePath (fun i ↦ α i.rev) = word (encode h) := by
  funext j; apply Bool.eq_iff_iff.mpr
  rw [preferencePath_true_iff (fun i ↦ h.valid i.rev)
    (fun i j hij ↦ h.anti (Fin.rev_le_rev.mpr hij))]
  simp only [word, decide_eq_true_eq]; constructor <;> rintro ⟨i, hi⟩
  · exact ⟨i, Fin.ext hi⟩
  · exact ⟨i, congrArg Fin.val hi⟩

private abbrev Asc (n k : ℕ) := {α : Fin n → ℕ // Monotone α ∧ IsNaplesParkingFunction k α}
private abbrev Walk (n k : ℕ) := {p : Fin (2 * n) → Bool // IsKDyckPath n k p ∧ Recovery p k}

private theorem valid_path {n k : ℕ} (a : Asc n k) : IsKDyckPath n k (preferencePath a.val) := by
  have hg := reversed_good a.property.1 a.property.2
  simpa only [Fin.rev_rev, ← path_encode_rev hg] using word_encode hg

private noncomputable def ascToWalk {n k : ℕ} (a : Asc n k) : Walk n k :=
  ⟨preferencePath a.val, valid_path a,
    (isNaplesParkingFunction_iff_of_monotone a.property.2.1 a.property.1).mp a.property.2⟩

private noncomputable def ascEquivWalk {n k : ℕ} (hn : 1 ≤ n) : Asc n k ≃ Walk n k := by
  apply Equiv.ofBijective ascToWalk
  constructor
  · intro a b eqn
    have ha := reversed_good a.property.1 a.property.2
    have hb := reversed_good b.property.1 b.property.2
    have e : word (encode ha) = word (encode hb) := by
      simpa only [← path_encode_rev, Fin.rev_rev, ascToWalk] using congrArg Subtype.val eqn
    have hr := eq_of_word_encode_eq e
    exact Subtype.ext (funext fun i ↦ by simpa using congrFun hr i.rev)
  · rintro ⟨p, hp, hr⟩
    obtain ⟨e, he, eqn⟩ := exists_encode hn hp
    let α := fun i : Fin n ↦ decode e i.rev
    have path : preferencePath α = p := (path_encode_rev he).trans eqn
    have hm : Monotone α := fun i j hij ↦ he.anti (Fin.rev_le_rev.mpr hij)
    have ha : IsNaplesParkingFunction k α :=
      (isNaplesParkingFunction_iff_of_monotone (fun i ↦ he.valid i.rev) hm).mpr (path ▸ hr)
    exact ⟨⟨α, hm, ha⟩, Subtype.ext path⟩

private abbrev Eligible (n k : ℕ) :=
  {w : {w : DyckWord // w.semilength = n + k} // List.replicate k U <+: w.1.toList ∧
    List.replicate (k + 1) D <:+ w.1.toList ∧ DownTest n k w.1.toList}

private noncomputable def walkEquivEligible {n k : ℕ} (hn : 1 ≤ n) : Walk n k ≃ Eligible n k := by
  unfold Walk Eligible
  simp only [← and_assoc]
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (((paddedPathEquiv hn).subtypeEquiv (fun p ↦ recover_iff_pad p.2)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _))

open Classical in
/-- **Ascending $k$-Naples parking functions and Dyck paths.** For all natural numbers $n \ge 1$
and $k$, the number of weakly increasing $k$-Naples parking functions of length $n$ equals the
number of Dyck paths of semilength $n + k$ (that is, with $2(n + k)$ steps) whose first $k$ steps
are Up, whose last $k + 1$ steps are Down, and which satisfy the following condition. Writing
$h_j$ for the height after the first $j$ steps, whenever the $m$-th step is a Down step that is
not among the last $k + 1$ steps and $h_m < k$, there is a $j$ with $m < j \le m + 2k$ and
$j \le 2(n + k)$ such that $h_j > k$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, [Corollary 3, p. 12](https://math.colgate.edu/~integers/y44/y44.pdf#page=12),
for the bijection under the $k \ge 1$ convention ([Remark 1, p. 3](https://math.colgate.edu/~integers/y44/y44.pdf#page=3)).
[Theorem 2, p. 9](https://math.colgate.edu/~integers/y44/y44.pdf#page=9) gives strict recovery;
[Proposition 3, p. 11](https://math.colgate.edu/~integers/y44/y44.pdf#page=11) gives the padding.
The statement here includes $k=0$, the classical case noted in
[Remark 7, p. 13](https://math.colgate.edu/~integers/y44/y44.pdf#page=13). -/
public theorem ascendingNaplesCount_eq_card_dyckPath {n k : ℕ} (hn : 1 ≤ n) :
    ascendingNaplesCount n k = (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n + k} =>
      List.replicate k DyckStep.U <+: p.1.toList ∧
        List.replicate (k + 1) DyckStep.D <:+ p.1.toList ∧
        ∀ i, i + (k + 1) < 2 * (n + k) → p.1.toList[i]? = some DyckStep.D →
          dyckStepHeight p.1.toList (i + 1) < k →
            ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * (n + k) ∧
              (k : ℤ) < dyckStepHeight p.1.toList j).card := by
  classical
  let s := (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 n).filter (fun α ↦
    (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction k α)
  have mem (α : Fin n → ℕ) : α ∈ s ↔ Monotone α ∧ IsNaplesParkingFunction k α := by
    simp only [s, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨fun i j hij ↦ h.2.1 i j hij, h.2.2⟩,
      fun h ↦ ⟨h.2.1, fun _ _ hij ↦ h.1 hij, h.2⟩⟩
  let : Fintype (Asc n k) := Fintype.subtype s mem
  have count : ascendingNaplesCount n k = Fintype.card (Asc n k) :=
    (Fintype.card_of_subtype s mem).symm
  rw [count, Fintype.card_congr ((ascEquivWalk hn).trans (walkEquivEligible hn))]
  apply Fintype.card_of_subtype; simp [DownTest]

end MetaMathlibExt
