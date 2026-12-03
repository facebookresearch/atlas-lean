/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Rankings with no mutual first choices

Consider `m` men and `m` women, each ranking all `n` people on the other side, together with an
injective map `ι` from `Fin m` to `Fin n` naming which person the `a`-th man and the `a`-th woman
stand for in the other side's rankings. We count the families of rankings in which no man `a` and
woman `b` rank `ι b` and `ι a` first, respectively.

A ranking is a permutation of `Fin n`, and exactly `(n - 1)!` rankings put any given person
first, so the count reduces to pairs of first-choice functions. Those are counted by
fixing the men's choices, expanding the product over the women, and counting injections from a
set of `i` women into the men.

The theorem `MetaMathlibExt.StableMatchingSequences.outside_no_soulmates_card` is the case
`ι b = k + b` with `m = n - k`.
-/

set_option autoImplicit false

namespace MetaMathlibExt.StableMatchingSequences

open Finset Nat

private theorem card_extend {m N : ℕ} {α : Type*} [Fintype α] (a : α → Fin m) (g : α → Fin N)
    (hg : Function.Injective g) :
    (univ.filter (fun c : Fin m → Fin N => ∀ x, c (a x) = g x)).card =
      if Function.Injective a then N ^ (m - Fintype.card α) else 0 := by
  classical
  split_ifs with ha
  · let V : Fin m → Finset (Fin N) := fun y => univ.filter (fun z => ∀ x, a x = y → z = g x)
    have h1 : univ.filter (fun c : Fin m → Fin N => ∀ x, c (a x) = g x) =
        Fintype.piFinset V := by
      ext c
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, V]
      constructor
      · intro h y x hx; subst hx; exact h x
      · intro h x; exact h (a x) x rfl
    have h2 : ∀ y, (V y).card = if y ∈ univ.image a then 1 else N := by
      intro y
      by_cases hy : ∃ x, a x = y
      · obtain ⟨x0, rfl⟩ := hy
        have : V (a x0) = {g x0} := by
          ext z
          simp only [V, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h; exact h x0 rfl
          · intro hz x hx; rw [ha hx]; exact hz
        simp [this]
      · have : V y = univ := by
          ext z
          simp only [V, mem_filter, mem_univ, true_and, iff_true]
          intro x hx; exact absurd ⟨x, hx⟩ hy
        have hn : y ∉ univ.image a := by simpa using hy
        simp [this, hn]
    rw [h1, Fintype.card_piFinset]
    simp only [h2]
    rw [prod_ite, prod_const_one, prod_const, one_mul]
    have : univ.filter (fun x => x ∉ univ.image a) = (univ.image a)ᶜ := by ext; simp
    rw [this, card_compl, card_image_of_injective _ ha]
    simp
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro c _ h
    apply ha
    intro x x' hxx
    apply hg
    rw [← h x, ← h x', hxx]

private theorem sum_prod_card {m N : ℕ} (B : Finset (Fin m)) (ι : Fin m → Fin N)
    (hι : Function.Injective ι) :
    ∑ c : Fin m → Fin N, ∏ b ∈ B, (univ.filter fun x => c x = ι b).card =
      m.descFactorial B.card * N ^ (m - B.card) := by
  classical
  have h1 : ∀ c : Fin m → Fin N, ∏ b ∈ B, (univ.filter fun x => c x = ι b).card =
      (univ.filter fun a : B → Fin m => ∀ b, c (a b) = ι b).card := by
    intro c
    rw [← Finset.prod_coe_sort B, ← Fintype.card_piFinset]
    congr 1
    ext a
    simp
  rw [Finset.sum_congr rfl (fun c _ => h1 c)]
  simp only [card_filter]
  rw [sum_comm]
  have h2 : ∀ a : B → Fin m, ∑ c : Fin m → Fin N, (if ∀ b, c (a b) = ι b then 1 else 0) =
      if Function.Injective a then N ^ (m - B.card) else 0 := by
    intro a
    rw [← card_filter, card_extend a (fun b : B => ι b) (hι.comp Subtype.val_injective)]
    simp
  simp only [h2]
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq]
  simp


private theorem pairs_card (m N : ℕ) (ι : Fin m → Fin N) (hι : Function.Injective ι) :
    (Fintype.card {p : (Fin m → Fin N) × (Fin m → Fin N) //
        ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)} : ℤ) =
      ∑ i ∈ range (m + 1), (-1 : ℤ) ^ i * (m.choose i : ℤ) ^ 2 * (i ! : ℤ) *
        (N : ℤ) ^ (2 * (m - i)) := by
  classical
  -- the fibre over a fixed list `c` of the men's choices
  let r : (Fin m → Fin N) → Fin m → ℕ := fun c b => (univ.filter fun x => c x = ι b).card
  have hr : ∀ c b, r c b ≤ N := fun c b => by
    calc r c b = ((univ.filter fun x => c x = ι b).image ι).card :=
          (card_image_of_injective _ hι).symm
      _ ≤ N := by simpa using card_le_univ ((univ.filter fun x => c x = ι b).image ι)
  have hfib : ∀ c : Fin m → Fin N,
      Fintype.card {d : Fin m → Fin N // ∀ a b, ¬ (c a = ι b ∧ d b = ι a)} =
        ∏ b, (N - r c b) := by
    intro c
    let A : Fin m → Finset (Fin N) := fun b => ((univ.filter fun x => c x = ι b).image ι)ᶜ
    have h1 : univ.filter (fun d : Fin m → Fin N => ∀ a b, ¬ (c a = ι b ∧ d b = ι a)) =
        Fintype.piFinset A := by
      ext d
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A, mem_compl, mem_image]
      constructor
      · intro h b ⟨a, ha, hab⟩
        exact h a b ⟨ha, hab.symm⟩
      · intro h a b ⟨h1, h2⟩
        exact h b ⟨a, h1, h2.symm⟩
    rw [Fintype.card_subtype, h1, Fintype.card_piFinset]
    refine prod_congr rfl fun b _ => ?_
    simp only [A, card_compl, card_image_of_injective _ hι, Fintype.card_fin, r]
  have hsplit : (Fintype.card {p : (Fin m → Fin N) × (Fin m → Fin N) //
        ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)}) = ∑ c : Fin m → Fin N, ∏ b, (N - r c b) := by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (c d : Fin m → Fin N) => ∀ a b, ¬ (c a = ι b ∧ d b = ι a))), Fintype.card_sigma]
    exact sum_congr rfl fun c _ => hfib c
  rw [hsplit]
  push_cast
  have hcast : ∀ c : Fin m → Fin N, ∏ b, ((N - r c b : ℕ) : ℤ) =
      ∏ b, ((-1) * (r c b : ℤ) + (N : ℤ)) := by
    intro c
    refine prod_congr rfl fun b _ => ?_
    rw [Nat.cast_sub (hr c b)]; ring
  simp only [hcast]
  simp only [Finset.prod_add, prod_mul_distrib, prod_const]
  have hterm : ∀ t : Finset (Fin m), ∑ c : Fin m → Fin N,
      (((-1 : ℤ) ^ t.card * ∏ b ∈ t, (r c b : ℤ)) * (N : ℤ) ^ (univ \ t).card) =
        (-1 : ℤ) ^ t.card * ((m.descFactorial t.card : ℤ) * (N : ℤ) ^ (m - t.card)) *
          (N : ℤ) ^ (m - t.card) := by
    intro t
    have h := sum_prod_card t ι hι
    have h' : ∑ c : Fin m → Fin N, ∏ b ∈ t, (r c b : ℤ) =
        (m.descFactorial t.card : ℤ) * (N : ℤ) ^ (m - t.card) := by
      exact_mod_cast h
    rw [card_univ_sdiff, Fintype.card_fin, ← sum_mul, ← mul_sum, h']
  rw [sum_comm]
  simp only [hterm]
  rw [sum_powerset_apply_card
    (fun i => (-1 : ℤ) ^ i * ((m.descFactorial i : ℤ) * (N : ℤ) ^ (m - i)) * (N : ℤ) ^ (m - i))
    (x := (univ : Finset (Fin m)))]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel_left, nsmul_eq_mul,
    show 2 * j = j + j by ring, pow_add]
  push_cast
  ring


private theorem rank_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (σ.symm j : ℕ) = 0 ↔ σ 0 = j := by
  have h : (σ.symm j : ℕ) = 0 ↔ σ.symm j = 0 := by rw [Fin.ext_iff]; rfl
  rw [h, Equiv.symm_apply_eq, eq_comm]

private def firstSplit (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  Equiv.Perm.decomposeFin

private theorem firstSplit_fst {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (firstSplit n σ).1 = σ 0 := by
  have h := Equiv.Perm.decomposeFin_symm_apply_zero (firstSplit n σ).1 (firstSplit n σ).2
  change (firstSplit n).symm (firstSplit n σ) 0 = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem core (m n : ℕ) (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    (Nat.card {MW : (Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n)) //
        ∀ a b : Fin m, ¬ (((MW.1 a).symm (ι b) : ℕ) = 0 ∧ ((MW.2 b).symm (ι a) : ℕ) = 0)} : ℤ) =
      ∑ i ∈ range (m + 1),
        (-1 : ℤ) ^ i * (m.choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
          (n ! : ℤ) ^ (2 * (m - i)) := by
  cases n with
  | zero =>
    have hm : m = 0 := by
      cases m with
      | zero => rfl
      | succ m => exact (ι 0).elim0
    subst hm
    simp
  | succ n =>
    let E : (Fin m → Equiv.Perm (Fin (n + 1))) ≃
        (Fin m → Fin (n + 1)) × (Fin m → Equiv.Perm (Fin n)) :=
      (Equiv.piCongrRight fun _ => firstSplit n).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ (M : Fin m → Equiv.Perm (Fin (n + 1))) a, (E M).1 a = M a 0 := fun M a =>
      firstSplit_fst (M a)
    let F := (Equiv.prodCongr E E).trans (Equiv.prodProdProdComm _ _ _ _)
    let Q : ((Fin m → Fin (n + 1)) × (Fin m → Fin (n + 1))) → Prop :=
      fun p => ∀ a b, ¬ (p.1 a = ι b ∧ p.2 b = ι a)
    have hF : ∀ x, (∀ a b : Fin m, ¬ (((x.1 a).symm (ι b) : ℕ) = 0 ∧
        ((x.2 b).symm (ι a) : ℕ) = 0)) ↔ Q (F x).1 := by
      intro x
      simp only [Q, F, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply,
        Prod.map, hE, rank_zero_iff]
    let e1 : {x : (Fin m → Equiv.Perm (Fin (n + 1))) × (Fin m → Equiv.Perm (Fin (n + 1))) //
        ∀ a b : Fin m, ¬ (((x.1 a).symm (ι b) : ℕ) = 0 ∧ ((x.2 b).symm (ι a) : ℕ) = 0)} ≃
        {p // Q p} × ((Fin m → Equiv.Perm (Fin n)) × (Fin m → Equiv.Perm (Fin n))) :=
      (Equiv.subtypeEquivRight hF).trans
        ((F.subtypeEquiv (q := fun y => Q y.1) (fun _ => Iff.rfl)).trans
          Equiv.prodSubtypeFstEquivSubtypeProd)
    rw [Nat.card_congr e1, Nat.card_prod, Nat.card_eq_fintype_card (α := {p // Q p}), Nat.card_prod,
      Nat.card_fun, Nat.card_perm]
    have hp := pairs_card m (n + 1) ι hι
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hp ⊢
    push_cast
    rw [hp, Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have him : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le him
    rw [show m - i = j by omega, show m = i + j from hj]
    have h1 : ((n + 1)! : ℤ) = (n + 1) * (n ! : ℤ) := by rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, mul_pow]
    push_cast
    ring


/-- **Outsiders without soulmate pairs.** Let $n$ and $k$ be natural numbers, where $n - k$ is
read as $0$ when $k > n$. Consider the $n - k$ men $k, \dots, n - 1$ and the $n - k$ women
$k, \dots, n - 1$ among $n$ men and $n$ women numbered from $0$, where each of these men ranks all
$n$ women and each of these women ranks all $n$ men. The number of ways to choose these rankings
so that no man and woman among them each rank the other first is
$$\sum_{i=0}^{n-k} (-1)^i \binom{n-k}{i}^2 ((n-1)!)^{2i}\, i!\, (n!)^{2(n-k-i)}.$$

This number is the paper's $S(k, n)$: the preferences of the remaining $k$ men and $k$ women are
ignored.

Source: Borodin et al., *Sequences of the Stable Matching Problem*, Journal of
Integer Sequences 27 (2024), Article 24.2.2, Lemma 4
(`jis-2024-24.2.2-lem-4`). -/
public theorem outside_no_soulmates_card (n k : ℕ) :
    (Nat.card {MW : (Fin (n - k) → Equiv.Perm (Fin n)) × (Fin (n - k) → Equiv.Perm (Fin n)) //
        ∀ a b : Fin (n - k),
          ¬ (((MW.1 a).symm ⟨k + b.val, by have := b.isLt; omega⟩ : ℕ) = 0 ∧
            ((MW.2 b).symm ⟨k + a.val, by have := a.isLt; omega⟩ : ℕ) = 0)} : ℤ) =
      ∑ i ∈ range (n - k + 1),
        (-1 : ℤ) ^ i * ((n - k).choose i : ℤ) ^ 2 * ((n - 1)! : ℤ) ^ (2 * i) * (i ! : ℤ) *
          (n ! : ℤ) ^ (2 * n - 2 * k - 2 * i) := by
  have h := core (n - k) n (fun b => ⟨k + b.val, by have := b.isLt; omega⟩)
    (fun a b hab => Fin.ext (by have := congrArg Fin.val hab; simp at this; omega))
  refine h.trans (sum_congr rfl fun i hi => ?_)
  have : 2 * n - 2 * k - 2 * i = 2 * (n - k - i) := by omega
  rw [this]

end MetaMathlibExt.StableMatchingSequences
