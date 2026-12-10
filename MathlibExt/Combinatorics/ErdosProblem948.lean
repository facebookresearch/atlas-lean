/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

/-
The private coloring and packet construction are adapted from
`src/latest/ErdosProblems/Erdos948.lean` in `plby/lean-proofs`, revision
`8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.
The source names Lisa Price as its informal human author and lists its formal authors
in its header. It specifies no copyright holder or file-specific license.
-/

/-!
# Erdős Problem #948

We prove `Statement_refuted` using a coloring that counts separated clusters in binary
supports. A pigeonhole argument produces positive finite sums with binary support in
one cluster, and disjoint packets produce every prescribed cluster count. Passing from
an integer-valued bound to its natural part preserves the infinitely-often hypothesis.

Source: plby/lean-proofs, Erdos948.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos948.lean
Erdos Problems #948, https://www.erdosproblems.com/948.
-/

namespace MathlibExt.Combinatorics.ErdosProblem948Wanted

/-- Erdős Problem #948 (EP-948) [Erdős Problems]: existence of a bound `f`
and a number of colors `k` such that every `k`-coloring of the integers
admits a strictly increasing integer sequence `a` with `a n < f n` for
infinitely many `n` whose finite sums miss at least one color. -/
def Statement : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (f : ℕ → ℤ), ∀ (c : ℤ → Fin k),
    ∃ (a : ℕ → ℤ), StrictMono a ∧ Set.Infinite { n : ℕ | a n < f n } ∧
      ∃ (miss : Fin k), ∀ (S : Finset ℕ), S.Nonempty → c (∑ i ∈ S, a i) ≠ miss

open Nat List Finset

private def Fenv (f : ℕ → ℕ) (n : ℕ) : ℕ := max 2 ((Finset.range (n + 1)).sup f)

private def Gfun (f : ℕ → ℕ) (L : ℕ) : ℕ :=
  L + 1 + (Finset.range (L + 1)).sup (fun j => Nat.clog 2 (Fenv f (2 ^ (j + 3))))

private def clusterAux2 (G : ℕ → ℕ) : ℕ → List ℕ → ℕ × ℕ
  | bound, [] => (0, bound)
  | bound, e :: rest =>
      if bound ≤ e then
        ((clusterAux2 G (G e) rest).1 + 1, (clusterAux2 G (G e) rest).2)
      else clusterAux2 G bound rest

private def rho (G : ℕ → ℕ) (n : ℕ) : ℕ := (clusterAux2 G 0 n.bitIndices).1

private def chi (f : ℕ → ℕ) (x : ℤ) : ℕ := if 0 < x then rho (Gfun f) x.toNat - 1 else 0

private lemma Fenv_ge_self (f : ℕ → ℕ) (n : ℕ) : f n ≤ Fenv f n := by
  exact le_max_of_le_right
    (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self _)))

private lemma Fenv_mono (f : ℕ → ℕ) : Monotone (Fenv f) := by
  refine fun n m hnm => max_le_max le_rfl ?_
  exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hnm))

private lemma Gfun_mono (f : ℕ → ℕ) : Monotone (Gfun f) := by
  intro L L' hLL'
  exact Nat.add_le_add (by linarith) (Finset.sup_mono (Finset.range_mono (by linarith)))

private lemma Gfun_growth (f : ℕ → ℕ) (L : ℕ) :
    2 ^ L * Fenv f (2 ^ (L + 3)) < 2 ^ (Gfun f L) := by
  rw [Gfun]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show Fenv f (2 ^ (L + 3)) ≤
      2 ^ ((Finset.range (L + 1)).sup fun j => clog 2 (Fenv f (2 ^ (j + 3))))
      from ?_) (by positivity)) ?_
  · refine le_trans ?_ (pow_le_pow_right₀ (by decide)
      (Finset.le_sup (f := fun j => clog 2 (Fenv f (2 ^ (j + 3))))
        (Finset.mem_range.mpr (Nat.lt_succ_self L))))
    exact Nat.le_pow_clog (by decide) _
  · grind

private lemma clusterAux2_all_below (G : ℕ → ℕ) (bd : ℕ) :
    ∀ (L : List ℕ), (∀ e ∈ L, e < bd) → clusterAux2 G bd L = (0, bd) := by
  intro L h; induction L <;> simp_all +decide [clusterAux2]

private lemma clusterAux2_append (G : ℕ → ℕ) (b : ℕ) :
    ∀ (L1 L2 : List ℕ),
      clusterAux2 G b (L1 ++ L2) =
        ((clusterAux2 G b L1).1 + (clusterAux2 G (clusterAux2 G b L1).2 L2).1,
         (clusterAux2 G (clusterAux2 G b L1).2 L2).2) := by
  intros L1 L2
  induction L1 generalizing b <;> simp_all +decide [clusterAux2]
  grind

private lemma clusterAux2_block (G : ℕ → ℕ) (L : List ℕ) (v b : ℕ)
    (hhead : L.head? = some v) (hb : b ≤ v) (hlt : ∀ e ∈ L, e < G v) :
    clusterAux2 G b L = (1, G v) := by
  induction L generalizing b with
  | nil => contradiction
  | cons e L ih =>
    simp_all +decide only [List.mem_cons, or_true, implies_true, forall_const,
      head?_cons, Option.some.injEq, forall_eq_or_imp, clusterAux2, ↓reduceIte,
      Prod.mk.injEq, Nat.add_eq_right]
    exact clusterAux2_all_below G (G v) L (fun x hx => hlt.2 x hx) ▸ by norm_num

private lemma le_of_mem_bitIndices_of_dvd {m L : ℕ} (h : 2 ^ L ∣ m) :
    ∀ e ∈ m.bitIndices, L ≤ e := by
  obtain ⟨k, rfl⟩ := h
  simp only [Nat.bitIndices_two_pow_mul, List.mem_map]
  rintro e ⟨d, _, rfl⟩
  omega

private lemma lt_of_mem_bitIndices_of_lt {m k : ℕ} (h : m < 2 ^ k) :
    ∀ e ∈ m.bitIndices, e < k := by
  intro e he
  by_contra! hk
  exact (h.trans_le (Nat.pow_le_pow_right (by decide) hk)).not_ge
    (Nat.two_pow_le_of_mem_bitIndices he)

private lemma head?_eq_of_mem_of_forall_le {L : List ℕ} {v : ℕ}
    (hsorted : L.Pairwise (· ≤ ·)) (hv : v ∈ L) (hle : ∀ e ∈ L, v ≤ e) :
    L.head? = some v := by
  induction L with
  | nil => contradiction
  | cons hd tl ih =>
    simp_all +decide [List.pairwise_cons]
    grind

private lemma bitIndices_add_separated {x y : ℕ}
    (h : ∀ e ∈ x.bitIndices, ∀ d ∈ y.bitIndices, e < d) :
    (x + y).bitIndices = x.bitIndices ++ y.bitIndices := by
  have hsum : ((x.bitIndices ++ y.bitIndices).map (fun i ↦ 2 ^ i)).sum = x + y := by
    simp
  rw [← hsum]
  apply Nat.bitIndices_sum_map_two_pow
  rw [List.sortedLT_iff_pairwise, List.pairwise_append]
  exact ⟨Nat.bitIndices_sorted.pairwise, Nat.bitIndices_sorted.pairwise, h⟩

private lemma strictMono_eventually_pos (a : ℕ → ℤ) (ha : StrictMono a) :
    ∃ q0 : ℕ, ∀ i, q0 < i → 0 < a i := by
  by_contra! h
  have h_lower_bound : ∀ n, a n ≥ a 0 + n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      norm_num
      linarith [ha n.lt_succ_self]
  exact absurd (h (Int.toNat (-a 0))) (by
    rintro ⟨i, hi₁, hi₂⟩
    linarith [Int.self_le_toNat (-a 0), h_lower_bound i])

private lemma packet (f : ℕ → ℕ) (a : ℕ → ℤ) (hmono : StrictMono a)
    (hinf : {n | a n < (f n : ℤ)}.Infinite) (q : ℕ)
    (hpos : ∀ i, q < i → 0 < a i) (T : ℕ) :
    ∃ (I : Finset ℕ) (v : ℕ),
      I.Nonempty ∧ (∀ i ∈ I, q < i) ∧ 0 < (∑ i ∈ I, a i) ∧
      v ∈ ((∑ i ∈ I, a i).toNat).bitIndices ∧ T ≤ v ∧
      (∀ e ∈ ((∑ i ∈ I, a i).toNat).bitIndices, v ≤ e ∧ e < Gfun f v) := by
  obtain ⟨n, hn⟩ : ∃ n, n ∈ {n | (a n) < f n} ∧ n ≥ max 4 (2 * q + 1) ∧ n ≥ 2 ^ (T + 2) := by
    exact Exists.elim (hinf.exists_gt (max (max 4 (2 * q + 1)) (2 ^ (T + 2)))) fun n hn =>
      ⟨n, hn.1, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn.2),
        le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn.2)⟩
  set L := Nat.log 2 n - 2
  obtain ⟨r, s, hrs, h_eq⟩ : ∃ r s : Fin (2 ^ L + 1), r < s ∧
      (∑ i ∈ Finset.Ioc q (q + r.val), a i) ≡
        (∑ i ∈ Finset.Ioc q (q + s.val), a i) [ZMOD 2 ^ L] := by
    by_contra! h
    exact absurd (Finset.card_le_card (show
      Finset.image (fun r : Fin (2 ^ L + 1) =>
        (∑ i ∈ Finset.Ioc q (q + r.val), a i) % (2 ^ L)) Finset.univ ⊆
          Finset.Ico 0 (2 ^ L) from
      Finset.image_subset_iff.mpr fun r _ => Finset.mem_Ico.mpr
        ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩)) (by
      rw [Finset.card_image_of_injective _ fun r s hrs =>
        le_antisymm (not_lt.mp fun hlt => h _ _ hlt hrs.symm)
          (not_lt.mp fun hlt => h _ _ hlt hrs), Finset.card_fin]
      simp +arith +decide)
  set I := Finset.Ioc (q + r.val) (q + s.val) with hI_def
  have hI_nonempty : I.Nonempty := by
    exact Finset.nonempty_Ioc.mpr (by simpa using hrs)
  have hI_pos : 0 < ∑ i ∈ I, a i := by
    exact Finset.sum_pos (fun i hi => hpos i <| by linarith [Finset.mem_Ioc.mp hi]) hI_nonempty
  have hI_div : (2 ^ L : ℤ) ∣ ∑ i ∈ I, a i := by
    convert h_eq.dvd using 1 ; ring_nf!
    exact eq_tsub_of_add_eq <| by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_right.mpr fun x hx => by aesop)]
      congr
      ext
      simp +decide
      omega
  have hI_lt : ∑ i ∈ I, a i < 2 ^ (Gfun f L) := by
    have hI_lt_f : ∀ i ∈ I, a i < Fenv f (2 ^ (L + 3)) := by
      intros i hi
      have h_i_lt_n : i < n := by
        have h_i_lt_n : 2 ^ (L + 2) ≤ n := by
          rw [Nat.sub_add_cancel (show 2 ≤ Nat.log 2 n from
            Nat.le_log_of_pow_le (by decide) (by
              linarith [Nat.le_max_left 4 (2 * q + 1), Nat.le_max_right 4 (2 * q + 1)]))]
          exact Nat.pow_log_le_self 2 (by
            linarith [Nat.le_max_left 4 (2 * q + 1), Nat.le_max_right 4 (2 * q + 1)])
        grind
      have h_a_i_lt_f_n : a i < f n := by
        exact lt_of_le_of_lt (hmono.monotone h_i_lt_n.le) hn.1
      have h_f_n_le_Fenv : f n ≤ Fenv f n := by
        exact Fenv_ge_self f n
      have h_Fenv_le_Fenv_2L3 : Fenv f n ≤ Fenv f (2 ^ (L + 3)) := by
        refine Fenv_mono f ?_
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        exact this.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      linarith [h_a_i_lt_f_n, h_f_n_le_Fenv, h_Fenv_le_Fenv_2L3]
    have hI_card : I.card ≤ 2 ^ L := by
      simp +zetaDelta at *
      linarith [show (s : ℕ) ≤ 2 ^ L from Nat.le_of_lt_succ s.2,
        show (r : ℕ) ≥ 0 from Nat.zero_le _]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi =>
      show a i ≤ Fenv f (2 ^ (L + 3)) from le_of_lt (hI_lt_f i hi)) ?_
    norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI_card) (Nat.cast_nonneg _)) (by
        norm_cast
        linarith [Gfun_growth f L])
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (∑ i ∈ I, a i).toNat.bitIndices ∧
      ∀ e ∈ (∑ i ∈ I, a i).toNat.bitIndices, v ≤ e := by
    have h_bitIndices_nonempty : (∑ i ∈ I, a i).toNat.bitIndices ≠ [] := by
      intro h
      have h_bitIndices_nonempty : ∀ {m : ℕ}, 0 < m → m.bitIndices ≠ [] := by
        intro m hm hnil
        have hsum := Nat.sum_map_two_pow_bitIndices m
        rw [hnil] at hsum
        simp only [List.map_nil, List.sum_nil] at hsum
        exact (Nat.ne_of_gt hm) hsum.symm
      exact h_bitIndices_nonempty (by linarith [Int.toNat_of_nonneg hI_pos.le]) h
    exact ⟨Nat.find <| List.length_pos_iff_exists_mem.mp <|
      List.length_pos_iff.mpr h_bitIndices_nonempty,
      Nat.find_spec <| List.length_pos_iff_exists_mem.mp <|
        List.length_pos_iff.mpr h_bitIndices_nonempty, fun e he => Nat.find_min' _ he⟩
  refine ⟨I, v, hI_nonempty, ?_, hI_pos, hv.1, ?_, ?_⟩
  · exact fun i hi => by linarith [Finset.mem_Ioc.mp hi]
  · have hL_le_v : L ≤ v := by
      apply le_of_mem_bitIndices_of_dvd
      any_goals exact hv.1
      simpa [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hI_pos.le] using hI_div
    refine le_trans ?_ hL_le_v
    refine Nat.le_sub_of_add_le ?_
    exact Nat.le_log_of_pow_le (by decide) hn.2.2
  · have hGfun_ge : Gfun f v ≥ Gfun f L := by
      apply Gfun_mono
      apply le_of_mem_bitIndices_of_dvd
      any_goals exact hv.1
      simpa [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hI_pos.le] using hI_div
    have h_bitIndices_lt : ∀ e ∈ (∑ i ∈ I, a i).toNat.bitIndices, e < Gfun f L := by
      apply lt_of_mem_bitIndices_of_lt
      linarith [Int.toNat_of_nonneg hI_pos.le]
    exact fun e he => ⟨ hv.2 e he, lt_of_lt_of_le (h_bitIndices_lt e he) hGfun_ge ⟩

private lemma packet_chain (f : ℕ → ℕ) (a : ℕ → ℤ) (hmono : StrictMono a)
    (hinf : {n | a n < (f n : ℤ)}.Infinite) (q0 : ℕ)
    (hpos : ∀ i, q0 < i → 0 < a i) :
    ∀ t : ℕ, ∃ (I : Finset ℕ) (B : ℕ),
      I.Nonempty ∧ (∀ i ∈ I, q0 < i) ∧ 0 < (∑ i ∈ I, a i) ∧
      clusterAux2 (Gfun f) 0 ((∑ i ∈ I, a i).toNat).bitIndices = (t + 1, B) ∧
      (∀ e ∈ ((∑ i ∈ I, a i).toNat).bitIndices, e < B) := by
  intro t
  induction t generalizing q0 with
  | zero =>
    obtain ⟨I, v, hI_nonempty, hI_pos, hv_mem, hv_bound⟩ :
        ∃ I : Finset ℕ, ∃ v : ℕ, I.Nonempty ∧ (∀ i ∈ I, q0 < i) ∧
          0 < (∑ i ∈ I, a i) ∧ v ∈ ((∑ i ∈ I, a i).toNat).bitIndices ∧ 0 ≤ v ∧
          ∀ e ∈ ((∑ i ∈ I, a i).toNat).bitIndices, v ≤ e ∧ e < Gfun f v := by
      exact packet f a hmono hinf q0 hpos 0
    refine ⟨I, Gfun f v, hI_nonempty, hI_pos, hv_mem, ?_, ?_⟩
    · convert clusterAux2_block (Gfun f) _ _ _ _ _ _ using 1
      · apply head?_eq_of_mem_of_forall_le
        · have h_sorted : ∀ n : ℕ, List.Pairwise (· ≤ ·) n.bitIndices := by
            intro n
            exact List.Pairwise.imp (fun h => le_of_lt h) Nat.bitIndices_sorted.pairwise
          exact h_sorted _
        · exact hv_bound.1
        · exact fun e he => hv_bound.2.2 e he |>.1
      · linarith
      · exact fun e he => hv_bound.2.2 e he |>.2
    · exact fun e he => hv_bound.2.2 e he |>.2
  | succ t ih =>
    obtain ⟨ I, B, hI₁, hI₂, hI₃, hI₄, hI₅ ⟩ := ih q0 hpos
    obtain ⟨J, w, hJ₁, hJ₂, hJ₃, hw_mem, hw_bound, hybits⟩ :
        ∃ J : Finset ℕ, ∃ w : ℕ, J.Nonempty ∧ (∀ j ∈ J, I.max' hI₁ < j) ∧
          0 < (∑ j ∈ J, a j) ∧ w ∈ ((∑ j ∈ J, a j).toNat).bitIndices ∧ B ≤ w ∧
          (∀ e ∈ ((∑ j ∈ J, a j).toNat).bitIndices, w ≤ e ∧ e < Gfun f w) := by
      apply packet f a hmono hinf (I.max' hI₁) (fun i hi => hpos i (by
        exact lt_of_le_of_lt (Finset.le_max' _ _ hI₁.choose_spec |>
          le_trans (le_of_lt (hI₂ _ hI₁.choose_spec))) hi)) B
    refine ⟨I ∪ J, Gfun f w, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨ _, Finset.mem_union_left _ (hI₁.choose_spec) ⟩
    · exact fun i hi => by
        cases Finset.mem_union.mp hi
        · exact hI₂ i ‹_›
        · exact lt_trans (hI₂ _ (Finset.max'_mem _ hI₁)) (hJ₂ _ ‹_›)
    · rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hxI hxJ => by
        linarith [Finset.le_max' I x hxI, hJ₂ x hxJ])]
      linarith
    · have h_bitIndices_union : (∑ i ∈ I ∪ J, a i).toNat.bitIndices =
          (∑ i ∈ I, a i).toNat.bitIndices ++ (∑ j ∈ J, a j).toNat.bitIndices := by
        convert bitIndices_add_separated _
        · rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hxI hxJ => by
            linarith [Finset.le_max' I x hxI, hJ₂ x hxJ])]
          grind
        · grind
      rw [h_bitIndices_union, clusterAux2_append]
      rw [hI₄, clusterAux2_block]
      · apply head?_eq_of_mem_of_forall_le
        · have h_bitIndices_sorted : ∀ n : ℕ, List.Pairwise (· < ·) n.bitIndices := by
            intro n
            exact Nat.bitIndices_sorted.pairwise
          exact List.Pairwise.imp_of_mem (fun x y h => le_of_lt h) (h_bitIndices_sorted _)
        · assumption
        · exact fun e he => hybits e he |>.1
      · linarith
      · exact fun e he => hybits e he |>.2
    · have hS_toNat : (∑ i ∈ I ∪ J, a i).toNat =
          (∑ i ∈ I, a i).toNat + (∑ j ∈ J, a j).toNat := by
        rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hxI hxJ => by
          linarith [Finset.le_max' I x hxI, hJ₂ x hxJ])]
        grind
      rw [hS_toNat, bitIndices_add_separated]; all_goals grind

private theorem countable (f : ℕ → ℕ) :
    ∃ χ : ℤ → ℕ, ∀ a : ℕ → ℤ, StrictMono a →
      {n | a n < (f n : ℤ)}.Infinite →
      ∀ c : ℕ, ∃ I : Finset ℕ, I.Nonempty ∧ χ (∑ i ∈ I, a i) = c := by
  use chi f
  intro a hmono hinf c
  obtain ⟨q0, hpos⟩ := strictMono_eventually_pos a hmono
  obtain ⟨I, hI⟩ := packet_chain f a hmono hinf q0 hpos c
  use I
  simp only [chi]
  unfold rho; aesop

private theorem finite (f : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ c : ℤ → Fin k, ∀ a : ℕ → ℤ, StrictMono a →
      {n | a n < (f n : ℤ)}.Infinite →
      ∀ col : Fin k, ∃ I : Finset ℕ, I.Nonempty ∧ c (∑ i ∈ I, a i) = col := by
  obtain ⟨χ, hχ⟩ := countable f
  refine ⟨fun x ↦ ⟨χ x % k, Nat.mod_lt _ hk⟩, ?_⟩
  intro a ha hinf col
  obtain ⟨I, hI, hcol⟩ := hχ a ha hinf col.1
  refine ⟨I, hI, Fin.ext ?_⟩
  change χ (∑ i ∈ I, a i) % k = col.1
  rw [hcol, Nat.mod_eq_of_lt col.isLt]

/--
Claimed not to hold (unrefereed): Negative answer, machine-checked. The pinned Lean file proves theorem `finite`:
for every f : N -> N and k>0 there is a colouring c : Z -> Fin k such that every strictly
increasing a : N -> Z with a n < f n infinitely often hits every colour as a sum over a NONEMPTY
finite index set. Our Statement allows f : N -> Z. Given f, put f' = toNat o f; then a n < f n
implies a n < f' n, so the infinitely-often set only grows, and `finite f' k` refutes Statement
for that k and f. Our 'miss' quantifies over nonempty S only, exactly what `finite` supplies.
The file has no sorry; its axioms were not re-run locally. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: plby/lean-proofs
Erdos948.lean at 8822f7d: theorems countable (L790), finite (L856), not_erdos_948 (L971),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos948.lean;
Erdos Problems #948, https://www.erdosproblems.com/948. Moved from
`OpenConjectures/Combinatorics/ErdosProblem948`.
-/
public theorem Statement_refuted : ¬ Statement := by
  rintro ⟨k, hk, f, hf⟩
  obtain ⟨c, hc⟩ := finite (fun n ↦ (f n).toNat) k hk
  obtain ⟨a, ha, hinf, miss, hmiss⟩ := hf c
  have hinf' : {n | a n < ((f n).toNat : ℤ)}.Infinite :=
    hinf.mono (fun n hn ↦ lt_of_lt_of_le hn (Int.self_le_toNat (f n)))
  obtain ⟨S, hS, hhit⟩ := hc a ha hinf' miss
  exact hmiss S hS hhit

end MathlibExt.Combinatorics.ErdosProblem948Wanted
