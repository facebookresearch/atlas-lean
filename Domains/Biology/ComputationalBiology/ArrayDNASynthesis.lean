/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Stream.Init
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.IntervalCases

/-!
# Reference strands for array DNA synthesis

In array-based DNA synthesis all strands of a batch grow in parallel along a common *reference
strand* `R` over the bases `A, C, G, T`: at each step the next base of `R` is appended to a chosen
subset of the strands, so a strand `S` can be printed with the first `m` bases of `R` exactly when
it is a subsequence of them. The cost `synthesisCost R S` of a strand is the length of the shortest
prefix of `R` that contains `S` as a subsequence, `sInf {m | S <+ R.take m}`, which is `0` when no
prefix does. A strand has no homopolymers when no two consecutive bases are equal.

The references here are `acgt`, the period `A, C, G, T` repeated indefinitely (`Stream'.cycle`),
written `(ACGT)*`, and its reverse `tgca`, written `(TGCA)*`. Every strand is a subsequence of a
prefix of each (`exists_sublist_take_acgt`, `exists_sublist_take_tgca`). A cost is that of the
greedy earliest embedding (`synthesisCost_cons`): if the first `a` of `R` is its base number
`t + 1` and `S` is a subsequence of a prefix of the rest `R.drop (t + 1)`, then `a :: S` costs
`t + 1` plus the cost of `S` under that rest.

* `synthesisCost_acgt_add_synthesisCost_tgca`: for every `n ≥ 1` and every strand `S` of `n`
  bases without homopolymers, the costs of `S` under `(ACGT)*` and `(TGCA)*` add to `4 * n + 1`,
  so the cheaper of the two costs at most `2 * n`; the base complement `A ↔ T`, `C ↔ G`, applied
  to each base, is a bijection of the strands of `n` bases, and the costs under `(ACGT)*` of such
  a strand `S` and of its complement add to `4 * n + 1` as well.

The proof is the source's. After a base `b`, a next base `a ≠ b` waits for its forward cyclic
distance from `b`, which is `1`, `2` or `3`, in the period `ACGT` under `(ACGT)*`, and in the
period `TGCA` under `(TGCA)*`; reversing the period turns a distance `k` into `4 - k`, so each
base after the first costs `4` under the two references together. The first base costs its places
in the two periods, which add to `5`. The complement maps `(ACGT)*` to `(TGCA)*` base by base
(`tgca_eq_map_complement`), and complementing a strand and its reference together leaves its cost
unchanged (`synthesisCost_map`), which gives the complement form.

Source: K. Makarychev, M. Z. Rácz, C. Rashtchian and S. Yekhanin, "Batch Optimization for DNA
Synthesis", IEEE Transactions on Information Theory 68 (2022), 7454–7470; numbering as in
arXiv:2011.14532: Section 1.2 and Lemma 5.1. The statement of Lemma 5.1 and the opening of
Section 5.1 name the reverse reference `(TCGA)*`; the reverse of `ACGT`, as Section 1.2 has it, is
`TGCA`. The lemma's display (5.2) asks for a bijection that pairs the costs to `4n + 1` for every
strand, but its proof uses (5.1), which needs a strand without homopolymers, and no bijection does
so for every strand: for `n = 2`, `TT` costs `8` under `(ACGT)*`, so its image would cost `1`,
while a strand costs at least its length (`length_le_synthesisCost`, `exists_sublist_take_acgt`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ArrayDNASynthesis

open scoped List

-- The four DNA bases.
inductive Base where
  | A | C | G | T
  deriving DecidableEq, Repr

namespace Base

-- The base complement, `A ↔ T` and `C ↔ G`.
def complement : Base → Base
  | A => T
  | C => G
  | G => C
  | T => A

theorem complement_complement (b : Base) : b.complement.complement = b := by
  cases b <;> rfl

theorem complement_involutive : Function.Involutive complement :=
  complement_complement

-- The place of a base in the period `ACGT`, counted from `0`.
def index : Base → ℕ
  | A => 0
  | C => 1
  | G => 2
  | T => 3

theorem index_lt_four (b : Base) : b.index < 4 := by
  cases b <;> decide

theorem index_injective : Function.Injective index := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem index_complement (b : Base) : b.complement.index = 3 - b.index := by
  cases b <;> rfl

end Base

section Cost

variable {α : Type*}

-- The cost of a strand `S` under a reference strand `R`: the length of the shortest prefix of `R`
-- that contains `S` as a subsequence, or `0` if no prefix does.
noncomputable def synthesisCost (R : Stream' α) (S : List α) : ℕ :=
  sInf {m | S <+ R.take m}

theorem synthesisCost_nil (R : Stream' α) : synthesisCost R [] = 0 :=
  Nat.sInf_eq_zero.2 (Or.inl (List.nil_sublist _))

-- A cost is computed by checking one prefix and the prefix one base shorter.
theorem synthesisCost_eq_of_sublist {R : Stream' α} {S : List α} {m : ℕ}
    (h : S <+ R.take (m + 1)) (h' : ¬S <+ R.take m) : synthesisCost R S = m + 1 := by
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨_, h⟩ fun k hk => ?_)
  by_contra hlt
  exact h' (hk.trans (Stream'.take_prefix_take_left _ _ _ (by omega)).sublist)

-- A strand costs at least its length under a reference in a prefix of which it embeds.
theorem length_le_synthesisCost {R : Stream' α} {S : List α} (h : ∃ m, S <+ R.take m) :
    S.length ≤ synthesisCost R S := by
  have hmem : S <+ R.take (synthesisCost R S) := Nat.sInf_mem (s := {m | S <+ R.take m}) h
  simpa [Stream'.length_take] using hmem.length_le

-- The greedy earliest embedding: if the first `a` of `R` is at index `t`, then `a :: S` is a
-- subsequence of the first `m` bases of `R` exactly when `t < m` and `S` is a subsequence of the
-- bases after index `t` among them.
private theorem cons_sublist_take_iff {R : Stream' α} {a : α} {t : ℕ} (ht : R.get t = a)
    (hlt : ∀ i < t, R.get i ≠ a) (S : List α) (m : ℕ) :
    a :: S <+ R.take m ↔ t < m ∧ S <+ (R.drop (t + 1)).take (m - (t + 1)) := by
  induction t generalizing R m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have h0 : R.head = a := ht
      have hm : R.take (m + 1) = R.head :: R.tail.take m := rfl
      rw [hm, h0, List.cons_sublist_cons]
      simp [Stream'.tail_eq_drop]
  | succ t ih =>
    have h0 : R.head ≠ a := hlt 0 (Nat.succ_pos t)
    cases m with
    | zero => simp
    | succ m =>
      have ih' := ih (R := R.tail) (m := m) ht (fun i hi => hlt (i + 1) (by omega))
      have hm : R.take (m + 1) = R.head :: R.tail.take m := rfl
      have hd : R.tail.drop (t + 1) = R.drop (t + 1 + 1) := rfl
      rw [hm, List.sublist_cons_iff, ih', hd, Nat.add_sub_add_right]
      constructor
      · rintro (⟨htm, hS⟩ | ⟨r, hr, -⟩)
        · exact ⟨by omega, hS⟩
        · exact absurd (List.cons.inj hr).1.symm h0
      · rintro ⟨htm, hS⟩
        exact Or.inl ⟨by omega, hS⟩

-- The cost of `a :: S` is the index of the first `a` of `R`, plus one, plus the cost of `S` under
-- the rest of `R`.
theorem synthesisCost_cons {R : Stream' α} {a : α} {t : ℕ} (ht : R.get t = a)
    (hlt : ∀ i < t, R.get i ≠ a) {S : List α} (hS : ∃ m, S <+ (R.drop (t + 1)).take m) :
    synthesisCost R (a :: S) = t + 1 + synthesisCost (R.drop (t + 1)) S := by
  obtain ⟨m₀, hm₀⟩ := hS
  have key : ∀ m, a :: S <+ R.take (m + (t + 1)) ↔ S <+ (R.drop (t + 1)).take m := fun m => by
    rw [cons_sublist_take_iff ht hlt, Nat.add_sub_cancel]
    exact and_iff_right (by omega)
  have hle : t + 1 ≤ sInf {m | a :: S <+ R.take m} :=
    le_csInf ⟨m₀ + (t + 1), (key m₀).2 hm₀⟩ fun m hm =>
      ((cons_sublist_take_iff ht hlt S m).1 hm).1
  unfold synthesisCost
  rw [← Nat.sInf_add hle]
  simp only [key]
  omega

-- Renaming the bases of a strand and of its reference by the same involution leaves the cost
-- unchanged.
theorem synthesisCost_map {f : α → α} (hf : Function.Involutive f) (R : Stream' α)
    (S : List α) : synthesisCost (R.map f) S = synthesisCost R (S.map f) := by
  unfold synthesisCost
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, ← Stream'.map_take]
  constructor
  · intro h
    simpa [List.map_map, hf.comp_self] using h.map f
  · intro h
    simpa [List.map_map, hf.comp_self] using h.map f

end Cost

-- The reference strand `(ACGT)*`: the period `A, C, G, T` repeated indefinitely.
def acgt : Stream' Base :=
  Stream'.cycle [.A, .C, .G, .T] (List.cons_ne_nil _ _)

-- The reference strand `(TGCA)*`, the reverse of `(ACGT)*`.
def tgca : Stream' Base :=
  Stream'.cycle [.T, .G, .C, .A] (List.cons_ne_nil _ _)

section Cycle

variable {α : Type*}

private theorem get_cycle_add_length (l : List α) (h : l ≠ []) (i : ℕ) :
    (Stream'.cycle l h).get (i + l.length) = (Stream'.cycle l h).get i := by
  have hd : (Stream'.cycle l h).drop l.length = Stream'.cycle l h := by
    conv_lhs => rw [Stream'.cycle_eq l h]
    exact Stream'.drop_append_stream l _
  calc (Stream'.cycle l h).get (i + l.length)
      = ((Stream'.cycle l h).drop l.length).get i := by
        rw [Stream'.get_drop, Nat.add_comm]
    _ = (Stream'.cycle l h).get i := by rw [hd]

private theorem get_cycle_mod (l : List α) (h : l ≠ []) (i : ℕ) :
    (Stream'.cycle l h).get i = (Stream'.cycle l h).get (i % l.length) := by
  conv_lhs => rw [← Nat.mod_add_div i l.length]
  generalize i / l.length = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, get_cycle_add_length, ih]

end Cycle

theorem get_acgt_eq_iff (i : ℕ) (a : Base) : acgt.get i = a ↔ i % 4 = a.index := by
  have h : acgt.get i = acgt.get (i % 4) := get_cycle_mod _ _ i
  rw [h]
  have hk : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i % 4 = k at hk ⊢
  interval_cases k <;> cases a <;> decide

theorem get_tgca_eq_iff (i : ℕ) (a : Base) : tgca.get i = a ↔ i % 4 = 3 - a.index := by
  have h : tgca.get i = tgca.get (i % 4) := get_cycle_mod _ _ i
  rw [h]
  have hk : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize i % 4 = k at hk ⊢
  interval_cases k <;> cases a <;> decide

theorem tgca_eq_map_complement : tgca = acgt.map Base.complement := by
  refine Stream'.ext fun i => ?_
  rw [Stream'.get_map, get_tgca_eq_iff, Base.index_complement]
  have h := (get_acgt_eq_iff i (acgt.get i)).1 rfl
  have := (acgt.get i).index_lt_four
  omega

-- The first `a` after the first `p` bases of a reference of period `4` in which `a` sits at place
-- `pos a`, and the cost of a strand under such a reference.
section Periodic

variable {R : Stream' Base} {pos : Base → ℕ}

private theorem drop_eq_drop_of_mod (hR : ∀ i a, R.get i = a ↔ i % 4 = pos a) {p q : ℕ}
    (h : p % 4 = q % 4) : R.drop p = R.drop q := by
  refine Stream'.ext fun i => ?_
  rw [Stream'.get_drop, Stream'.get_drop]
  have h1 := (hR (q + i) (R.get (q + i))).1 rfl
  exact (hR (p + i) _).2 (by omega)

private theorem get_drop_first (hR : ∀ i a, R.get i = a ↔ i % 4 = pos a)
    (hpos : ∀ a, pos a < 4) (p : ℕ) (a : Base) :
    (R.drop p).get ((pos a + 4 - p % 4) % 4) = a := by
  rw [Stream'.get_drop, hR]
  have := hpos a
  omega

private theorem get_drop_ne_of_lt (hR : ∀ i a, R.get i = a ↔ i % 4 = pos a)
    (hpos : ∀ a, pos a < 4) (p : ℕ) (a : Base) :
    ∀ i < (pos a + 4 - p % 4) % 4, (R.drop p).get i ≠ a := by
  intro i hi h
  rw [Stream'.get_drop, hR] at h
  have := hpos a
  omega

private theorem exists_sublist_take_drop (hR : ∀ i a, R.get i = a ↔ i % 4 = pos a)
    (hpos : ∀ a, pos a < 4) : ∀ (S : List Base) (p : ℕ), ∃ m, S <+ (R.drop p).take m
  | [], _ => ⟨0, List.nil_sublist _⟩
  | a :: S, p => by
    obtain ⟨m, hm⟩ := exists_sublist_take_drop hR hpos S (p + ((pos a + 4 - p % 4) % 4 + 1))
    refine ⟨m + ((pos a + 4 - p % 4) % 4 + 1),
      (cons_sublist_take_iff (get_drop_first hR hpos p a) (get_drop_ne_of_lt hR hpos p a) S
        _).2 ⟨by omega, ?_⟩⟩
    rwa [Stream'.drop_drop, Nat.add_sub_cancel]

private theorem synthesisCost_drop_cons (hR : ∀ i a, R.get i = a ↔ i % 4 = pos a)
    (hpos : ∀ a, pos a < 4) (p : ℕ) (a : Base) (S : List Base) :
    synthesisCost (R.drop p) (a :: S) =
      (pos a + 4 - p % 4) % 4 + 1 + synthesisCost (R.drop (pos a + 1)) S := by
  have hS := exists_sublist_take_drop hR hpos S (p + ((pos a + 4 - p % 4) % 4 + 1))
  rw [← Stream'.drop_drop] at hS
  have hd : R.drop (p + ((pos a + 4 - p % 4) % 4 + 1)) = R.drop (pos a + 1) :=
    drop_eq_drop_of_mod hR (by have := hpos a; omega)
  rw [synthesisCost_cons (get_drop_first hR hpos p a) (get_drop_ne_of_lt hR hpos p a) hS,
    Stream'.drop_drop, hd]

end Periodic

theorem exists_sublist_take_acgt (S : List Base) : ∃ m, S <+ acgt.take m :=
  exists_sublist_take_drop get_acgt_eq_iff Base.index_lt_four S 0

theorem exists_sublist_take_tgca (S : List Base) : ∃ m, S <+ tgca.take m :=
  exists_sublist_take_drop (pos := fun b => 3 - b.index) get_tgca_eq_iff (fun _ => by omega) S 0

-- After the first `p` bases of `(ACGT)*`, a base `a` waits `(a.index + 4 - p % 4) % 4 + 1` bases.
theorem synthesisCost_acgt_drop_cons (p : ℕ) (a : Base) (S : List Base) :
    synthesisCost (acgt.drop p) (a :: S) =
      (a.index + 4 - p % 4) % 4 + 1 + synthesisCost (acgt.drop (a.index + 1)) S :=
  synthesisCost_drop_cons get_acgt_eq_iff Base.index_lt_four p a S

-- After the first `p` bases of `(TGCA)*`, a base `a` waits `(3 - a.index + 4 - p % 4) % 4 + 1`
-- bases.
theorem synthesisCost_tgca_drop_cons (p : ℕ) (a : Base) (S : List Base) :
    synthesisCost (tgca.drop p) (a :: S) =
      (3 - a.index + 4 - p % 4) % 4 + 1 + synthesisCost (tgca.drop (3 - a.index + 1)) S :=
  synthesisCost_drop_cons (pos := fun b => 3 - b.index) get_tgca_eq_iff (fun _ => by omega) p a S

-- Once a base `b` is printed, the rest `S` of a strand `b :: S` without homopolymers costs
-- `4 * S.length` under the rests of `(ACGT)*` and `(TGCA)*` together.
private theorem synthesisCost_drop_add_synthesisCost_drop (b : Base) (S : List Base)
    (h : (b :: S).IsChain (· ≠ ·)) :
    synthesisCost (acgt.drop (b.index + 1)) S + synthesisCost (tgca.drop (3 - b.index + 1)) S =
      4 * S.length := by
  induction S generalizing b with
  | nil => simp [synthesisCost_nil]
  | cons a S ih =>
    rw [List.isChain_cons_cons] at h
    have hne : b.index ≠ a.index := fun e => h.1 (Base.index_injective e)
    have hS := ih a h.2
    have ha := a.index_lt_four
    have hb := b.index_lt_four
    rw [synthesisCost_acgt_drop_cons, synthesisCost_tgca_drop_cons, List.length_cons]
    omega

-- The sum identity for strands given as lists.
theorem synthesisCost_acgt_add_synthesisCost_tgca_of_isChain {S : List Base} (hS : S ≠ [])
    (h : S.IsChain (· ≠ ·)) :
    synthesisCost acgt S + synthesisCost tgca S = 4 * S.length + 1 := by
  obtain ⟨a, S, rfl⟩ := List.exists_cons_of_ne_nil hS
  have h1 := synthesisCost_acgt_drop_cons 0 a S
  have h2 := synthesisCost_tgca_drop_cons 0 a S
  rw [Stream'.drop_zero] at h1 h2
  have hrest := synthesisCost_drop_add_synthesisCost_drop a S h
  have ha := a.index_lt_four
  rw [h1, h2, List.length_cons]
  omega

theorem synthesisCost_acgt_map_complement (S : List Base) :
    synthesisCost acgt (S.map Base.complement) = synthesisCost tgca S := by
  rw [tgca_eq_map_complement, synthesisCost_map Base.complement_involutive]

/-- **Reverse reference strand symmetry of DNA synthesis cost.** Let `acgt = (ACGT)*`, the period
`A, C, G, T` repeated indefinitely, let `tgca = (TGCA)*` be its reverse, and let the cost
`synthesisCost R S` of a strand `S` under a reference `R` be the length of the shortest prefix of
`R` that contains `S` as a subsequence, `sInf {m | S <+ R.take m}`, which is `0` when no prefix
does. For every `n ≥ 1` and every strand `S ∈ {A, C, G, T}ⁿ`, given as `S : Fin n → Base` and read
as the word `List.ofFn S`, without homopolymers (`S i ≠ S j` whenever `j = i + 1`),
`synthesisCost acgt S + synthesisCost tgca S = 4 * n + 1`, so the cheaper of the two references
costs at most `2 * n`. Moreover the base complement `Base.complement` (`A ↔ T`, `C ↔ G`), applied
to each base, is a bijection of `{A, C, G, T}ⁿ`, and the costs under `acgt` of such a strand `S`
and of its complement add to `4 * n + 1`.

Source: K. Makarychev, M. Z. Rácz, C. Rashtchian and S. Yekhanin, "Batch Optimization for DNA
Synthesis", IEEE Transactions on Information Theory 68 (2022), 7454–7470; numbering as in
arXiv:2011.14532: Section 1.2 and Lemma 5.1. -/
theorem synthesisCost_acgt_add_synthesisCost_tgca {n : ℕ} (hn : 1 ≤ n) :
    (∀ S : Fin n → Base, (∀ i j : Fin n, (j : ℕ) = i + 1 → S i ≠ S j) →
      synthesisCost acgt (List.ofFn S) + synthesisCost tgca (List.ofFn S) = 4 * n + 1 ∧
        min (synthesisCost acgt (List.ofFn S)) (synthesisCost tgca (List.ofFn S)) ≤ 2 * n) ∧
    Function.Bijective (fun S : Fin n → Base => Base.complement ∘ S) ∧
    ∀ S : Fin n → Base, (∀ i j : Fin n, (j : ℕ) = i + 1 → S i ≠ S j) →
      synthesisCost acgt (List.ofFn S) + synthesisCost acgt (List.ofFn (Base.complement ∘ S)) =
        4 * n + 1 := by
  have key : ∀ S : Fin n → Base, (∀ i j : Fin n, (j : ℕ) = i + 1 → S i ≠ S j) →
      synthesisCost acgt (List.ofFn S) + synthesisCost tgca (List.ofFn S) = 4 * n + 1 := by
    intro S hS
    have hne : List.ofFn S ≠ [] := by
      rw [Ne, List.ofFn_eq_nil_iff]
      omega
    simpa using synthesisCost_acgt_add_synthesisCost_tgca_of_isChain hne
      (List.isChain_ofFn.2 fun i hi => hS ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl)
  refine ⟨fun S hS => ⟨key S hS, ?_⟩, ?_, fun S hS => ?_⟩
  · have := key S hS
    omega
  · exact Function.Involutive.bijective fun S => funext fun i => Base.complement_complement (S i)
  · rw [← List.map_ofFn, synthesisCost_acgt_map_complement]
    exact key S hS

end Domains.Biology.ComputationalBiology.ArrayDNASynthesis
