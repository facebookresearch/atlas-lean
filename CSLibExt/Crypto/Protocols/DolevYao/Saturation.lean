/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Protocols.DolevYao.Deduction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saturation for Dolev-Yao intruder deduction

The saturation procedure of Cortier and Kremer, "Formal Models and Techniques for Analyzing
Security Protocols", Section 3.3, Theorem 3.1 and its proof, for the deduction relation
`Deducible` of Figure 3.1. For a finite knowledge set `S` and a goal `t`, let `U = st(S ∪ {t})`
be the subterms of `S` and of `t`. Starting from `S₀ = S`, the round
`Sᵢ₊₁ = Sᵢ ∪ {u ∈ U | Sᵢ ⊢¹ u}` adds every candidate that one rule derives from `Sᵢ`. The
procedure runs `|U|` rounds and reports `t` deducible when the last set contains it.

Main results: every message the saturation reaches is deducible from `S` (soundness); after the
`|U|` rounds one more round adds nothing (termination at a fixed point); and a finite set of
messages has at most as many subterms as its total size (`card_subtermSet_le`,
`card_subtermSet_insert_le`). By the definitions of `saturation` and `saturationRound`, a remark
rather than a theorem of this file, the number of rounds is therefore linear in the size of `S` and
`t`, and each round tests at most `|U|` candidates against a set of at most `|U|` messages.

Model boundaries: finite knowledge sets; the inference system of Figure 3.1 without a public-key
composition rule, as in `Deducible`. The converse of soundness (every deducible goal is reached)
rests on the locality of this inference system (Cortier and Kremer, Proposition 3.2) and is not
stated here.
-/

set_option autoImplicit false

@[expose] public section

universe u

namespace Cslib.Crypto.Protocols.DolevYao

/-- The size of a message: the number of constructor nodes in its syntax tree. -/
def Msg.size {A : Type u} : Msg A → ℕ
  | .atom _ => 1
  | .pair m n => m.size + n.size + 1
  | .senc m k => m.size + k.size + 1
  | .aenc m k => m.size + k.size + 1
  | .pk k => k.size + 1

/-- The subterms `st(S)` of a finite set of messages: every subterm of every element of `S`. -/
def subtermSet {A : Type u} [DecidableEq A] (S : Finset (Msg A)) : Finset (Msg A) :=
  S.biUnion Msg.subterms

/-- One rule application, `K ⊢¹ u`: `u` is the conclusion of one rule of Figure 3.1 whose premises
all lie in `K`. The three disjuncts are the composition rules (pairing, symmetric and asymmetric
encryption), the two projections, and symmetric and asymmetric decryption with a key in `K`. The
other component of a projected pair ranges over the subterms of that pair, so every quantifier is
bounded by a finite set. -/
def OneStep {A : Type u} [DecidableEq A] (K : Finset (Msg A)) (u : Msg A) : Prop :=
  (∃ m ∈ K, ∃ n ∈ K, u = Msg.pair m n ∨ u = Msg.senc m n ∨ u = Msg.aenc m n) ∨
    (∃ v ∈ K, ∃ w ∈ v.subterms, v = Msg.pair u w ∨ v = Msg.pair w u) ∨
    ∃ k ∈ K, Msg.senc u k ∈ K ∨ Msg.aenc u (Msg.pk k) ∈ K

/-- One rule application from a finite set is decidable. -/
instance OneStep.instDecidablePred {A : Type u} [DecidableEq A] (K : Finset (Msg A)) :
    DecidablePred (OneStep K) :=
  fun u => inferInstanceAs (Decidable
    ((∃ m ∈ K, ∃ n ∈ K, u = Msg.pair m n ∨ u = Msg.senc m n ∨ u = Msg.aenc m n) ∨
      (∃ v ∈ K, ∃ w ∈ v.subterms, v = Msg.pair u w ∨ v = Msg.pair w u) ∨
      ∃ k ∈ K, Msg.senc u k ∈ K ∨ Msg.aenc u (Msg.pk k) ∈ K))

/-- `OneStep K u` holds exactly when one of the seven rules of Figure 3.1, in the order of the
constructors of `Deducible` (pairing, the two projections, symmetric encryption and decryption,
asymmetric encryption and decryption), concludes `u` from premises in `K`. -/
theorem oneStep_iff {A : Type u} [DecidableEq A] (K : Finset (Msg A)) (u : Msg A) :
    OneStep K u ↔
      (∃ m n, u = Msg.pair m n ∧ m ∈ K ∧ n ∈ K) ∨
      (∃ n, Msg.pair u n ∈ K) ∨
      (∃ m, Msg.pair m u ∈ K) ∨
      (∃ m k, u = Msg.senc m k ∧ m ∈ K ∧ k ∈ K) ∨
      (∃ k, Msg.senc u k ∈ K ∧ k ∈ K) ∨
      (∃ m k, u = Msg.aenc m k ∧ m ∈ K ∧ k ∈ K) ∨
      (∃ k, Msg.aenc u (Msg.pk k) ∈ K ∧ k ∈ K) := by
  constructor
  · intro h
    unfold OneStep at h
    rcases h with ⟨m, hm, n, hn, rfl | rfl | rfl⟩ | ⟨v, hv, w, _, rfl | rfl⟩ |
      ⟨k, hk, h | h⟩
    · exact Or.inl ⟨m, n, rfl, hm, hn⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, rfl, hm, hn⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, rfl, hm, hn⟩)))))
    · exact Or.inr (Or.inl ⟨w, hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h, hk⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h, hk⟩)))))
  · intro h
    unfold OneStep
    have hmem : ∀ x y : Msg A, y ∈ (Msg.pair x y).subterms := by
      intro x y
      simp [Msg.subterms, Msg.mem_subterms_self]
    have hmem' : ∀ x y : Msg A, x ∈ (Msg.pair x y).subterms := by
      intro x y
      simp [Msg.subterms, Msg.mem_subterms_self]
    rcases h with ⟨m, n, rfl, hm, hn⟩ | ⟨n, h⟩ | ⟨m, h⟩ | ⟨m, k, rfl, hm, hk⟩ |
      ⟨k, h, hk⟩ | ⟨m, k, rfl, hm, hk⟩ | ⟨k, h, hk⟩
    · exact Or.inl ⟨m, hm, n, hn, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨Msg.pair u n, h, n, hmem u n, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨Msg.pair m u, h, m, hmem' m u, Or.inr rfl⟩)
    · exact Or.inl ⟨m, hm, k, hk, Or.inr (Or.inl rfl)⟩
    · exact Or.inr (Or.inr ⟨k, hk, Or.inl h⟩)
    · exact Or.inl ⟨m, hm, k, hk, Or.inr (Or.inr rfl)⟩
    · exact Or.inr (Or.inr ⟨k, hk, Or.inr h⟩)

/-- One saturation round within the candidates `U`: the set `K` together with every candidate
that one rule application derives from `K`. -/
def saturationRound {A : Type u} [DecidableEq A] (U K : Finset (Msg A)) : Finset (Msg A) :=
  K ∪ U.filter (OneStep K)

/-- The saturation of a finite knowledge set `S` for the goal `t`: `|st(S ∪ {t})|` rounds within
the candidates `st(S ∪ {t})`, starting from `S`. -/
def saturation {A : Type u} [DecidableEq A] (S : Finset (Msg A)) (t : Msg A) :
    Finset (Msg A) :=
  (saturationRound (subtermSet (insert t S)))^[(subtermSet (insert t S)).card] S

/-- **Deducibility**: the saturation procedure returns `true` when the saturation of `S` for `t`
contains `t`. A `true` answer means that `t` is deducible from `S` (`deducible_of_isDeducible`);
that every deducible goal gets `true`, which would make the procedure decide deducibility, is not
proved here. -/
def isDeducible {A : Type u} [DecidableEq A] (S : Finset (Msg A)) (t : Msg A) : Bool :=
  decide (t ∈ saturation S t)

/-- The saturation contains the knowledge set. -/
theorem subset_saturation {A : Type u} [DecidableEq A] (S : Finset (Msg A)) (t : Msg A) :
    S ⊆ saturation S t := by
  have h : ∀ n, S ⊆ (saturationRound (subtermSet (insert t S)))^[n] S := by
    intro n
    induction n with
    | zero => exact Finset.Subset.refl S
    | succ n ih =>
      refine Finset.Subset.trans ih ?_
      rw [Function.iterate_succ_apply']
      exact Finset.subset_union_left
  exact h _

/-- The saturation stays within the candidates `st(S ∪ {t})`. -/
theorem saturation_subset_subtermSet {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : saturation S t ⊆ subtermSet (insert t S) := by
  have hSU : S ⊆ subtermSet (insert t S) := by
    intro s hs
    simp only [subtermSet, Finset.mem_biUnion]
    exact ⟨s, Finset.mem_insert_of_mem hs, Msg.mem_subterms_self s⟩
  have h : ∀ n, (saturationRound (subtermSet (insert t S)))^[n] S ⊆
      subtermSet (insert t S) := by
    intro n
    induction n with
    | zero => exact hSU
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro u hu
      simp only [saturationRound, Finset.mem_union, Finset.mem_filter] at hu
      rcases hu with hu | ⟨huU, _⟩
      · exact ih hu
      · exact huU
  exact h _

/-- **Termination.** The `|st(S ∪ {t})|` rounds reach a fixed point: one more round adds
nothing. -/
theorem saturationRound_saturation {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) :
    saturationRound (subtermSet (insert t S)) (saturation S t) = saturation S t := by
  unfold saturation
  have hSU : S ⊆ subtermSet (insert t S) := by
    intro s hs
    simp only [subtermSet, Finset.mem_biUnion]
    exact ⟨s, Finset.mem_insert_of_mem hs, Msg.mem_subterms_self s⟩
  have hsub : ∀ i, (saturationRound (subtermSet (insert t S)))^[i] S ⊆
      (saturationRound (subtermSet (insert t S)))^[i + 1] S := by
    intro i
    rw [Function.iterate_succ_apply']
    exact Finset.subset_union_left
  have hU : ∀ i, (saturationRound (subtermSet (insert t S)))^[i] S ⊆
      subtermSet (insert t S) := by
    intro i
    induction i with
    | zero => exact hSU
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro u hu
      simp only [saturationRound, Finset.mem_union, Finset.mem_filter] at hu
      rcases hu with hu | ⟨huU, _⟩
      · exact ih hu
      · exact huU
  have hcard : ∀ i, ((saturationRound (subtermSet (insert t S)))^[i] S).card ≤
      (subtermSet (insert t S)).card := fun i => Finset.card_le_card (hU i)
  by_cases hex : ∃ i ≤ (subtermSet (insert t S)).card,
      saturationRound (subtermSet (insert t S))
        ((saturationRound (subtermSet (insert t S)))^[i] S) =
        (saturationRound (subtermSet (insert t S)))^[i] S
  · obtain ⟨i, hiN, hfix⟩ := hex
    have hKN : ∀ j, i ≤ j → (saturationRound (subtermSet (insert t S)))^[j] S =
        (saturationRound (subtermSet (insert t S)))^[i] S := by
      intro j hij
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j hij ih =>
        rw [Function.iterate_succ_apply', ih]
        exact hfix
    have hNeq := hKN _ hiN
    rw [hNeq]
    exact hfix
  · have hstrict : ∀ i ≤ (subtermSet (insert t S)).card,
        (saturationRound (subtermSet (insert t S)))^[i] S ⊂
        (saturationRound (subtermSet (insert t S)))^[i + 1] S := by
      intro i hi
      have hne : (saturationRound (subtermSet (insert t S)))^[i] S ≠
          (saturationRound (subtermSet (insert t S)))^[i + 1] S := by
        intro heq
        apply hex
        refine ⟨i, hi, ?_⟩
        rw [Function.iterate_succ_apply'] at heq
        exact heq.symm
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub i, hne⟩
    have hg : ∀ j, j ≤ (subtermSet (insert t S)).card + 1 →
        ((saturationRound (subtermSet (insert t S)))^[0] S).card + j ≤
        (((saturationRound (subtermSet (insert t S)))^[j] S).card) := by
      intro j
      induction j with
      | zero => intro _; omega
      | succ j ih =>
        intro hj
        have hjN : j ≤ (subtermSet (insert t S)).card := by omega
        have hlt := Finset.card_lt_card (hstrict j hjN)
        have ih' := ih (by omega)
        omega
    have hcon := hg ((subtermSet (insert t S)).card + 1) (Nat.le_refl _)
    have hle := hcard ((subtermSet (insert t S)).card + 1)
    omega

/-- **Soundness of the saturation.** Every message that the saturation of `S` contains is
deducible from `S`. -/
theorem deducible_of_mem_saturation {A : Type u} [DecidableEq A] {S : Finset (Msg A)}
    {t u : Msg A} (h : u ∈ saturation S t) : Deducible (↑S : Set (Msg A)) u := by
  have hgen : ∀ n, ∀ v ∈ (saturationRound (subtermSet (insert t S)))^[n] S,
      Deducible (↑S : Set (Msg A)) v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      exact Deducible.mem (Finset.mem_coe.mpr hv)
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      simp only [saturationRound, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hv | ⟨_, hstep⟩
      · exact ih v hv
      · rw [oneStep_iff] at hstep
        rcases hstep with ⟨m, n, rfl, hm, hn⟩ | ⟨n, h⟩ | ⟨m, h⟩ |
          ⟨m, k, rfl, hm, hk⟩ | ⟨k, h, hk⟩ | ⟨m, k, rfl, hm, hk⟩ | ⟨k, h, hk⟩
        · exact Deducible.pair (ih m hm) (ih n hn)
        · exact Deducible.fst (ih _ h)
        · exact Deducible.snd (ih _ h)
        · exact Deducible.senc (ih m hm) (ih k hk)
        · exact Deducible.sdec (ih _ h) (ih k hk)
        · exact Deducible.aenc (ih m hm) (ih k hk)
        · exact Deducible.adec (ih _ h) (ih k hk)
  exact hgen ((subtermSet (insert t S)).card) u h

/-- **Soundness of the procedure.** When `isDeducible S t` is `true`, `t` is deducible from
`S`. -/
theorem deducible_of_isDeducible {A : Type u} [DecidableEq A] {S : Finset (Msg A)} {t : Msg A}
    (h : isDeducible S t = true) : Deducible (↑S : Set (Msg A)) t := by
  exact deducible_of_mem_saturation (of_decide_eq_true h)

/-- **Size bound.** A finite set of messages has at most as many subterms as its total size. -/
theorem card_subtermSet_le {A : Type u} [DecidableEq A] (S : Finset (Msg A)) :
    (subtermSet S).card ≤ ∑ s ∈ S, s.size := by
  have hpt : ∀ m : Msg A, (m.subterms).card ≤ m.size := by
    intro m
    induction m with
    | atom a => simp [Msg.subterms, Msg.size]
    | pair m n ihm ihn =>
      have h1 := Finset.card_union_le ({Msg.pair m n} ∪ m.subterms) n.subterms
      have h2 := Finset.card_union_le {Msg.pair m n} m.subterms
      simp only [Msg.subterms, Msg.size, Finset.card_singleton] at h1 h2 ⊢
      omega
    | senc m k ihm ihk =>
      have h1 := Finset.card_union_le ({Msg.senc m k} ∪ m.subterms) k.subterms
      have h2 := Finset.card_union_le {Msg.senc m k} m.subterms
      simp only [Msg.subterms, Msg.size, Finset.card_singleton] at h1 h2 ⊢
      omega
    | aenc m k ihm ihk =>
      have h1 := Finset.card_union_le ({Msg.aenc m k} ∪ m.subterms) k.subterms
      have h2 := Finset.card_union_le {Msg.aenc m k} m.subterms
      simp only [Msg.subterms, Msg.size, Finset.card_singleton] at h1 h2 ⊢
      omega
    | pk k ihk =>
      have h1 := Finset.card_union_le {Msg.pk k} k.subterms
      simp only [Msg.subterms, Msg.size, Finset.card_singleton] at h1 ⊢
      omega
  simp only [subtermSet]
  exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun s _ => hpt s))

/-- **Subterm bound.** The number `|st(S ∪ {t})|` of subterms of `S` and `t` is at most the size of
`t` plus the total size of `S`. Remark, not proved here: by the definitions of `saturation` and
`saturationRound`, the saturation of `S` for `t` runs that many rounds, each testing at most that
many candidates. -/
theorem card_subtermSet_insert_le {A : Type u} [DecidableEq A] (S : Finset (Msg A))
    (t : Msg A) : (subtermSet (insert t S)).card ≤ t.size + ∑ s ∈ S, s.size := by
  have h := card_subtermSet_le (insert t S)
  by_cases ht : t ∈ S
  · rw [Finset.insert_eq_of_mem ht] at h ⊢
    omega
  · rw [Finset.sum_insert ht] at h
    exact h

end Cslib.Crypto.Protocols.DolevYao

end
