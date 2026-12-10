/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

/-! # The optimal prover of an interactive-proof game

For a fixed verifier of the interactive-proof game `Cslib.Complexity.Classes.IPGame` (message
length cap, message function and decision function), a fixed input and a fixed coin length, the
largest number of coin strings on which a prover can make the verifier accept is the value
`optVal` of an explicit recursion over transcripts: a sum over the verifier's next message of a
maximum over the prover's reply. Every prover wins on at most `optVal` coin strings
(`ncard_le_optVal`), and a prover that picks a maximizing reply at every transcript wins on
exactly `optVal` of them (`exists_ncard_eq_optVal`). Consequently a language in `IP` is decided
by comparing `3 * optVal` with `2 * 2 ^ s` (`decide_iff_optVal`, `exists_optVal_spec_of_mem_IP`).
The value is also computed by a fold over explicit enumeration lists (`optValList`,
`optValList_eq_optVal`, with coin strings in the fixed order `coinList`), the form a
space-bounded evaluation can follow (`exists_optValList_spec_of_mem_IP`), and it never exceeds
the number of coin strings (`optVal_le_card`).

Sources: Arora and Barak, Computational Complexity (2009), Section 8.1 and the IP ⊆ PSPACE part
of Theorem 8.19; Sipser, Introduction to the Theory of Computation, 3rd ed. (2013),
Section 10.4.
-/

namespace Cslib.Complexity.InteractiveProofs

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes

/-! ### Bitstrings of bounded length -/

/-- **Bitstrings of length at most `n`, as a list.** `bitsList 0 = [[]]` and
`bitsList (n + 1) = [] :: (map (false :: ·) (bitsList n) ++ map (true :: ·) (bitsList n))`;
it lists every bitstring of length at most `n` exactly once. -/
def bitsList : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((bitsList n).map (false :: ·) ++ (bitsList n).map (true :: ·))

theorem mem_bitsList {n : ℕ} {l : List Bool} : l ∈ bitsList n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l <;> simp [bitsList]
  | succ n ih =>
    cases l with
    | nil => simp [bitsList]
    | cons b l => cases b <;> simp [bitsList, ih]

theorem bitsList_nodup : ∀ n, (bitsList n).Nodup
  | 0 => by simp [bitsList]
  | n + 1 => by
    have ih := bitsList_nodup n
    refine List.nodup_cons.2 ⟨by simp, ?_⟩
    refine List.Nodup.append (ih.map List.cons_injective) (ih.map List.cons_injective) ?_
    intro a h1 h2
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨c, -, h⟩ := List.mem_map.1 h2
    exact absurd (List.cons.inj h).1 (by decide)

/-- **Bitstrings of length at most `n`.** `bitsLE n = {l : List Bool | l.length ≤ n}`, as the
finite set of the entries of `bitsList n`. -/
def bitsLE (n : ℕ) : Finset (List Bool) := (bitsList n).toFinset

theorem mem_bitsLE {n : ℕ} {l : List Bool} : l ∈ bitsLE n ↔ l.length ≤ n := by
  rw [bitsLE, List.mem_toFinset, mem_bitsList]

theorem bitsLE_nonempty (n : ℕ) : (bitsLE n).Nonempty :=
  ⟨[], mem_bitsLE.2 (Nat.zero_le _)⟩

/-! ### The optimal value and the winning count -/

variable (cap : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
  (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool) {s : ℕ}

/-- **Optimal value of the interactive-proof game.** For a transcript $t$, a number $k$ of
rounds left and a set $C$ of coin strings consistent so far,
$\mathrm{opt}(t, 0, C) = \#\{c \in C \mid V_{\mathrm{dec}}(x, c, t)\}$ and
$\mathrm{opt}(t, k + 1, C) = \sum_{m \in B} \max_{a \in B}
\mathrm{opt}(t \mathbin{+\!\!+} [m, a], k, \{c \in C \mid V_{\mathrm{msg}}(x, c, t) = m\})$,
where $B$ is the set of bitstrings of length at most the cap and each coin string $c$ is read
as the bitstring `List.ofFn c`. -/
def optVal : List (List Bool) → ℕ → Finset (Fin s → Bool) → ℕ
  | t, 0, C => (C.filter fun c => Vdec (x, List.ofFn c, t) = true).card
  | t, k + 1, C => ∑ m ∈ bitsLE cap, (bitsLE cap).sup fun a =>
      optVal (t ++ [m, a]) k (C.filter fun c => Vmsg (x, List.ofFn c, t) = m)

theorem optVal_zero (t : List (List Bool)) (C : Finset (Fin s → Bool)) :
    optVal cap Vmsg Vdec x t 0 C = (C.filter fun c => Vdec (x, List.ofFn c, t) = true).card :=
  rfl

theorem optVal_succ (t : List (List Bool)) (k : ℕ) (C : Finset (Fin s → Bool)) :
    optVal cap Vmsg Vdec x t (k + 1) C = ∑ m ∈ bitsLE cap, (bitsLE cap).sup fun a =>
      optVal cap Vmsg Vdec x (t ++ [m, a]) k
        (C.filter fun c => Vmsg (x, List.ofFn c, t) = m) :=
  rfl

/-- **Winning count of a prover.** For a prover $P$, a transcript $t$, a number $k$ of rounds
left and a set $C$ of coin strings, the number of $c \in C$ on which the game
`IPGame cap Vmsg Vdec P x (List.ofFn c) k t` is true. -/
def winCount (P : List (List Bool) → List Bool) (t : List (List Bool)) (k : ℕ)
    (C : Finset (Fin s → Bool)) : ℕ :=
  (C.filter fun c => IPGame cap Vmsg Vdec P x (List.ofFn c) k t = true).card

theorem ipGame_succ (P : List (List Bool) → List Bool) (coins : List Bool) (k : ℕ)
    (t : List (List Bool)) :
    IPGame cap Vmsg Vdec P x coins (k + 1) t =
      if (Vmsg (x, coins, t)).length ≤ cap ∧ (P (t ++ [Vmsg (x, coins, t)])).length ≤ cap then
        IPGame cap Vmsg Vdec P x coins k
          (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])
      else false :=
  rfl

/-- The game from transcript `t` only queries the prover at transcripts extending `t`. -/
theorem ipGame_congr (P Q : List (List Bool) → List Bool) (coins : List Bool) :
    ∀ (k : ℕ) (t : List (List Bool)), (∀ u, t <+: u → P u = Q u) →
      IPGame cap Vmsg Vdec P x coins k t = IPGame cap Vmsg Vdec Q x coins k t
  | 0, _, _ => rfl
  | k + 1, t, h => by
    rw [ipGame_succ, ipGame_succ, h (t ++ [Vmsg (x, coins, t)]) (List.prefix_append _ _),
      ipGame_congr P Q coins k (t ++ [Vmsg (x, coins, t), Q (t ++ [Vmsg (x, coins, t)])])
        (fun u hu => h u ((List.prefix_append t _).trans hu))]

theorem winCount_congr (P Q : List (List Bool) → List Bool) (t : List (List Bool)) (k : ℕ)
    (C : Finset (Fin s → Bool)) (h : ∀ u, t <+: u → P u = Q u) :
    winCount cap Vmsg Vdec x P t k C = winCount cap Vmsg Vdec x Q t k C := by
  unfold winCount
  congr 1
  exact Finset.filter_congr fun c _ => by
    rw [ipGame_congr cap Vmsg Vdec x P Q (List.ofFn c) k t h]

/-- One round of the game splits the winning count by the verifier's message. -/
theorem winCount_succ (P : List (List Bool) → List Bool) (t : List (List Bool)) (k : ℕ)
    (C : Finset (Fin s → Bool)) :
    winCount cap Vmsg Vdec x P t (k + 1) C =
      ∑ m ∈ bitsLE cap, if (P (t ++ [m])).length ≤ cap then
        winCount cap Vmsg Vdec x P (t ++ [m, P (t ++ [m])]) k
          (C.filter fun c => Vmsg (x, List.ofFn c, t) = m)
      else 0 := by
  unfold winCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => Vmsg (x, List.ofFn c, t))
    (t := bitsLE cap) (fun c hc => ?maps)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m.length ≤ cap := mem_bitsLE.1 hm
    split_ifs with ha
    · congr 1
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hc, hg⟩, rfl⟩
        refine ⟨⟨hc, rfl⟩, ?_⟩
        rwa [ipGame_succ, ite_eq_left ⟨hm', ha⟩] at hg
      · rintro ⟨⟨hc, rfl⟩, hg⟩
        exact ⟨⟨hc, by rwa [ipGame_succ, ite_eq_left ⟨hm', ha⟩]⟩, rfl⟩
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc hcm => ?_)
      rw [Finset.mem_filter, ipGame_succ, hcm, ite_eq_right (fun h => ha h.2)] at hc
      exact Bool.false_ne_true hc.2
  · simp only [Finset.mem_coe, Finset.mem_filter] at hc ⊢
    rw [ipGame_succ] at hc
    rw [mem_bitsLE]
    by_contra hlen
    rw [ite_eq_right (fun h => hlen h.1)] at hc
    exact Bool.false_ne_true hc.2

/-- Every prover wins on at most `optVal` coin strings. -/
theorem winCount_le_optVal (P : List (List Bool) → List Bool) :
    ∀ (k : ℕ) (t : List (List Bool)) (C : Finset (Fin s → Bool)),
      winCount cap Vmsg Vdec x P t k C ≤ optVal cap Vmsg Vdec x t k C
  | 0, _, _ => le_of_eq rfl
  | k + 1, t, C => by
    rw [winCount_succ, optVal_succ]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with ha
    · exact (winCount_le_optVal P k _ _).trans
        (Finset.le_sup (f := fun a => optVal cap Vmsg Vdec x (t ++ [m, a]) k
          (C.filter fun c => Vmsg (x, List.ofFn c, t) = m)) (mem_bitsLE.2 ha))
    · exact Nat.zero_le _

/-- The optimal value never exceeds the number of coin strings in the set. -/
theorem optVal_le_card :
    ∀ (k : ℕ) (t : List (List Bool)) (C : Finset (Fin s → Bool)),
      optVal cap Vmsg Vdec x t k C ≤ C.card
  | 0, _, C => Finset.card_filter_le C _
  | k + 1, t, C => by
    rw [optVal_succ]
    calc _ ≤ ∑ m ∈ bitsLE cap, (C.filter fun c => Vmsg (x, List.ofFn c, t) = m).card :=
          Finset.sum_le_sum fun m _ => Finset.sup_le fun a _ => optVal_le_card k _ _
      _ = (C.filter fun c => Vmsg (x, List.ofFn c, t) ∈ bitsLE cap).card :=
          Finset.sum_card_fiberwise_eq_card_filter C (bitsLE cap) _
      _ ≤ C.card := Finset.card_filter_le C _

/-! ### The optimal prover -/

/-- **Gluing provers after one verifier message.** Given a transcript $t$, a reply function
$a$ and provers $Q_m$, the prover $\mathrm{glue}(t, a, Q)$ maps a transcript $u$ to $Q_m(u)$ when
$t \mathbin{+\!\!+} [m, a(m)]$ is a prefix of $u$, and to $a(m)$ otherwise, where $m$ is the
entry of $u$ at position $|t|$ (or `[]` if there is none). In particular it answers $a(m)$ at
$t \mathbin{+\!\!+} [m]$. -/
def glue (t : List (List Bool)) (a : List Bool → List Bool)
    (Q : List Bool → List (List Bool) → List Bool) (u : List (List Bool)) : List Bool :=
  if t ++ [u.getD t.length [], a (u.getD t.length [])] <+: u then Q (u.getD t.length []) u
  else a (u.getD t.length [])

theorem getD_length_append (t : List (List Bool)) (m : List Bool) (rest : List (List Bool)) :
    (t ++ m :: rest).getD t.length [] = m := by
  induction t with
  | nil => simp
  | cons b t ih => simp

theorem glue_query (t : List (List Bool)) (a : List Bool → List Bool)
    (Q : List Bool → List (List Bool) → List Bool) (m : List Bool) :
    glue t a Q (t ++ [m]) = a m := by
  unfold glue
  rw [getD_length_append t m [], ite_eq_right]
  intro h
  have := h.length_le
  simp at this

theorem glue_ext (t : List (List Bool)) (a : List Bool → List Bool)
    (Q : List Bool → List (List Bool) → List Bool) (m : List Bool) (u : List (List Bool))
    (h : t ++ [m, a m] <+: u) : glue t a Q u = Q m u := by
  have hg : u.getD t.length [] = m := by
    obtain ⟨r, rfl⟩ := h
    simp
  unfold glue
  rw [hg, ite_eq_left h]

/-- Some prover wins on exactly `optVal` coin strings: it picks a maximizing reply at every
transcript. -/
theorem exists_winCount_eq_optVal :
    ∀ (k : ℕ) (t : List (List Bool)) (C : Finset (Fin s → Bool)),
      ∃ P, winCount cap Vmsg Vdec x P t k C = optVal cap Vmsg Vdec x t k C
  | 0, _, _ => ⟨fun _ => [], rfl⟩
  | k + 1, t, C => by
    have hmax : ∀ m, ∃ a ∈ bitsLE cap,
        ((bitsLE cap).sup fun a => optVal cap Vmsg Vdec x (t ++ [m, a]) k
          (C.filter fun c => Vmsg (x, List.ofFn c, t) = m)) =
        optVal cap Vmsg Vdec x (t ++ [m, a]) k
          (C.filter fun c => Vmsg (x, List.ofFn c, t) = m) :=
      fun m => Finset.exists_mem_eq_sup _ (bitsLE_nonempty cap) _
    choose a ha hsup using hmax
    have hrec : ∀ m, ∃ P, winCount cap Vmsg Vdec x P (t ++ [m, a m]) k
        (C.filter fun c => Vmsg (x, List.ofFn c, t) = m) =
        optVal cap Vmsg Vdec x (t ++ [m, a m]) k
          (C.filter fun c => Vmsg (x, List.ofFn c, t) = m) :=
      fun m => exists_winCount_eq_optVal k _ _
    choose Q hQ using hrec
    refine ⟨glue t a Q, ?_⟩
    rw [winCount_succ, optVal_succ]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [glue_query, ite_eq_left (mem_bitsLE.1 (ha m)), hsup m, ← hQ m]
    exact winCount_congr cap Vmsg Vdec x _ _ _ _ _ fun u hu => glue_ext t a Q m u hu

/-! ### Main results -/

theorem ncard_eq_winCount (P : List (List Bool) → List Bool) (k : ℕ) :
    Set.ncard {coins : Fin s → Bool |
        IPGame cap Vmsg Vdec P x (List.ofFn coins) k [] = true} =
      winCount cap Vmsg Vdec x P [] k (Finset.univ : Finset (Fin s → Bool)) := by
  rw [winCount, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- **Upper bound.** Every prover $P$ makes the game true on at most
`optVal cap Vmsg Vdec x [] k univ` coin strings. -/
theorem ncard_le_optVal (P : List (List Bool) → List Bool) (k : ℕ) :
    Set.ncard {coins : Fin s → Bool |
        IPGame cap Vmsg Vdec P x (List.ofFn coins) k [] = true} ≤
      optVal cap Vmsg Vdec x [] k (Finset.univ : Finset (Fin s → Bool)) := by
  rw [ncard_eq_winCount]
  exact winCount_le_optVal cap Vmsg Vdec x P k [] Finset.univ

/-- **The bound is attained.** Some prover makes the game true on exactly
`optVal cap Vmsg Vdec x [] k univ` coin strings. -/
theorem exists_ncard_eq_optVal (k : ℕ) :
    ∃ P : List (List Bool) → List Bool,
      Set.ncard {coins : Fin s → Bool |
          IPGame cap Vmsg Vdec P x (List.ofFn coins) k [] = true} =
        optVal cap Vmsg Vdec x [] k (Finset.univ : Finset (Fin s → Bool)) := by
  obtain ⟨P, hP⟩ := exists_winCount_eq_optVal cap Vmsg Vdec x k [] Finset.univ
  exact ⟨P, (ncard_eq_winCount cap Vmsg Vdec x P k).trans hP⟩

/-- **IP acceptance through the optimal value.** If polynomials `s r q` and verifier functions
`Vmsg Vdec` satisfy the acceptance conditions of `IP` for `L`, then for every input `x`,
`L x = true` exactly when `3 * optVal (q.eval |x|) Vmsg Vdec x [] (r.eval |x|) univ` is at
least `2 * 2 ^ (s.eval |x|)`. -/
theorem decide_iff_optVal {L : DecisionProblem} {s r q : Polynomial ℕ}
    {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool}
    (hL : ∀ x,
      (L x = true →
        ∃ P : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} ≥
            2 * 2 ^ (s.eval x.length)) ∧
      (L x = false →
        ∀ P : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} ≤
            2 ^ (s.eval x.length)))
    (x : List Bool) :
    L x = true ↔
      3 * optVal (q.eval x.length) Vmsg Vdec x [] (r.eval x.length)
          (Finset.univ : Finset (Fin (s.eval x.length) → Bool)) ≥
        2 * 2 ^ (s.eval x.length) := by
  constructor
  · intro hx
    obtain ⟨P, hP⟩ := (hL x).1 hx
    exact le_trans hP (Nat.mul_le_mul_left 3 (ncard_le_optVal _ _ _ _ P _))
  · intro h
    by_contra hx
    obtain ⟨P, hP⟩ := exists_ncard_eq_optVal (q.eval x.length) Vmsg Vdec x
      (s := s.eval x.length) (r.eval x.length)
    have hle := (hL x).2 (Bool.eq_false_iff.2 hx) P
    rw [hP] at hle
    have hpos : 0 < 2 ^ (s.eval x.length) := pow_pos (by norm_num) _
    generalize 2 ^ (s.eval x.length) = X at h hle hpos
    omega

/-- **IP membership through the optimal value.** A decision problem $L$ in `IP` comes with
polynomials $s, r, q$ and polynomial-time verifier functions $V_{\mathrm{msg}}, V_{\mathrm{dec}}$
such that for every input $x$, $L(x)$ holds exactly when
$3 \cdot \mathrm{opt}(q(|x|), V_{\mathrm{msg}}, V_{\mathrm{dec}}, x, [], r(|x|),
\{0,1\}^{s(|x|)}) \ge 2 \cdot 2^{s(|x|)}$. -/
theorem exists_optVal_spec_of_mem_IP {L : DecisionProblem} (hL : L ∈ IP) :
    ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTime Vmsg ∧ IsPolyTime Vdec ∧
    ∀ x, L x = true ↔
      3 * optVal (q.eval x.length) Vmsg Vdec x [] (r.eval x.length)
          (Finset.univ : Finset (Fin (s.eval x.length) → Bool)) ≥
        2 * 2 ^ (s.eval x.length) := by
  obtain ⟨s, r, q, Vmsg, Vdec, hm, hd, hspec⟩ := hL
  exact ⟨s, r, q, Vmsg, Vdec, hm, hd, decide_iff_optVal hspec⟩

/-! ### The optimal value as a fold over enumeration lists -/

/-- **Optimal value over enumeration lists.** With coin strings given as a list $C$ and the
bitstrings of length at most the cap enumerated by `bitsList cap`,
$\mathrm{optL}(t, 0, C) = |\mathrm{filter}\ (c \mapsto V_{\mathrm{dec}}(x, c, t))\ C|$ and
$\mathrm{optL}(t, k + 1, C) = \mathrm{sum}\ [\mathrm{foldr}\ \max\ 0\
[\mathrm{optL}(t \mathbin{+\!\!+} [m, a], k,
\mathrm{filter}\ (c \mapsto V_{\mathrm{msg}}(x, c, t) = m)\ C) \mid a \in \mathrm{bitsList}]
\mid m \in \mathrm{bitsList}]$. -/
def optValList : List (List Bool) → ℕ → List (Fin s → Bool) → ℕ
  | t, 0, C => (C.filter fun c => Vdec (x, List.ofFn c, t)).length
  | t, k + 1, C => ((bitsList cap).map fun m => ((bitsList cap).map fun a =>
      optValList (t ++ [m, a]) k
        (C.filter fun c => decide (Vmsg (x, List.ofFn c, t) = m))).foldr max 0).sum

theorem optValList_zero (t : List (List Bool)) (C : List (Fin s → Bool)) :
    optValList cap Vmsg Vdec x t 0 C = (C.filter fun c => Vdec (x, List.ofFn c, t)).length :=
  rfl

theorem optValList_succ (t : List (List Bool)) (k : ℕ) (C : List (Fin s → Bool)) :
    optValList cap Vmsg Vdec x t (k + 1) C = ((bitsList cap).map fun m => ((bitsList cap).map
      fun a => optValList cap Vmsg Vdec x (t ++ [m, a]) k
        (C.filter fun c => decide (Vmsg (x, List.ofFn c, t) = m))).foldr max 0).sum :=
  rfl

theorem foldr_max_map_eq_sup {β : Type*} [DecidableEq β] (l : List β) (f : β → ℕ) :
    (l.map f).foldr max 0 = l.toFinset.sup f := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]

/-- The list fold computes `optVal` on the set of entries of a duplicate-free coin list. -/
theorem optValList_eq_optVal :
    ∀ (k : ℕ) (t : List (List Bool)) (C : List (Fin s → Bool)), C.Nodup →
      optValList cap Vmsg Vdec x t k C = optVal cap Vmsg Vdec x t k C.toFinset
  | 0, t, C, hC => by
    rw [optValList_zero, optVal_zero, ← List.toFinset_card_of_nodup (hC.filter _),
      List.toFinset_filter]
  | k + 1, t, C, hC => by
    rw [optValList_succ, optVal_succ, bitsLE,
      List.sum_toFinset _ (bitsList_nodup cap)]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [foldr_max_map_eq_sup]
    refine Finset.sup_congr rfl fun a _ => ?_
    rw [optValList_eq_optVal k _ _ (hC.filter _), List.toFinset_filter]
    simp only [decide_eq_true_eq]

/-- **The optimal value from a full coin enumeration.** For a duplicate-free list `L` that
contains every coin string, `optVal cap Vmsg Vdec x t k univ = optValList cap Vmsg Vdec x t k L`. -/
theorem optVal_univ_eq_optValList (L : List (Fin s → Bool)) (hnd : L.Nodup) (hmem : ∀ c, c ∈ L)
    (t : List (List Bool)) (k : ℕ) :
    optVal cap Vmsg Vdec x t k (Finset.univ : Finset (Fin s → Bool)) =
      optValList cap Vmsg Vdec x t k L := by
  rw [optValList_eq_optVal cap Vmsg Vdec x k t L hnd]
  congr 1
  ext c
  simp [hmem c]

/-- **Coin strings in a fixed order.** `coinList 0 = [Fin.elim0]` and
`coinList (n + 1) = flatMap (c ↦ [Fin.cons false c, Fin.cons true c]) (coinList n)`; it lists
every function `Fin n → Bool` exactly once. -/
def coinList : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (coinList n).flatMap fun c =>
      [(Fin.cons false c : Fin (n + 1) → Bool), (Fin.cons true c : Fin (n + 1) → Bool)]

theorem mem_coinList : ∀ (n : ℕ) (c : Fin n → Bool), c ∈ coinList n
  | 0, _ => List.mem_singleton.2 (funext fun i => i.elim0)
  | n + 1, c => by
    refine List.mem_flatMap.2 ⟨Fin.tail c, mem_coinList n _, ?_⟩
    have h := Fin.cons_self_tail c
    rw [List.mem_cons, List.mem_singleton]
    cases hc : c 0
    · rw [hc] at h
      exact Or.inl h.symm
    · rw [hc] at h
      exact Or.inr h.symm

theorem coinList_nodup : ∀ n, (coinList n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [coinList, List.nodup_flatMap]
    refine ⟨fun c _ => ?_, (coinList_nodup n).pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
      have := congrFun (List.mem_singleton.1 h) 0
      simp at this
    · intro d hd hd'
      apply hab
      have h1 : Fin.tail d = a := by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Fin.tail_cons _ _
        · rw [List.mem_singleton.1 hd]
          exact Fin.tail_cons _ _
      have h2 : Fin.tail d = b := by
        rcases List.mem_cons.1 hd' with rfl | hd'
        · exact Fin.tail_cons _ _
        · rw [List.mem_singleton.1 hd']
          exact Fin.tail_cons _ _
      exact h1.symm.trans h2

/-- The optimal value over all coin strings is the list fold over `coinList s`. -/
theorem optVal_univ_eq_optValList_coinList (t : List (List Bool)) (k : ℕ) :
    optVal cap Vmsg Vdec x t k (Finset.univ : Finset (Fin s → Bool)) =
      optValList cap Vmsg Vdec x t k (coinList s) :=
  optVal_univ_eq_optValList cap Vmsg Vdec x (coinList s) (coinList_nodup s) (mem_coinList s) t k

/-- **IP membership through the list fold.** A decision problem $L$ in `IP` comes with
polynomials $s, r, q$ and polynomial-time verifier functions $V_{\mathrm{msg}}, V_{\mathrm{dec}}$
such that for every input $x$, $L(x)$ holds exactly when
`3 * optValList (q.eval |x|) Vmsg Vdec x [] (r.eval |x|) (coinList (s.eval |x|))` is at least
$2 \cdot 2^{s(|x|)}$. -/
theorem exists_optValList_spec_of_mem_IP {L : DecisionProblem} (hL : L ∈ IP) :
    ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTime Vmsg ∧ IsPolyTime Vdec ∧
    ∀ x, L x = true ↔
      3 * optValList (q.eval x.length) Vmsg Vdec x [] (r.eval x.length)
          (coinList (s.eval x.length)) ≥
        2 * 2 ^ (s.eval x.length) := by
  obtain ⟨s, r, q, Vmsg, Vdec, hm, hd, hspec⟩ := exists_optVal_spec_of_mem_IP hL
  refine ⟨s, r, q, Vmsg, Vdec, hm, hd, fun x => ?_⟩
  rw [hspec x, optVal_univ_eq_optValList_coinList]

end Cslib.Complexity.InteractiveProofs
