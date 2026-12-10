/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes

/-!
# Padding interactive-proof games

The class `Cslib.Complexity.Classes.IP` fixes the number of coins, the number of rounds and the
message-length cap as polynomials in the input length. A verifier that wants to use fewer of
each on some inputs (a number that depends on the input itself) can be run inside a padded
verifier with the same acceptance probabilities:

* `ncard_take_ofFn`: a predicate of the coins that reads only the first `s` of `S ≥ s` coins is
  true on `2 ^ (S - s)` times as many coin strings of length `S` as of length `s`.
* `padMsg`, `padDec`, `padProver`: the padded verifier sends empty messages once its own rounds
  are over, reads only its own coins and the transcript of its own rounds, and rejects a
  transcript one of whose entries exceeds its own cap; the padded prover answers the extra
  rounds with empty replies.
* `IPGame_padded_sound`, `IPGame_padded_complete`: the padded game with any prover implies the
  original game with the same prover, and the original game with a prover implies the padded
  game with the padded prover.
* `mem_IP_of_padded`: a language with a verifier using per-input numbers of rounds, coins and a
  per-input cap, all polynomially bounded, is in `IP` once the padded verifier is polynomial-time.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009, Chapter 8; S. Goldwasser, S. Micali and C. Rackoff, "The knowledge
complexity of interactive proof systems", SIAM J. Comput. 18 (1989), 186-208.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-! ### Coin padding -/

/-- Splitting a coin string of length `s + d` into its first `s` coins and the rest. -/
theorem ncard_take_ofFn_add (P : List Bool → Prop) (s d : ℕ) :
    Set.ncard {coins : Fin (s + d) → Bool | P ((List.ofFn coins).take s)} =
      2 ^ d * Set.ncard {coins : Fin s → Bool | P (List.ofFn coins)} := by
  classical
  let e : (Fin s → Bool) × (Fin d → Bool) ≃ (Fin (s + d) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun c => (fun i => c (Fin.castAdd d i), fun j => c (Fin.natAdd s j))
      left_inv := fun p => by simp
      right_inv := fun c => Fin.append_castAdd_natAdd }
  have htake (p : (Fin s → Bool) × (Fin d → Bool)) :
      (List.ofFn (e p)).take s = List.ofFn p.1 := by
    change (List.ofFn (Fin.append p.1 p.2)).take s = List.ofFn p.1
    rw [List.ofFn_fin_append]
    exact List.take_left' (List.length_ofFn)
  have e₁ : ↥{coins : Fin (s + d) → Bool | P ((List.ofFn coins).take s)} ≃
      {a : Fin s → Bool // P (List.ofFn a)} × (Fin d → Bool) :=
    (Equiv.subtypeEquiv e (p := fun p => P (List.ofFn p.1))
      (q := fun c => c ∈ {coins : Fin (s + d) → Bool | P ((List.ofFn coins).take s)})
      (fun p => by change P (List.ofFn p.1) ↔ P ((List.ofFn (e p)).take s); rw [htake])).symm.trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a : Fin s → Bool => P (List.ofFn a)))
  have hd : Nat.card (Fin d → Bool) = 2 ^ d := by
    simp [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e₁, Nat.card_prod,
    hd, mul_comm]
  rfl

/-- **Coin padding.** Let $s \le S$ and let $P$ be a predicate on bit strings. The number of
coin strings $c \in \{0,1\}^S$ for which $P$ holds of the first $s$ coins of $c$ is $2^{S - s}$
times the number of coin strings $c \in \{0,1\}^s$ for which $P$ holds of $c$. -/
theorem ncard_take_ofFn (P : List Bool → Prop) {s S : ℕ} (h : s ≤ S) :
    Set.ncard {coins : Fin S → Bool | P ((List.ofFn coins).take s)} =
      2 ^ (S - s) * Set.ncard {coins : Fin s → Bool | P (List.ofFn coins)} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact ncard_take_ofFn_add P s d

/-! ### Unfolding the game -/

theorem IPGame_zero (cap : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (P : List (List Bool) → List Bool)
    (x coins : List Bool) (t : List (List Bool)) :
    IPGame cap Vmsg Vdec P x coins 0 t = Vdec (x, coins, t) := rfl

theorem IPGame_succ (cap : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (P : List (List Bool) → List Bool)
    (x coins : List Bool) (k : ℕ) (t : List (List Bool)) :
    IPGame cap Vmsg Vdec P x coins (k + 1) t =
      if (Vmsg (x, coins, t)).length ≤ cap ∧ (P (t ++ [Vmsg (x, coins, t)])).length ≤ cap then
        IPGame cap Vmsg Vdec P x coins k (t ++ [Vmsg (x, coins, t), P (t ++ [Vmsg (x, coins, t)])])
      else false := rfl

/-- **Changing the input of a game.** Running the interactive-proof game on input $x$ with
the verifier functions $V_{\mathrm{msg}}(f(\cdot), \cdot, \cdot)$ and
$V_{\mathrm{dec}}(f(\cdot), \cdot, \cdot)$ gives the outcome of the game on input $f(x)$ with
$V_{\mathrm{msg}}$ and $V_{\mathrm{dec}}$. -/
theorem IPGame_comp_input (f : List Bool → List Bool) (cap : ℕ)
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (P : List (List Bool) → List Bool)
    (x coins : List Bool) (k : ℕ) (t : List (List Bool)) :
    IPGame cap (fun p => Vmsg (f p.1, p.2)) (fun p => Vdec (f p.1, p.2)) P x coins k t =
      IPGame cap Vmsg Vdec P (f x) coins k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [IPGame_succ, ih]

/-! ### The padded verifier and prover -/

/-- **Padded verifier message.** For per-input numbers $\rho(x)$ of rounds and $\sigma(x)$ of
coins, the padded message on $(x, c, t)$ is the empty message if $2\rho(x) \le |t|$, and
otherwise $V_{\mathrm{msg}}(x, c_{<\sigma(x)}, t)$, where $c_{<\sigma(x)}$ is the list of the first
$\sigma(x)$ entries of $c$. -/
def padMsg (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (ρ σ : List Bool → ℕ) (p : List Bool × List Bool × List (List Bool)) : List Bool :=
  if 2 * ρ p.1 ≤ p.2.2.length then [] else Vmsg (p.1, p.2.1.take (σ p.1), p.2.2)

/-- **Padded verifier decision.** For per-input numbers $\rho(x)$ of rounds, $\sigma(x)$ of coins
and a per-input cap $\kappa(x)$, let $t'$ be the list of the first $2\rho(x)$ entries of $t$. The
padded decision on $(x, c, t)$ is true exactly when every entry of $t'$ has length at most
$\kappa(x)$ and $V_{\mathrm{dec}}(x, c_{<\sigma(x)}, t')$ is true. -/
def padDec (Vdec : List Bool × List Bool × List (List Bool) → Bool)
    (ρ σ κ : List Bool → ℕ) (p : List Bool × List Bool × List (List Bool)) : Bool :=
  ((p.2.2.take (2 * ρ p.1)).all fun m => decide (m.length ≤ κ p.1)) &&
    Vdec (p.1, p.2.1.take (σ p.1), p.2.2.take (2 * ρ p.1))

/-- **Padded prover.** For a prover $P$ and a number $k$ of rounds, the padded prover answers a
transcript $t$ with $P(t)$ if $|t| \le 2k$ and with the empty reply otherwise. -/
def padProver (P : List (List Bool) → List Bool) (k : ℕ) (t : List (List Bool)) : List Bool :=
  if t.length ≤ 2 * k then P t else []

theorem padMsg_of_lt {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {ρ σ : List Bool → ℕ} {x c : List Bool} {t : List (List Bool)} (h : t.length < 2 * ρ x) :
    padMsg Vmsg ρ σ (x, c, t) = Vmsg (x, c.take (σ x), t) := by
  simp only [padMsg, show ¬ 2 * ρ x ≤ t.length by omega, ↓reduceIte]

theorem padMsg_of_le {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {ρ σ : List Bool → ℕ} {x c : List Bool} {t : List (List Bool)} (h : 2 * ρ x ≤ t.length) :
    padMsg Vmsg ρ σ (x, c, t) = [] := by
  simp only [padMsg, h, ↓reduceIte]

theorem padDec_append {Vdec : List Bool × List Bool × List (List Bool) → Bool}
    {ρ σ κ : List Bool → ℕ} {x c : List Bool} {t : List (List Bool)} (u : List (List Bool))
    (h : t.length = 2 * ρ x) :
    padDec Vdec ρ σ κ (x, c, t ++ u) =
      ((t.all fun m => decide (m.length ≤ κ x)) && Vdec (x, c.take (σ x), t)) := by
  simp only [padDec, List.take_left' h]

/-! ### The padded game -/

/-- Once the padded verifier's own rounds are over, an accepting game ends in an accepting
decision on some extension of the transcript. -/
theorem IPGame_padded_extra {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool} {ρ σ κ : List Bool → ℕ}
    {Q : ℕ} {x c : List Bool} (P : List (List Bool) → List Bool) (e : ℕ) :
    ∀ t : List (List Bool), 2 * ρ x ≤ t.length →
      IPGame Q (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) P x c e t = true →
      ∃ u, padDec Vdec ρ σ κ (x, c, t ++ u) = true := by
  induction e with
  | zero =>
    intro t _ h
    exact ⟨[], by simpa [IPGame_zero] using h⟩
  | succ e ih =>
    intro t ht h
    rw [IPGame_succ] at h
    split_ifs at h with hc
    · have hl : 2 * ρ x ≤ (t ++ [padMsg Vmsg ρ σ (x, c, t),
          P (t ++ [padMsg Vmsg ρ σ (x, c, t)])]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      obtain ⟨u, hu⟩ := ih _ hl h
      exact ⟨_ :: _ :: u, by simpa using hu⟩

/-- **Soundness of the padded game.** Let $t$ be a transcript with $|t| + 2k = 2\rho(x)$. If the
game of the padded verifier with cap $Q$ and coins $c$, run for $k + e$ rounds from $t$ against a
prover $P$, accepts, then every entry of $t$ has length at most $\kappa(x)$ and the game of the
original verifier with cap $\kappa(x)$ and coins $c_{<\sigma(x)}$, run for $k$ rounds from $t$
against the same prover, accepts. -/
theorem IPGame_padded_sound {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool} {ρ σ κ : List Bool → ℕ}
    {Q : ℕ} {x c : List Bool} (P : List (List Bool) → List Bool) (k : ℕ) :
    ∀ t : List (List Bool), t.length + 2 * k = 2 * ρ x → ∀ e,
      IPGame Q (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) P x c (k + e) t = true →
      (t.all fun m => decide (m.length ≤ κ x)) = true ∧
        IPGame (κ x) Vmsg Vdec P x (c.take (σ x)) k t = true := by
  induction k with
  | zero =>
    intro t ht e h
    rw [Nat.zero_add] at h
    obtain ⟨u, hu⟩ := IPGame_padded_extra P e t (by omega) h
    rw [padDec_append u (by omega), Bool.and_eq_true] at hu
    exact ⟨hu.1, by rw [IPGame_zero]; exact hu.2⟩
  | succ k ih =>
    intro t ht e h
    have hlt : t.length < 2 * ρ x := by omega
    rw [show k + 1 + e = (k + e) + 1 by omega, IPGame_succ, padMsg_of_lt hlt] at h
    split_ifs at h with hc
    · have hl : (t ++ [Vmsg (x, c.take (σ x), t),
          P (t ++ [Vmsg (x, c.take (σ x), t)])]).length + 2 * k = 2 * ρ x := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      obtain ⟨hall, hg⟩ := ih _ hl e h
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨h₁, h₂, h₃⟩ := hall
      refine ⟨h₁, ?_⟩
      rw [IPGame_succ]
      simp only [h₂, h₃, and_self, ↓reduceIte]
      exact hg

/-- In the extra rounds the padded prover answers with empty replies, so the padded game
accepts as soon as its decision accepts the transcript extended by empty entries. -/
theorem IPGame_padded_extra_complete
    {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool} {ρ σ κ : List Bool → ℕ}
    {Q : ℕ} {x c : List Bool} (P : List (List Bool) → List Bool) (e : ℕ) :
    ∀ t : List (List Bool), 2 * ρ x ≤ t.length →
      padDec Vdec ρ σ κ (x, c, t ++ List.replicate (2 * e) []) = true →
      IPGame Q (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) (padProver P (ρ x)) x c e t = true := by
  induction e with
  | zero =>
    intro t _ h
    simpa [IPGame_zero] using h
  | succ e ih =>
    intro t ht h
    have hn : ¬ (t ++ [[]]).length ≤ 2 * ρ x := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hp : padProver P (ρ x) (t ++ [[]]) = [] := by
      simp only [padProver, hn, ↓reduceIte]
    rw [IPGame_succ, padMsg_of_le ht, hp]
    simp only [List.length_nil, Nat.zero_le, and_self, ↓reduceIte]
    have hl : 2 * ρ x ≤ (t ++ [[], []]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    apply ih _ hl
    have hl : t ++ [[], []] ++ List.replicate (2 * e) [] =
        t ++ List.replicate (2 * (e + 1)) ([] : List Bool) := by
      rw [List.append_assoc, show ([[], []] : List (List Bool)) = List.replicate 2 [] from rfl,
        List.replicate_append_replicate, show 2 + 2 * e = 2 * (e + 1) by omega]
    rw [hl]
    exact h

/-- **Completeness of the padded game.** Let $\kappa(x) \le Q$ and let $t$ be a transcript with
$|t| + 2k = 2\rho(x)$ all of whose entries have length at most $\kappa(x)$. If the game of the
original verifier with cap $\kappa(x)$ and coins $c_{<\sigma(x)}$, run for $k$ rounds from $t$
against a prover $P$, accepts, then the game of the padded verifier with cap $Q$ and coins $c$,
run for $k + e$ rounds from $t$ against the padded prover of $P$ for $\rho(x)$ rounds, accepts. -/
theorem IPGame_padded_complete {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
    {Vdec : List Bool × List Bool × List (List Bool) → Bool} {ρ σ κ : List Bool → ℕ}
    {Q : ℕ} {x c : List Bool} (P : List (List Bool) → List Bool) (hκ : κ x ≤ Q) (k : ℕ) :
    ∀ t : List (List Bool), t.length + 2 * k = 2 * ρ x →
      (t.all fun m => decide (m.length ≤ κ x)) = true →
      IPGame (κ x) Vmsg Vdec P x (c.take (σ x)) k t = true → ∀ e,
      IPGame Q (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) (padProver P (ρ x)) x c (k + e) t =
        true := by
  induction k with
  | zero =>
    intro t ht hall hg e
    rw [Nat.zero_add]
    apply IPGame_padded_extra_complete P e t (by omega)
    rw [padDec_append _ (by omega), hall, Bool.true_and]
    rw [IPGame_zero] at hg
    exact hg
  | succ k ih =>
    intro t ht hall hg e
    have hlt : t.length < 2 * ρ x := by omega
    rw [IPGame_succ] at hg
    split_ifs at hg with hc
    · rw [show k + 1 + e = (k + e) + 1 by omega, IPGame_succ, padMsg_of_lt hlt]
      have hn : (t ++ [Vmsg (x, c.take (σ x), t)]).length ≤ 2 * ρ x := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hp : padProver P (ρ x) (t ++ [Vmsg (x, c.take (σ x), t)]) =
          P (t ++ [Vmsg (x, c.take (σ x), t)]) := by
        simp only [padProver, hn, ↓reduceIte]
      rw [hp]
      simp only [hc.1.trans hκ, hc.2.trans hκ, and_self, ↓reduceIte]
      have hl : (t ++ [Vmsg (x, c.take (σ x), t),
          P (t ++ [Vmsg (x, c.take (σ x), t)])]).length + 2 * k = 2 * ρ x := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      apply ih _ hl _ hg e
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, hall,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact hc

/-! ### A relaxed criterion for membership in IP -/

/-- **Membership in IP with per-input rounds, coins and cap.** Let $V_{\mathrm{msg}}$ and
$V_{\mathrm{dec}}$ be verifier functions and let $\rho, \sigma, \kappa$ assign to each input $x$
a number of rounds, a number of coins and a message-length cap, bounded by polynomials $r, s, q$
in $|x|$. Suppose the padded verifier functions `padMsg Vmsg ρ σ` and `padDec Vdec ρ σ κ` are
polynomial-time. If for every input $x$ with $L(x)$ true some prover makes the game with cap
$\kappa(x)$, coins in $\{0,1\}^{\sigma(x)}$ and $\rho(x)$ rounds accept on at least $2/3$ of the
coin strings, and for every $x$ with $L(x)$ false every prover makes it accept on at most $1/3$
of them, then $L \in \mathsf{IP}$. -/
theorem mem_IP_of_padded {L : List Bool → Bool}
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (ρ σ κ : List Bool → ℕ)
    (s r q : Polynomial ℕ) (hρ : ∀ x, ρ x ≤ r.eval x.length)
    (hσ : ∀ x, σ x ≤ s.eval x.length) (hκ : ∀ x, κ x ≤ q.eval x.length)
    (hmsg : IsPolyTime (padMsg Vmsg ρ σ)) (hdec : IsPolyTime (padDec Vdec ρ σ κ))
    (hyes : ∀ x, L x = true → ∃ P : List (List Bool) → List Bool,
      3 * Set.ncard {coins : Fin (σ x) → Bool |
        IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true} ≥ 2 * 2 ^ (σ x))
    (hno : ∀ x, L x = false → ∀ P : List (List Bool) → List Bool,
      3 * Set.ncard {coins : Fin (σ x) → Bool |
        IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true} ≤ 2 ^ (σ x)) :
    L ∈ IP := by
  refine ⟨s, r, q, padMsg Vmsg ρ σ, padDec Vdec ρ σ κ, hmsg, hdec, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨P, hP⟩ := hyes x hx
    refine ⟨padProver P (ρ x), ?_⟩
    have hsub : {coins : Fin (s.eval x.length) → Bool |
          IPGame (κ x) Vmsg Vdec P x ((List.ofFn coins).take (σ x)) (ρ x) [] = true} ⊆
        {coins : Fin (s.eval x.length) → Bool |
          IPGame (q.eval x.length) (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) (padProver P (ρ x)) x
            (List.ofFn coins) (r.eval x.length) [] = true} := by
      intro coins hc
      have h := IPGame_padded_complete (Vmsg := Vmsg) (Vdec := Vdec) (ρ := ρ) (σ := σ)
        (κ := κ) (Q := q.eval x.length) (x := x) (c := List.ofFn coins) P (hκ x)
        (ρ x) [] (by simp) (by simp) hc (r.eval x.length - ρ x)
      rwa [Nat.add_sub_cancel' (hρ x)] at h
    have hcard := ncard_take_ofFn
      (fun l => IPGame (κ x) Vmsg Vdec P x l (ρ x) [] = true) (hσ x)
    have hle := Set.ncard_le_ncard hsub
    have hpow : 2 ^ (s.eval x.length - σ x) * 2 ^ σ x = 2 ^ s.eval x.length := by
      rw [← pow_add, Nat.sub_add_cancel (hσ x)]
    simp only [ge_iff_le] at hP ⊢
    calc 2 * 2 ^ s.eval x.length
        = 2 ^ (s.eval x.length - σ x) * (2 * 2 ^ σ x) := by rw [← hpow]; ring
      _ ≤ 2 ^ (s.eval x.length - σ x) * (3 * Set.ncard {coins : Fin (σ x) → Bool |
          IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true}) :=
          Nat.mul_le_mul_left _ hP
      _ = 3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
          IPGame (κ x) Vmsg Vdec P x ((List.ofFn coins).take (σ x)) (ρ x) [] = true} := by
          rw [hcard]; ring
      _ ≤ _ := Nat.mul_le_mul_left 3 hle
  · intro hx P
    have hsub : {coins : Fin (s.eval x.length) → Bool |
          IPGame (q.eval x.length) (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) P x
            (List.ofFn coins) (r.eval x.length) [] = true} ⊆
        {coins : Fin (s.eval x.length) → Bool |
          IPGame (κ x) Vmsg Vdec P x ((List.ofFn coins).take (σ x)) (ρ x) [] = true} := by
      intro coins hc
      have hc' : IPGame (q.eval x.length) (padMsg Vmsg ρ σ) (padDec Vdec ρ σ κ) P x
          (List.ofFn coins) (ρ x + (r.eval x.length - ρ x)) [] = true := by
        rwa [Nat.add_sub_cancel' (hρ x)]
      exact (IPGame_padded_sound (Vmsg := Vmsg) (Vdec := Vdec) (ρ := ρ) (σ := σ) (κ := κ)
        P (ρ x) [] (by simp) _ hc').2
    have hcard := ncard_take_ofFn
      (fun l => IPGame (κ x) Vmsg Vdec P x l (ρ x) [] = true) (hσ x)
    have hle := Set.ncard_le_ncard hsub
    have hpow : 2 ^ (s.eval x.length - σ x) * 2 ^ σ x = 2 ^ s.eval x.length := by
      rw [← pow_add, Nat.sub_add_cancel (hσ x)]
    have hP := hno x hx P
    calc 3 * Set.ncard _ ≤ 3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
          IPGame (κ x) Vmsg Vdec P x ((List.ofFn coins).take (σ x)) (ρ x) [] = true} :=
          Nat.mul_le_mul_left 3 hle
      _ = 2 ^ (s.eval x.length - σ x) * (3 * Set.ncard {coins : Fin (σ x) → Bool |
          IPGame (κ x) Vmsg Vdec P x (List.ofFn coins) (ρ x) [] = true}) := by
          rw [hcard]; ring
      _ ≤ 2 ^ (s.eval x.length - σ x) * 2 ^ σ x := Nat.mul_le_mul_left _ hP
      _ = 2 ^ s.eval x.length := hpow

end Cslib.Complexity.InteractiveProofs
