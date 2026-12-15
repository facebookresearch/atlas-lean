/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Set
import Mathlib.Data.Finset.Card
import Mathlib.Data.Num.Lemmas
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.MapFirst

/-!
# TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP

An instance gives the number $c$ of rounds, the list $P$ of the pairs $(j, k)$ such that player
$j$ beats player $k$, and the distinguished player $i^*$. A seeding of the $2^c$ players makes
$i^*$ the winner exactly when the players can be given distinct leaf positions below $2^c$ and
win counts, with $i^*$ winning all $c$ rounds, such that every listed pair $(j, k)$ agrees with
the match that $j$ and $k$ would play: the highest bit in which their positions differ gives the
round in which they would meet, and when both reach it, $j$ wins it and $k$ stops there.

The certificate gives the code of $i^*$ and, for each listed pair, the codes of its two players
interleaved bit by bit; the code of a player writes its position and its win count in $3c + 3$
bits. The verifier composes GRAPH COLORING's certificate check
(`GraphColoring.Verification.gcCheck`) three times, to check that the listed pairs form a
tournament on the $2^c$ players, that $i^*$ is a player, and that each player has a single code;
the pair count of CLIQUE's verifier (`Cslib.Complexity.Karp.KGVerify.kgCheck`), to check that
every pair of players is listed; and finite-state scans of the certificate, to check each pair of
codes and the code of $i^*$. The clamped unary of the instance
(`Cslib.Complexity.PolynomialEncoding.clampedUnary`) gives $2^{\min(c, r)}$, where $r$ is the
length of the instance after its first field, so the checks stay polynomial in the input length
when $c$ is large.

Source:
H. Aziz, S. Gaspers, S. Mackenzie, N. Mattei, P. Stursberg and T. Walsh, "Fixing a balanced
knockout tournament", Proceedings of the Twenty-Eighth AAAI Conference on Artificial Intelligence
(AAAI 2014), 552-558, doi:10.1609/aaai.v28i1.8805 (defines the problem); membership is derived
here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing

/-- The leaves of block `β` at level `t` of a seeding. -/
private def block (s : List ℕ) (t β : ℕ) : List ℕ := (s.drop (β * 2 ^ t)).take (2 ^ t)

private theorem block_take (s : List ℕ) (t β : ℕ) :
    (block s (t + 1) β).take (2 ^ t) = block s t (2 * β) := by
  simp only [block, List.take_take, pow_succ]
  rw [min_eq_left (by omega)]
  congr 2
  ring

private theorem block_drop (s : List ℕ) (t β : ℕ) :
    (block s (t + 1) β).drop (2 ^ t) = block s t (2 * β + 1) := by
  simp only [block, List.drop_take, List.drop_drop, pow_succ]
  have h₁ : β * (2 ^ t * 2) + 2 ^ t = (2 * β + 1) * 2 ^ t := by ring
  have h₂ : 2 ^ t * 2 - 2 ^ t = 2 ^ t := by rw [Nat.mul_two, Nat.add_sub_cancel]
  rw [h₂, h₁]

private theorem block_succ (s : List ℕ) (t β : ℕ) :
    block s (t + 1) β = block s t (2 * β) ++ block s t (2 * β + 1) := by
  rw [← block_take, ← block_drop, List.take_append_drop]

private theorem length_block {s : List ℕ} {c t β : ℕ} (hs : s.length = 2 ^ c)
    (hb : (β + 1) * 2 ^ t ≤ 2 ^ c) :
    (block s t β).length = 2 ^ t := by
  simp only [block, List.length_take, List.length_drop, hs]
  rw [min_eq_left (by rw [add_mul, one_mul] at hb; omega)]

/-- The meeting round of two leaf positions: the bit length of their exclusive or. -/
private def meet (p q : ℕ) : ℕ := Nat.size (p ^^^ q)

private theorem meet_comm (p q : ℕ) : meet p q = meet q p := by
  simp [meet, Nat.xor_comm]

private theorem meet_eq {p q t : ℕ} (h₁ : p / 2 ^ (t + 1) = q / 2 ^ (t + 1))
    (h₂ : p / 2 ^ t ≠ q / 2 ^ t) :
    meet p q = t + 1 := by
  have e₁ : (p ^^^ q) >>> (t + 1) = 0 := by
    rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, h₁,
      Nat.xor_self]
  have e₂ : (p ^^^ q) >>> t ≠ 0 := by
    rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    intro h
    apply h₂
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases (p / 2 ^ t).testBit i <;> cases (q / 2 ^ t).testBit i <;> simp
  rw [Nat.shiftRight_eq_div_pow] at e₁ e₂
  have hlt : p ^^^ q < 2 ^ (t + 1) := by
    rcases Nat.lt_or_ge (p ^^^ q) (2 ^ (t + 1)) with h | h
    · exact h
    · exact absurd e₁ (Nat.div_pos h (by positivity)).ne'
  have hge : 2 ^ t ≤ p ^^^ q := by
    rcases Nat.lt_or_ge (p ^^^ q) (2 ^ t) with h | h
    · exact absurd (Nat.div_eq_of_lt h) e₂
    · exact h
  apply le_antisymm
  · exact Nat.size_le.mpr hlt
  · exact Nat.lt_size.mpr hge

/-- The match condition on a record `(u, v)` (`u` beats `v`), for positions `pu`, `pv` and win
counts `wu`, `wv`: if both reach their meeting round `r`, `u` wins it and `v` stops there. -/
private def MatchOk (pu wu pv wv : ℕ) : Prop :=
  meet pu pv ≤ wu + 1 → meet pu pv ≤ wv + 1 → meet pu pv ≤ wu ∧ wv + 1 = meet pu pv

private theorem knockoutWinner_mem (i : BalancedKnockoutTournamentFixingInstance) :
    ∀ (t : ℕ) (l : List ℕ), l.length = 2 ^ t → knockoutWinner i t l ∈ l := by
  intro t
  induction t with
  | zero =>
    intro l hl
    match l, hl with
    | [a], _ => simp [knockoutWinner]
  | succ t ih =>
    intro l hl
    have h₁ : (l.take (2 ^ t)).length = 2 ^ t := by
      rw [List.length_take, hl, pow_succ]; omega
    have h₂ : (l.drop (2 ^ t)).length = 2 ^ t := by
      rw [List.length_drop, hl, pow_succ]; omega
    have hx := List.mem_of_mem_take (ih _ h₁)
    have hy := List.mem_of_mem_drop (ih _ h₂)
    simp only [knockoutWinner]
    split_ifs
    · exact hx
    · exact hy

private theorem block_sublist (s : List ℕ) (t β : ℕ) : (block s t β).Sublist s :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

private theorem pos_div_of_mem_block {s : List ℕ} {pos : ℕ → ℕ}
    (hpos : ∀ (q : ℕ) (h : q < s.length), pos s[q] = q) {t β u : ℕ} (hu : u ∈ block s t β) :
    pos u / 2 ^ t = β := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  simp only [block, List.length_take, List.length_drop] at hj
  have hj' : β * 2 ^ t + j < s.length := by omega
  simp only [block, List.getElem_take, List.getElem_drop]
  rw [hpos _ hj']
  have hj2 : j < 2 ^ t := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hj2, Nat.zero_add]

private theorem winner_block {i : BalancedKnockoutTournamentFixingInstance} {s : List ℕ}
    {pos wins : ℕ → ℕ} (hs : s.length = 2 ^ i.1) (hnd : s.Nodup)
    (hpos : ∀ (q : ℕ) (h : q < s.length), pos s[q] = q)
    (hcomp : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1)
    (hanti : ∀ a b, (a, b) ∈ i.2.1 → (b, a) ∉ i.2.1)
    (hmatch : ∀ a ∈ s, ∀ b ∈ s, (a, b) ∈ i.2.1 → MatchOk (pos a) (wins a) (pos b) (wins b)) :
    ∀ t β, (β + 1) * 2 ^ t ≤ 2 ^ i.1 →
      knockoutWinner i t (block s t β) ∈ block s t β ∧
        t ≤ wins (knockoutWinner i t (block s t β)) ∧
        ∀ u ∈ block s t β, t ≤ wins u → u = knockoutWinner i t (block s t β) := by
  intro t
  induction t with
  | zero =>
    intro β hb
    have hβ : β < s.length := by rw [hs]; simpa using hb
    have he : block s 0 β = [s[β]] := by
      simp only [block, pow_zero, Nat.mul_one]
      rw [List.drop_eq_getElem_cons hβ]
      rfl
    rw [he]
    refine ⟨by simp [knockoutWinner], Nat.zero_le _, ?_⟩
    intro u hu _
    simp only [List.mem_singleton] at hu
    simp [hu, knockoutWinner]
  | succ t ih =>
    intro β hb
    have hb₁ : (2 * β + 1) * 2 ^ t ≤ 2 ^ i.1 := by
      rw [pow_succ] at hb; nlinarith
    have hb₂ : (2 * β + 1 + 1) * 2 ^ t ≤ 2 ^ i.1 := by
      rw [pow_succ] at hb; nlinarith
    obtain ⟨ha, hwa, hua⟩ := ih (2 * β) hb₁
    obtain ⟨hb', hwb, hub⟩ := ih (2 * β + 1) hb₂
    set a := knockoutWinner i t (block s t (2 * β)) with ha_def
    set b := knockoutWinner i t (block s t (2 * β + 1)) with hb_def
    have hkw : knockoutWinner i (t + 1) (block s (t + 1) β) =
        if (a, b) ∈ i.2.1 then a else b := by
      simp only [knockoutWinner, block_take, block_drop, ha_def, hb_def]
    have hnd' : (block s t (2 * β) ++ block s t (2 * β + 1)).Nodup := by
      rw [← block_succ]; exact hnd.sublist (block_sublist _ _ _)
    have hab : a ≠ b := by
      intro h
      exact List.disjoint_of_nodup_append hnd' ha (h ▸ hb')
    have hpa := pos_div_of_mem_block hpos ha
    have hpb := pos_div_of_mem_block hpos hb'
    have hmeet : meet (pos a) (pos b) = t + 1 := by
      apply meet_eq
      · rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpa, hpb]
        omega
      · rw [hpa, hpb]; omega
    have has : a ∈ s := (block_sublist _ _ _).subset ha
    have hbs : b ∈ s := (block_sublist _ _ _).subset hb'
    have hmem : ∀ u ∈ block s (t + 1) β, u ∈ block s t (2 * β) ∨ u ∈ block s t (2 * β + 1) := by
      intro u hu
      rw [block_succ] at hu
      exact List.mem_append.mp hu
    rcases hcomp a has b hbs hab with h | h
    · have hm := hmatch a has b hbs h (by rw [hmeet]; omega) (by rw [hmeet]; omega)
      rw [hmeet] at hm
      rw [hkw]
      simp only [h, ↓reduceIte]
      refine ⟨by rw [block_succ]; exact List.mem_append_left _ ha, hm.1, ?_⟩
      intro u hu hwu
      rcases hmem u hu with h' | h'
      · exact hua u h' (by omega)
      · have := hub u h' (by omega)
        rw [this] at hwu
        omega
    · have hn : (a, b) ∉ i.2.1 := hanti _ _ h
      have hmeet' : meet (pos b) (pos a) = t + 1 := by rw [meet_comm]; exact hmeet
      have hm := hmatch b hbs a has h (by rw [hmeet']; omega) (by rw [hmeet']; omega)
      rw [hmeet'] at hm
      rw [hkw]
      simp only [hn, ↓reduceIte]
      refine ⟨by rw [block_succ]; exact List.mem_append_right _ hb', hm.1, ?_⟩
      intro u hu hwu
      rcases hmem u hu with h' | h'
      · have := hua u h' (by omega)
        rw [this] at hwu
        omega
      · exact hub u h' (by omega)

/-- Positions and win counts satisfying the match condition on every record give a seeding under
which `i*` wins. -/
private theorem feasible_of_codes {i : BalancedKnockoutTournamentFixingInstance} (hw : WellFormed i)
    (pos wins : ℕ → ℕ) (hlt : ∀ u < 2 ^ i.1, pos u < 2 ^ i.1)
    (hinj : ∀ u < 2 ^ i.1, ∀ v < 2 ^ i.1, pos u = pos v → u = v)
    (hwin : i.1 ≤ wins i.2.2)
    (hmatch : ∀ e ∈ i.2.1, MatchOk (pos e.1) (wins e.1) (pos e.2) (wins e.2)) :
    BalancedKnockoutTournamentFixingFeasible i := by
  obtain ⟨_, hrec, hcomp, hstar⟩ := hw
  set N := 2 ^ i.1 with hN
  let f : Fin N → Fin N := fun u => ⟨pos u, hlt u u.2⟩
  have hf : Function.Injective f := by
    intro u v h
    exact Fin.ext (hinj u u.2 v v.2 (congrArg Fin.val h))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let s : List ℕ := List.ofFn fun q : Fin N => ((e.symm q : Fin N) : ℕ)
  have hs : s.length = N := by simp [s]
  have hnd : s.Nodup := by
    rw [List.nodup_ofFn]
    intro a b h
    exact e.symm.injective (Fin.ext h)
  have hmems : ∀ u, u ∈ s ↔ u < N := by
    intro u
    simp only [s, List.mem_ofFn]
    constructor
    · rintro ⟨q, rfl⟩; exact (e.symm q).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  have hpos : ∀ (q : ℕ) (h : q < s.length), pos s[q] = q := by
    intro q hq
    have hq' : q < N := hs ▸ hq
    simp only [s, List.getElem_ofFn]
    have := e.apply_symm_apply ⟨q, hq'⟩
    exact congrArg Fin.val this
  have hperm : s.Perm (List.range N) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro u
    rw [hmems, List.mem_range]
  refine ⟨s, hperm, ?_⟩
  obtain ⟨-, -, huniq⟩ := winner_block (i := i) (s := s) (pos := pos) (wins := wins) hs hnd hpos
    (fun a ha b hb hab => hcomp a ((hmems a).mp ha) b ((hmems b).mp hb) hab)
    (fun a b h => (hrec _ h).2.2.2)
    (fun a _ b _ h => hmatch _ h) i.1 0 (by simp)
  have hblock : block s i.1 0 = s := by
    simp [block, ← hN, ← hs]
  rw [hblock] at huniq
  exact (huniq _ ((hmems _).mpr hstar) hwin).symm

private theorem meet_spec {p q t : ℕ} (h : meet p q = t + 1) :
    p / 2 ^ (t + 1) = q / 2 ^ (t + 1) ∧ p / 2 ^ t ≠ q / 2 ^ t := by
  have hlt : p ^^^ q < 2 ^ (t + 1) := Nat.size_le.mp h.le
  have hge : 2 ^ t ≤ p ^^^ q := Nat.lt_size.mp (by unfold meet at h; omega)
  have e₁ : (p ^^^ q) >>> (t + 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  have e₂ : (p ^^^ q) >>> t ≠ 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_pos hge (by positivity)).ne'
  rw [Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at e₁ e₂
  constructor
  · apply Nat.eq_of_testBit_eq
    intro j
    have := congrArg (fun n => n.testBit j) e₁
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases (p / 2 ^ (t + 1)).testBit j <;> cases (q / 2 ^ (t + 1)).testBit j <;> simp
  · intro h'
    rw [h', Nat.xor_self] at e₂
    exact e₂ rfl

/-- A seeding under which `i*` wins gives positions and win counts satisfying the match
condition on every record. -/
private theorem codes_of_feasible {i : BalancedKnockoutTournamentFixingInstance} (hw : WellFormed i)
    (hf : BalancedKnockoutTournamentFixingFeasible i) :
    ∃ pos wins : ℕ → ℕ, (∀ u < 2 ^ i.1, pos u < 2 ^ i.1) ∧
      (∀ u < 2 ^ i.1, ∀ v < 2 ^ i.1, pos u = pos v → u = v) ∧
      (∀ u, wins u ≤ i.1) ∧ wins i.2.2 = i.1 ∧
      ∀ e ∈ i.2.1, MatchOk (pos e.1) (wins e.1) (pos e.2) (wins e.2) := by
  obtain ⟨_, hrec, _, hstar⟩ := hw
  obtain ⟨s, hperm, hwin⟩ := hf
  set N := 2 ^ i.1 with hN
  have hs : s.length = N := by rw [hperm.length_eq, List.length_range]
  have hnd : s.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hmems : ∀ u, u ∈ s ↔ u < N := fun u => by rw [hperm.mem_iff, List.mem_range]
  let pos : ℕ → ℕ := fun u => s.idxOf u
  have hposlt : ∀ u < N, pos u < N := by
    intro u hu
    rw [← hs]; exact List.idxOf_lt_length_of_mem ((hmems u).mpr hu)
  have hget : ∀ u (hu : u < N), s[pos u]'(by rw [hs]; exact hposlt u hu) = u := by
    intro u hu
    exact List.getElem_idxOf (by rw [hs]; exact hposlt u hu)
  have hpos : ∀ (q : ℕ) (h : q < s.length), pos s[q] = q := by
    intro q hq
    simp [pos, hnd]
  let W : ℕ → ℕ → ℕ := fun t β => knockoutWinner i t (block s t β)
  -- validity of the block of `u` at level `t ≤ c`
  have hvalid : ∀ u < N, ∀ t ≤ i.1, (pos u / 2 ^ t + 1) * 2 ^ t ≤ N := by
    intro u hu t ht
    have hd : 2 ^ t ∣ N := pow_dvd_pow 2 ht
    have h1 : pos u / 2 ^ t < N / 2 ^ t := (Nat.div_lt_div_of_lt_of_dvd hd (hposlt u hu))
    calc (pos u / 2 ^ t + 1) * 2 ^ t ≤ (N / 2 ^ t) * 2 ^ t := Nat.mul_le_mul_right _ h1
      _ = N := Nat.div_mul_cancel hd
  have hWmem : ∀ t β, (β + 1) * 2 ^ t ≤ N → W t β ∈ block s t β := by
    intro t β hb
    exact knockoutWinner_mem i t _ (length_block hs hb)
  have hWsucc : ∀ t β, W (t + 1) β = if (W t (2 * β), W t (2 * β + 1)) ∈ i.2.1 then
      W t (2 * β) else W t (2 * β + 1) := by
    intro t β
    simp only [W, knockoutWinner, block_take, block_drop]
  -- downward closure
  have hdown : ∀ u < N, ∀ t, t + 1 ≤ i.1 → W (t + 1) (pos u / 2 ^ (t + 1)) = u →
      W t (pos u / 2 ^ t) = u := by
    intro u hu t ht h
    have hb := hvalid u hu (t + 1) ht
    set β := pos u / 2 ^ (t + 1) with hβ
    have hb₁ : (2 * β + 1) * 2 ^ t ≤ N := by rw [pow_succ] at hb; nlinarith
    have hb₂ : (2 * β + 1 + 1) * 2 ^ t ≤ N := by rw [pow_succ] at hb; nlinarith
    rw [hWsucc] at h
    split_ifs at h with hc
    · have hm := pos_div_of_mem_block hpos (hWmem t (2 * β) hb₁)
      rw [h] at hm
      rw [hm]; exact h
    · have hm := pos_div_of_mem_block hpos (hWmem t (2 * β + 1) hb₂)
      rw [h] at hm
      rw [hm]; exact h
  have hbase : ∀ u < N, W 0 (pos u) = u := by
    intro u hu
    have hq : pos u < s.length := by rw [hs]; exact hposlt u hu
    have he : block s 0 (pos u) = [u] := by
      simp only [block, pow_zero, Nat.mul_one]
      rw [List.drop_eq_getElem_cons hq, hget u hu]
      rfl
    simp only [W] at *
    rw [he]; rfl
  let wins : ℕ → ℕ := fun u => Nat.findGreatest (fun t => W t (pos u / 2 ^ t) = u) i.1
  have hwins_iff : ∀ u < N, ∀ t ≤ i.1, (W t (pos u / 2 ^ t) = u ↔ t ≤ wins u) := by
    intro u hu t ht
    constructor
    · intro h; exact Nat.le_findGreatest ht h
    · intro h
      have hspec : W (wins u) (pos u / 2 ^ wins u) = u :=
        Nat.findGreatest_spec (P := fun t => W t (pos u / 2 ^ t) = u) (m := 0)
          (Nat.zero_le i.1) (by simpa using hbase u hu)
      have hle : wins u ≤ i.1 := Nat.findGreatest_le _
      -- go down from `wins u` to `t`
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      clear h
      induction k generalizing t with
      | zero => simpa [hk] using hspec
      | succ k ih =>
        have := ih (t + 1) (by omega) (by omega)
        exact hdown u hu t (by omega) this
  refine ⟨pos, wins, hposlt, ?_, fun u => Nat.findGreatest_le _, ?_, ?_⟩
  · intro u hu v hv h
    rw [← hget u hu, ← hget v hv]
    simp only [h]
  · have hW : W i.1 (pos i.2.2 / 2 ^ i.1) = i.2.2 := by
      have h0 : pos i.2.2 / 2 ^ i.1 = 0 := Nat.div_eq_of_lt (hposlt _ hstar)
      have hblock : block s i.1 0 = s := by simp [block, ← hN, ← hs]
      simp only [W, h0, hblock]
      exact hwin
    exact le_antisymm (Nat.findGreatest_le _) ((hwins_iff _ hstar _ le_rfl).mp hW)
  · intro e he
    obtain ⟨hu, hv, hne, hrev⟩ := hrec e he
    set u := e.1
    set v := e.2
    intro h₁ h₂
    have hpne : pos u ≠ pos v := by
      intro h; apply hne; rw [← hget u hu, ← hget v hv]; simp only [h]
    have hr1 : 1 ≤ meet (pos u) (pos v) := by
      unfold meet
      apply Nat.lt_size.mpr
      simp only [pow_zero, Nat.one_le_iff_ne_zero]
      intro h
      apply hpne
      apply Nat.eq_of_testBit_eq
      intro j
      have := congrArg (fun n => n.testBit j) h
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this
      cases (pos u).testBit j <;> cases (pos v).testBit j <;> simp
    have hrc : meet (pos u) (pos v) ≤ i.1 := by
      unfold meet
      exact Nat.size_le.mpr (Nat.xor_lt_two_pow (hposlt u hu) (hposlt v hv))
    obtain ⟨t, ht⟩ : ∃ t, meet (pos u) (pos v) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr1).symm⟩
    obtain ⟨hsame, hdiff⟩ := meet_spec ht
    rw [ht] at h₁ h₂ hrc ⊢
    have hWu : W t (pos u / 2 ^ t) = u := (hwins_iff u hu t (by omega)).mpr (by omega)
    have hWv : W t (pos v / 2 ^ t) = v := (hwins_iff v hv t (by omega)).mpr (by omega)
    set β := pos u / 2 ^ (t + 1) with hβ
    have hdu : pos u / 2 ^ t / 2 = β := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hdv : pos v / 2 ^ t / 2 = β := by rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hsame]
    have hWup : W (t + 1) β = u := by
      rw [hWsucc]
      rcases Nat.even_or_odd (pos u / 2 ^ t) with he' | ho
      · have he'' := Nat.even_iff.mp he'
        have hu2 : pos u / 2 ^ t = 2 * β := by omega
        have hv2 : pos v / 2 ^ t = 2 * β + 1 := by omega
        have e1 : W t (2 * β) = u := hu2 ▸ hWu
        have e2 : W t (2 * β + 1) = v := hv2 ▸ hWv
        rw [e1, e2]
        simp only [show (u, v) ∈ i.2.1 from he, ↓reduceIte]
      · have ho' := Nat.odd_iff.mp ho
        have hu2 : pos u / 2 ^ t = 2 * β + 1 := by omega
        have hv2 : pos v / 2 ^ t = 2 * β := by omega
        have e1 : W t (2 * β) = v := hv2 ▸ hWv
        have e2 : W t (2 * β + 1) = u := hu2 ▸ hWu
        rw [e1, e2]
        simp only [hrev, ↓reduceIte]
    have hwu : t + 1 ≤ wins u := (hwins_iff u hu (t + 1) hrc).mp (by rw [← hβ]; exact hWup)
    have hwv : ¬ t + 1 ≤ wins v := by
      intro h
      have := (hwins_iff v hv (t + 1) hrc).mpr h
      rw [← hsame] at this
      exact hne (hWup.symm.trans this)
    exact ⟨hwu, by omega⟩

/-! ### Codes of positions and win counts -/

/-- The code of a player with position `p` and win count `w` in a bracket with `L` rounds: for each
slot `j < L` the bits `true`, bit `j` of `p`, and whether `w = j`; then `false`, whether `w = L`,
and `true`. -/
private def code (p w L : ℕ) : List Bool :=
  (List.range L).flatMap (fun j => [true, p.testBit j, decide (w = j)]) ++
    [false, decide (w = L), true]

/-- The check on the paired codes of a record: slot by slot, track whether each player's marker
has appeared and, at each slot where the positions differ, the verdict of the match condition for
that slot; at the final group, require exactly one marker each and a true verdict. -/
private def chk : List (Bool × Bool) → Bool → Bool → Option Bool → Bool
  | (true, true) :: (pa, pb) :: (ma, mb) :: rest, mu, mv, vd =>
      !(mu && ma) && !(mv && mb) &&
        chk rest (mu || ma) (mv || mb) (if pa != pb then some (mu || mv || (!ma && mb)) else vd)
  | [(false, false), (fa, fb), (true, true)], mu, mv, vd =>
      (mu != fa) && (mv != fb) && vd == some true
  | _, _, _, _ => false

private theorem length_code (p w L : ℕ) : (code p w L).length = 3 * L + 3 := by
  simp only [code, List.length_append, List.length_flatMap, List.length_cons, List.length_nil]
  simp [List.sum_replicate, List.map_const']
  ring

/-- The slot groups of a pair of codes: for each slot, the two position bits and the two marker
bits. -/
private def codeGroups (pu wu pv wv : ℕ) (ks : List ℕ) : List (Bool × Bool × Bool × Bool) :=
  ks.map fun j => (pu.testBit j, pv.testBit j, decide (wu = j), decide (wv = j))

/-- The paired bits of slot groups and a final group. -/
private def render (gs : List (Bool × Bool × Bool × Bool)) (fin : Bool × Bool) :
    List (Bool × Bool) :=
  gs.flatMap (fun g => [(true, true), (g.1, g.2.1), (g.2.2.1, g.2.2.2)]) ++
    [(false, false), fin, (true, true)]

/-- `chk` on rendered slot groups. -/
private def chkG : List (Bool × Bool × Bool × Bool) → Bool × Bool → Bool → Bool → Option Bool → Bool
  | [], fin, mu, mv, vd => (mu != fin.1) && (mv != fin.2) && vd == some true
  | g :: gs, fin, mu, mv, vd =>
      !(mu && g.2.2.1) && !(mv && g.2.2.2) &&
        chkG gs fin (mu || g.2.2.1) (mv || g.2.2.2)
          (if g.1 != g.2.1 then some (mu || mv || (!g.2.2.1 && g.2.2.2)) else vd)

private theorem chk_render (gs : List (Bool × Bool × Bool × Bool)) (fin : Bool × Bool)
    (mu mv : Bool)
    (vd : Option Bool) : chk (render gs fin) mu mv vd = chkG gs fin mu mv vd := by
  induction gs generalizing mu mv vd with
  | nil => obtain ⟨fa, fb⟩ := fin; simp [render, chk, chkG]
  | cons g gs ih =>
    obtain ⟨pa, pb, ma, mb⟩ := g
    simp only [render, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [chk, chkG, ih]

private theorem zip_code (pu wu pv wv L : ℕ) :
    List.zip (code pu wu L) (code pv wv L) =
      render (codeGroups pu wu pv wv (List.range L)) (decide (wu = L), decide (wv = L)) := by
  simp only [code, render, codeGroups]
  rw [List.zip_append (by simp [List.length_flatMap])]
  congr 1
  induction (List.range L) with
  | nil => rfl
  | cons j js ih => simp [List.flatMap_cons, ih]

/-- The verdict of the last differing slot among `ks`, starting from `vd`. -/
private def verdict (pu wu pv wv : ℕ) : List ℕ → Option Bool → Option Bool
  | [], vd => vd
  | j :: ks, vd => verdict pu wu pv wv ks
      (if pu.testBit j != pv.testBit j then
        some (decide (wu < j) || decide (wv < j) || (!decide (wu = j) && decide (wv = j)))
      else vd)

private theorem chkG_codeGroups {pu wu pv wv L : ℕ} (hwu : wu ≤ L) (hwv : wv ≤ L) :
    ∀ (n k : ℕ) (vd : Option Bool), k + n = L →
      chkG (codeGroups pu wu pv wv (List.range' k n)) (decide (wu = L), decide (wv = L))
        (decide (wu < k)) (decide (wv < k)) vd =
        (verdict pu wu pv wv (List.range' k n) vd == some true) := by
  intro n
  induction n with
  | zero =>
    intro k vd hk
    simp only [Nat.add_zero] at hk
    subst hk
    simp only [List.range'_zero, codeGroups, List.map_nil, chkG, verdict]
    have h1 : (decide (wu < k) != decide (wu = k)) = true := by
      rcases Nat.lt_or_ge wu k with h | h
      · simp [h, Nat.ne_of_lt h]
      · have : wu = k := le_antisymm hwu h
        simp [this]
    have h2 : (decide (wv < k) != decide (wv = k)) = true := by
      rcases Nat.lt_or_ge wv k with h | h
      · simp [h, Nat.ne_of_lt h]
      · have : wv = k := le_antisymm hwv h
        simp [this]
    simp [h1, h2]
  | succ n ih =>
    intro k vd hk
    rw [List.range'_succ]
    simp only [codeGroups, List.map_cons, chkG, verdict] at ih ⊢
    have hu : (!(decide (wu < k) && decide (wu = k))) = true := by
      by_cases h : wu = k <;> simp [h]
    have hv : (!(decide (wv < k) && decide (wv = k))) = true := by
      by_cases h : wv = k <;> simp [h]
    have hu' : (decide (wu < k) || decide (wu = k)) = decide (wu < k + 1) := by
      by_cases h : wu = k
      · simp [h]
      · simp only [h, decide_false, Bool.or_false]; congr 1; apply propext; omega
    have hv' : (decide (wv < k) || decide (wv = k)) = decide (wv < k + 1) := by
      by_cases h : wv = k
      · simp [h]
      · simp only [h, decide_false, Bool.or_false]; congr 1; apply propext; omega
    rw [hu, hv, hu', hv', Bool.true_and, Bool.true_and]
    exact ih (k + 1) _ (by omega)

private theorem verdict_eq {pu wu pv wv : ℕ} :
    ∀ (n k : ℕ) (vd : Option Bool), pu ^^^ pv < 2 ^ (k + n) →
      verdict pu wu pv wv (List.range' k n) vd =
        if k < Nat.size (pu ^^^ pv) then
          some (decide (wu < Nat.size (pu ^^^ pv) - 1) || decide (wv < Nat.size (pu ^^^ pv) - 1) ||
            (!decide (wu = Nat.size (pu ^^^ pv) - 1) && decide (wv = Nat.size (pu ^^^ pv) - 1)))
        else vd := by
  intro n
  induction n with
  | zero =>
    intro k vd hx
    have : Nat.size (pu ^^^ pv) ≤ k := Nat.size_le.mpr (by simpa using hx)
    simp [verdict, Nat.not_lt.mpr this]
  | succ n ih =>
    intro k vd hx
    rw [List.range'_succ, verdict,
      ih (k + 1) _ (by rw [show k + 1 + n = k + (n + 1) by omega]; exact hx)]
    set x := pu ^^^ pv with hxdef
    have htb : (pu.testBit k != pv.testBit k) = x.testBit k := by
      rw [hxdef, Nat.testBit_xor]
    rw [htb]
    by_cases h1 : k + 1 < Nat.size x
    · simp [h1, show k < Nat.size x by omega]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k < Nat.size x
      · have hk : k = Nat.size x - 1 := by omega
        have hbit : x.testBit k = true := by
          have h1 : 2 ^ k ≤ x := Nat.lt_size.mp h2
          have h2' : x < 2 ^ (k + 1) := Nat.size_le.mp (by omega)
          have hd : x / 2 ^ k = 1 :=
            Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ] at h2'; linarith)
          rw [Nat.testBit_eq_decide_div_mod_eq, hd]
          rfl
        rw [hbit]
        simp only [↓reduceIte, h2]
        rw [← hk]
      · have hbit : x.testBit k = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self x)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hbit, h2]

private theorem chk_code {pu wu pv wv L : ℕ} (hpu : pu < 2 ^ L) (hpv : pv < 2 ^ L) (hwu : wu ≤ L)
    (hwv : wv ≤ L) :
    chk (List.zip (code pu wu L) (code pv wv L)) false false none = true ↔
      pu ≠ pv ∧ MatchOk pu wu pv wv := by
  rw [zip_code, chk_render, List.range_eq_range']
  have h0 := chkG_codeGroups (pu := pu) (pv := pv) hwu hwv L 0 none (by omega)
  simp only [Nat.not_lt_zero, decide_false] at h0
  rw [h0, verdict_eq L 0 none (by simpa using Nat.xor_lt_two_pow hpu hpv)]
  set x := pu ^^^ pv with hx
  have hne : pu ≠ pv ↔ 0 < Nat.size x := by
    rw [Nat.size_pos, hx, Nat.pos_iff_ne_zero]
    constructor
    · intro h h'
      apply h
      apply Nat.eq_of_testBit_eq
      intro j
      have := congrArg (fun n => n.testBit j) h'
      simp only [Nat.testBit_xor, Nat.zero_testBit] at this
      revert this
      cases pu.testBit j <;> cases pv.testBit j <;> simp
    · intro h h'
      apply h
      rw [h', Nat.xor_self]
  by_cases hs : 0 < Nat.size x
  · have hm : meet pu pv = Nat.size x - 1 + 1 := by change Nat.size x = _; omega
    simp only [hs, ↓reduceIte, beq_iff_eq, Option.some.injEq, hne, true_and]
    unfold MatchOk
    rw [hm]
    set h := Nat.size x - 1
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  · simp only [hs, ↓reduceIte, hne, false_and, iff_false]
    simp

private theorem chk_structure (z : List (Bool × Bool)) (mu mv : Bool) (vd : Option Bool)
    (h : chk z mu mv vd = true) : ∃ gs fin, z = render gs fin ∧ chkG gs fin mu mv vd = true := by
  induction z, mu, mv, vd using chk.induct with
  | case1 pa pb ma mb rest mu mv vd ih =>
    rw [chk] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨gs, fin, rfl, hg⟩ := ih h3
    refine ⟨(pa, pb, ma, mb) :: gs, fin, by simp [render], ?_⟩
    rw [chkG]
    simp only [Bool.and_eq_true]
    exact ⟨⟨h1, h2⟩, hg⟩
  | case2 fa fb mu mv vd =>
    refine ⟨[], (fa, fb), by simp [render], ?_⟩
    rw [chk] at h
    simpa [chkG] using h
  | case3 z mu mv vd h1 h2 =>
    rw [chk] at h
    · exact absurd h (by simp)
    · exact h1
    · exact h2

private theorem chkG_count (gs : List (Bool × Bool × Bool × Bool)) (fin : Bool × Bool)
    (mu mv : Bool)
    (vd : Option Bool) (h : chkG gs fin mu mv vd = true) :
    (gs.map (·.2.2.1) ++ [fin.1]).count true = (if mu then 0 else 1) ∧
      (gs.map (·.2.2.2) ++ [fin.2]).count true = (if mv then 0 else 1) := by
  induction gs generalizing mu mv vd with
  | nil =>
    obtain ⟨fa, fb⟩ := fin
    simp only [chkG, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, -⟩ := h
    cases mu <;> cases fa <;> cases mv <;> cases fb <;> simp_all
  | cons g gs ih =>
    obtain ⟨pa, pb, ma, mb⟩ := g
    simp only [chkG, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih _ _ _ h3
    simp only [List.map_cons, List.cons_append, List.count_cons]
    refine ⟨?_, ?_⟩
    · cases mu <;> cases ma <;> simp_all
    · cases mv <;> cases mb <;> simp_all

private theorem eq_map_idxOf (l : List Bool) (h : l.count true = 1) :
    l = (List.range l.length).map (fun j => decide (l.idxOf true = j)) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases b with
    | true =>
      have h0 : l.count true = 0 := by simpa using h
      have hall : ∀ x ∈ l, x = false := by
        intro x hx
        cases x
        · rfl
        · exact absurd (List.count_pos_iff.mpr hx) (by omega)
      apply List.ext_getElem (by simp)
      intro j h1 h2
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          List.idxOf_cons_self]
        simp only [List.length_cons] at h1
        have := hall _ (List.getElem_mem (by omega : j < l.length))
        simp [this]
    | false =>
      have h1 : l.count true = 1 := by simpa using h
      have ih' := ih h1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      have hidx : (false :: l).idxOf true = l.idxOf true + 1 := by
        simp
      cases j with
      | zero => simp [hidx]
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, hidx]
        simp only [List.length_cons] at hj1
        have e := List.getElem_of_eq ih' (by omega : j < l.length)
        simp only [List.getElem_map, List.getElem_range] at e
        rw [e]
        simp

/-- The number with binary digits `l`, least significant first. -/
private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNat l

private theorem testBit_bitsToNat (l : List Bool) (j : ℕ) :
    (bitsToNat l).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp [bitsToNat]
  | cons b l ih =>
    cases j with
    | zero => cases b <;> simp [bitsToNat, Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (bitsToNat (b :: l)) / 2 = bitsToNat l := by
        cases b <;> simp [bitsToNat]; omega
      rw [this, ih]
      simp

private theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih => cases b <;> simp [bitsToNat, pow_succ] <;> omega

private theorem map_testBit_bitsToNat (l : List Bool) :
    (List.range l.length).map (fun j => (bitsToNat l).testBit j) = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [testBit_bitsToNat, List.getElem?_eq_getElem h2]

/-- A check that passes is the paired codes of two players with the same number of slots. -/
private theorem chk_sound (z : List (Bool × Bool)) (h : chk z false false none = true) :
    ∃ L pu wu pv wv, pu < 2 ^ L ∧ pv < 2 ^ L ∧ wu ≤ L ∧ wv ≤ L ∧
      z = List.zip (code pu wu L) (code pv wv L) := by
  obtain ⟨gs, fin, rfl, hg⟩ := chk_structure z false false none h
  obtain ⟨cu, cv⟩ := chkG_count gs fin false false none hg
  simp only [Bool.false_eq_true, ↓reduceIte] at cu cv
  set L := gs.length
  let pu := bitsToNat (gs.map (·.1))
  let pv := bitsToNat (gs.map (·.2.1))
  let wu := (gs.map (·.2.2.1) ++ [fin.1]).idxOf true
  let wv := (gs.map (·.2.2.2) ++ [fin.2]).idxOf true
  have hwu : wu ≤ L := by
    have : wu < (gs.map (·.2.2.1) ++ [fin.1]).length :=
      List.idxOf_lt_length_of_mem (List.count_pos_iff.mp (by omega))
    simpa [L] using this
  have hwv : wv ≤ L := by
    have : wv < (gs.map (·.2.2.2) ++ [fin.2]).length :=
      List.idxOf_lt_length_of_mem (List.count_pos_iff.mp (by omega))
    simpa [L] using this
  have eu := eq_map_idxOf _ cu
  have ev := eq_map_idxOf _ cv
  simp only [List.length_append, List.length_map, List.length_singleton] at eu ev
  rw [List.range_succ, List.map_append] at eu ev
  simp only [List.map_singleton] at eu ev
  have eu1 := List.append_inj_left' eu (by simp)
  have eu2 := List.append_inj_right' eu (by simp)
  have ev1 := List.append_inj_left' ev (by simp)
  have ev2 := List.append_inj_right' ev (by simp)
  have hpa := map_testBit_bitsToNat (gs.map (·.1))
  have hpb := map_testBit_bitsToNat (gs.map (·.2.1))
  simp only [List.length_map] at hpa hpb
  refine ⟨L, pu, wu, pv, wv, by simpa using bitsToNat_lt (gs.map (·.1)),
    by simpa using bitsToNat_lt (gs.map (·.2.1)), hwu, hwv, ?_⟩
  rw [zip_code]
  have hgs : gs = codeGroups pu wu pv wv (List.range L) := by
    apply List.ext_getElem (by simp [codeGroups, L])
    intro j h1 h2
    have c1 := List.getElem_of_eq hpa (by simpa [L] using h1)
    have c2 := List.getElem_of_eq hpb (by simpa [L] using h1)
    have c3 := List.getElem_of_eq eu1 (by simpa [L] using h1)
    have c4 := List.getElem_of_eq ev1 (by simpa [L] using h1)
    simp only [List.getElem_map, List.getElem_range] at c1 c2 c3 c4
    simp only [codeGroups, List.getElem_map, List.getElem_range]
    exact Prod.ext c1.symm (Prod.ext c2.symm (Prod.ext c3 c4))
  have hfin : fin = (decide (wu = L), decide (wv = L)) := by
    obtain ⟨fa, fb⟩ := fin
    simp only [List.singleton_inj] at eu2 ev2
    simp only [Prod.mk.injEq]
    exact ⟨eu2, ev2⟩
  rw [hgs, hfin]

/-! ### Champion codes -/

/-- The check on the champion's code: slot groups `true, p, false`, then `false, true, true`. -/
private def champ : List Bool → Bool
  | true :: _ :: false :: rest => champ rest
  | [false, true, true] => true
  | _ => false

private theorem champ_code (p L : ℕ) : champ (code p L L) = true := by
  suffices h : ∀ k n, k + n = L →
      champ ((List.range' k n).flatMap (fun j => [true, p.testBit j, decide (L = j)]) ++
        [false, true, true]) = true by
    simpa [code, List.range_eq_range'] using h 0 L (by omega)
  intro k n
  induction n generalizing k with
  | zero => intro _; simp [champ]
  | succ n ih =>
    intro hk
    rw [List.range'_succ, List.flatMap_cons]
    have hne : decide (L = k) = false := by simp; omega
    simp only [hne, List.cons_append, List.nil_append, champ]
    exact ih (k + 1) (by omega)

private theorem champ_sound (z : List Bool) (h : champ z = true) :
    ∃ L p, p < 2 ^ L ∧ z = code p L L := by
  induction z using champ.induct with
  | case1 b rest ih =>
    rw [champ] at h
    obtain ⟨L, p, hp, rfl⟩ := ih h
    refine ⟨L + 1, (if b then 1 else 0) + 2 * p, ?_, ?_⟩
    · cases b <;> simp [pow_succ] <;> omega
    · have h0 : ((if b then 1 else 0) + 2 * p).testBit 0 = b := by
        cases b <;> simp [Nat.testBit_zero]
      have hs : ∀ j, ((if b then 1 else 0) + 2 * p).testBit (j + 1) = p.testBit j := by
        intro j
        rw [Nat.testBit_succ]
        congr 1
        cases b <;> simp; omega
      simp only [code, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, h0, hs,
        Nat.succ_ne_zero, decide_false, List.cons_append, List.nil_append]
      simp
  | case2 => exact ⟨0, 0, by norm_num, by simp [code]⟩
  | case3 z h1 h2 =>
    unfold champ at h
    split at h <;> simp_all

/-! ### Values of codes -/

private theorem getLast_code (p w L : ℕ) : (code p w L).getLast? = some true := by
  simp [code, List.getLast?_append]

private theorem encode_decode_of_getLast {l : List Bool} (h : l.getLast? = some true) :
    Computability.encodeNat (Computability.decodeNat l) = l := by
  rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp [Cslib.Complexity.FramedCNF.normalizeNat, h]

private theorem decodeNat_inj_of_getLast {l l' : List Bool} (h : l.getLast? = some true)
    (h' : l'.getLast? = some true)
    (he : Computability.decodeNat l = Computability.decodeNat l') : l = l' := by
  rw [← encode_decode_of_getLast h, ← encode_decode_of_getLast h', he]

private theorem size_decodeNat_of_getLast {l : List Bool} (h : l.getLast? = some true) :
    Nat.size (Computability.decodeNat l) = l.length := by
  conv_rhs => rw [← encode_decode_of_getLast h]
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]

private theorem decodeNat_code_lt_iff (p w L K : ℕ) :
    Computability.decodeNat (code p w L) < 2 ^ K ↔ 3 * L + 3 ≤ K := by
  rw [← Nat.size_le, size_decodeNat_of_getLast (getLast_code p w L), length_code]

private theorem decodeNat_code_pos (p w L : ℕ) : 0 < Computability.decodeNat (code p w L) := by
  rw [← Nat.size_pos, size_decodeNat_of_getLast (getLast_code p w L), length_code]
  omega

private theorem getElem_flatMap_three (f : ℕ → List Bool) (hf : ∀ j, (f j).length = 3) :
    ∀ (L j i : ℕ) (_hj : j < L) (hi : i < 3) (h : 3 * j + i < ((List.range L).flatMap f).length),
      ((List.range L).flatMap f)[3 * j + i] = (f j)[i]'(by rw [hf]; exact hi) := by
  intro L
  induction L with
  | zero => intro j i hj; omega
  | succ L ih =>
    intro j i hj hi h
    have hlen : ((List.range L).flatMap f).length = 3 * L := by
      simp [List.length_flatMap, hf, List.sum_replicate, List.map_const']; ring
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h ⊢
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [List.getElem_append_left (by omega)]
      exact ih j i hjL hi (by omega)
    · have hjeq : j = L := by omega
      subst hjeq
      rw [List.getElem_append_right (by omega)]
      congr 1
      omega

private theorem code_getElem_pos (p w L j : ℕ) (hj : j < L) :
    (code p w L)[3 * j + 1]'(by rw [length_code]; omega) = p.testBit j := by
  have hlen : ((List.range L).flatMap fun j => [true, p.testBit j, decide (w = j)]).length =
      3 * L := by
    simp [List.length_flatMap, List.sum_replicate, List.map_const']; ring
  simp only [code]
  rw [List.getElem_append_left (by rw [hlen]; omega)]
  rw [getElem_flatMap_three _ (fun _ => rfl) L j 1 hj (by omega)]
  rfl

private theorem code_getElem_mark (p w L j : ℕ) (hj : j < L) :
    (code p w L)[3 * j + 2]'(by rw [length_code]; omega) = decide (w = j) := by
  have hlen : ((List.range L).flatMap fun j => [true, p.testBit j, decide (w = j)]).length =
      3 * L := by
    simp [List.length_flatMap, List.sum_replicate, List.map_const']; ring
  simp only [code]
  rw [List.getElem_append_left (by rw [hlen]; omega)]
  rw [getElem_flatMap_three _ (fun _ => rfl) L j 2 hj (by omega)]
  rfl

private theorem code_getElem_final (p w L : ℕ) :
    (code p w L)[3 * L + 1]'(by rw [length_code]; omega) = decide (w = L) := by
  simp only [code]
  have hlen : ((List.range L).flatMap fun j => [true, p.testBit j, decide (w = j)]).length =
      3 * L := by
    simp [List.length_flatMap, List.sum_replicate, List.map_const']; ring
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private theorem code_inj {p w L p' w' L' : ℕ} (hp : p < 2 ^ L) (hp' : p' < 2 ^ L') (hw : w ≤ L)
    (hw' : w' ≤ L') (h : code p w L = code p' w' L') : p = p' ∧ w = w' ∧ L = L' := by
  have hL : L = L' := by
    have := congrArg List.length h
    rw [length_code, length_code] at this
    omega
  subst hL
  have hpos : ∀ j < L, p.testBit j = p'.testBit j := by
    intro j hj
    rw [← code_getElem_pos p w L j hj, ← code_getElem_pos p' w' L j hj]
    simp only [h]
  have hmark : ∀ j ≤ L, decide (w = j) = decide (w' = j) := by
    intro j hj
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [← code_getElem_mark p w L j hjL, ← code_getElem_mark p' w' L j hjL]
      simp only [h]
    · have hjeq : j = L := by omega
      subst hjeq
      rw [← code_getElem_final p w j, ← code_getElem_final p' w' j]
      simp only [h]
  refine ⟨?_, ?_, rfl⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    rcases Nat.lt_or_ge j L with hj | hj
    · exact hpos j hj
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hj)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp' (Nat.pow_le_pow_right (by norm_num) hj))]
  · have := hmark w hw
    simp at this
    exact this.symm

/-! ### Complete tournaments -/

private theorem complete_of_length {N : ℕ} {P : List (ℕ × ℕ)} (hnd : P.Nodup)
    (hrec : ∀ e ∈ P, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ P)
    (hlen : P.length = (Cslib.Complexity.Karp.pairs N).length) :
    ∀ j < N, ∀ k < N, j ≠ k → (j, k) ∈ P ∨ (k, j) ∈ P := by
  let f : ℕ × ℕ → ℕ × ℕ := fun e => (min e.1 e.2, max e.1 e.2)
  have hsub : P.map f ⊆ Cslib.Complexity.Karp.pairs N := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2, h3, -⟩ := hrec e he
    rw [Cslib.Complexity.Karp.mem_pairs]
    omega
  have hinj : (P.map f).Nodup := by
    apply hnd.map_on
    intro e he e' he' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨-, -, hne, hrev⟩ := hrec e he
    obtain ⟨-, -, hne', -⟩ := hrec e' he'
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> rcases Nat.lt_or_gt_of_ne hne' with h' | h'
    · exact Prod.ext (by omega) (by omega)
    · exfalso; apply hrev
      have : e' = (e.2, e.1) := Prod.ext (by omega) (by omega)
      exact this ▸ he'
    · exfalso; apply hrev
      have : e' = (e.2, e.1) := Prod.ext (by omega) (by omega)
      exact this ▸ he'
    · exact Prod.ext (by omega) (by omega)
  have hperm : (P.map f).Perm (Cslib.Complexity.Karp.pairs N) :=
    (hinj.subperm hsub).perm_of_length_le (by rw [List.length_map, hlen])
  intro j hj k hk hjk
  have hm : (min j k, max j k) ∈ Cslib.Complexity.Karp.pairs N := by
    rw [Cslib.Complexity.Karp.mem_pairs]; omega
  obtain ⟨e, he, hfe⟩ := List.mem_map.mp (hperm.symm.subset hm)
  simp only [f, Prod.mk.injEq] at hfe
  obtain ⟨-, -, hne, -⟩ := hrec e he
  rcases Nat.lt_or_gt_of_ne hjk with h | h <;> rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · left; have : e = (j, k) := Prod.ext (by omega) (by omega)
    exact this ▸ he
  · right; have : e = (k, j) := Prod.ext (by omega) (by omega)
    exact this ▸ he
  · right; have : e = (k, j) := Prod.ext (by omega) (by omega)
    exact this ▸ he
  · left; have : e = (j, k) := Prod.ext (by omega) (by omega)
    exact this ▸ he

private theorem length_of_complete {N : ℕ} {P : List (ℕ × ℕ)} (hnd : P.Nodup)
    (hrec : ∀ e ∈ P, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ P)
    (hcomp : ∀ j < N, ∀ k < N, j ≠ k → (j, k) ∈ P ∨ (k, j) ∈ P) :
    P.length = (Cslib.Complexity.Karp.pairs N).length := by
  let f : ℕ × ℕ → ℕ × ℕ := fun e => (min e.1 e.2, max e.1 e.2)
  have hsub : P.map f ⊆ Cslib.Complexity.Karp.pairs N := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2, h3, -⟩ := hrec e he
    rw [Cslib.Complexity.Karp.mem_pairs]
    omega
  have hinj : (P.map f).Nodup := by
    apply hnd.map_on
    intro e he e' he' hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨-, -, hne, hrev⟩ := hrec e he
    obtain ⟨-, -, hne', -⟩ := hrec e' he'
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> rcases Nat.lt_or_gt_of_ne hne' with h' | h'
    · exact Prod.ext (by omega) (by omega)
    · exfalso; apply hrev
      have : e' = (e.2, e.1) := Prod.ext (by omega) (by omega)
      exact this ▸ he'
    · exfalso; apply hrev
      have : e' = (e.2, e.1) := Prod.ext (by omega) (by omega)
      exact this ▸ he'
    · exact Prod.ext (by omega) (by omega)
  have hsup : Cslib.Complexity.Karp.pairs N ⊆ P.map f := by
    intro q hq
    obtain ⟨j, k⟩ := q
    rw [Cslib.Complexity.Karp.mem_pairs] at hq
    rcases hcomp j (by omega) k hq.2 (by omega) with h | h
    · exact List.mem_map.mpr ⟨(j, k), h, by simp only [f]; congr 1 <;> omega⟩
    · exact List.mem_map.mpr ⟨(k, j), h, by simp only [f]; congr 1 <;> omega⟩
  have h1 := (hinj.subperm hsub).length_le
  have h2 := ((Cslib.Complexity.Karp.pairs_nodup N).subperm hsup).length_le
  rw [List.length_map] at h1 h2
  omega

/-! ### Interleaved bit strings -/

/-- The consecutive pairs of a bit string; an unpaired last bit `a` gives `(a, !a)`. -/
private def pairUp : List Bool → List (Bool × Bool)
  | a :: b :: rest => (a, b) :: pairUp rest
  | [a] => [(a, !a)]
  | [] => []

/-- The bits at even positions. -/
private def evens : List Bool → List Bool
  | a :: _ :: rest => a :: evens rest
  | [a] => [a]
  | [] => []

/-- The bits at odd positions. -/
private def odds : List Bool → List Bool
  | _ :: b :: rest => b :: odds rest
  | _ => []

/-- The interleaving `a₀ b₀ a₁ b₁ …` of two bit strings. -/
private def interleave : List Bool → List Bool → List Bool
  | a :: as, b :: bs => a :: b :: interleave as bs
  | _, _ => []

private theorem pairUp_interleave (a b : List Bool) : pairUp (interleave a b) = List.zip a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x as ih => cases b with
    | nil => rfl
    | cons y bs => simp [interleave, pairUp, ih]

private theorem evens_interleave (a b : List Bool) (h : a.length = b.length) :
    evens (interleave a b) = a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x as ih => cases b with
    | nil => simp at h
    | cons y bs => simp only [interleave, evens, ih bs (by simpa using h)]

private theorem odds_interleave (a b : List Bool) (h : a.length = b.length) :
    odds (interleave a b) = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y bs => simp at h
  | cons x as ih => cases b with
    | nil => simp at h
    | cons y bs => simp only [interleave, odds, ih bs (by simpa using h)]

private theorem evens_odds_of_pairUp (z : List Bool) :
    ∀ (a b : List Bool), pairUp z = List.zip a b → a.length = b.length →
      a.getLast? = b.getLast? → evens z = a ∧ odds z = b := by
  induction z using pairUp.induct with
  | case1 x y rest ih =>
    intro a b h hl hlast
    cases a with
    | nil => simp [pairUp] at h
    | cons a0 as => cases b with
      | nil => simp at hl
      | cons b0 bs =>
        simp only [pairUp, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        have hl' : as.length = bs.length := by simpa using hl
        rcases eq_or_ne as [] with ha | ha
        · subst ha
          have : bs = [] := List.length_eq_zero_iff.mp hl'.symm
          subst this
          rw [List.zip_nil_left] at h
          cases rest with
          | nil => simp [evens, odds]
          | cons r rs => cases rs <;> simp [pairUp] at h
        · have hb : bs ≠ [] := by
            intro hb; subst hb
            exact ha (List.length_eq_zero_iff.mp (by simpa using hl'))
          have hlast' : as.getLast? = bs.getLast? := by
            obtain ⟨a1, as1, rfl⟩ := List.exists_cons_of_ne_nil ha
            obtain ⟨b1, bs1, rfl⟩ := List.exists_cons_of_ne_nil hb
            simpa only [List.getLast?_cons_cons] using hlast
          obtain ⟨e1, e2⟩ := ih as bs h hl' hlast'
          simp [evens, odds, e1, e2]
  | case2 x =>
    intro a b h hl hlast
    cases a with
    | nil => simp [pairUp] at h
    | cons a0 as => cases b with
      | nil => simp at hl
      | cons b0 bs =>
        simp only [pairUp, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        have hl' : as.length = bs.length := by simpa using hl
        have : as = [] := by
          rcases as with _ | ⟨a1, as⟩
          · rfl
          · rcases bs with _ | ⟨b1, bs⟩
            · simp at hl'
            · simp at h
        subst this
        have : bs = [] := List.length_eq_zero_iff.mp hl'.symm
        subst this
        simp at hlast
  | case3 =>
    intro a b h hl hlast
    have ha : a = [] ∨ b = [] := by
      rcases a with _ | ⟨a0, as⟩
      · left; rfl
      · rcases b with _ | ⟨b0, bs⟩
        · right; rfl
        · simp [pairUp] at h
    rcases ha with rfl | rfl
    · have : b = [] := List.length_eq_zero_iff.mp hl.symm
      subst this; simp [evens, odds]
    · have : a = [] := List.length_eq_zero_iff.mp hl
      subst this; simp [evens, odds]

/-- A record check that passes is the interleaving of two codes with the same number of slots,
of different positions, satisfying the match condition. -/
private theorem chkBits_sound (z : List Bool) (h : chk (pairUp z) false false none = true) :
    ∃ L pu wu pv wv, pu < 2 ^ L ∧ pv < 2 ^ L ∧ wu ≤ L ∧ wv ≤ L ∧
      evens z = code pu wu L ∧ odds z = code pv wv L ∧ pu ≠ pv ∧ MatchOk pu wu pv wv := by
  obtain ⟨L, pu, wu, pv, wv, hpu, hpv, hwu, hwv, hz⟩ := chk_sound _ h
  obtain ⟨e1, e2⟩ := evens_odds_of_pairUp z _ _ hz (by rw [length_code, length_code])
    (by rw [getLast_code, getLast_code])
  rw [hz] at h
  obtain ⟨hne, hm⟩ := (chk_code hpu hpv hwu hwv).mp h
  exact ⟨L, pu, wu, pv, wv, hpu, hpv, hwu, hwv, e1, e2, hne, hm⟩

/-! ### The check on decoded data -/

open GraphColoring.Verification in
/-- The check on decoded data: `c`, `P` and `s` from the instance, `r` the length of the instance
after its first field and `m` its length, `cs` the champion's code and `I` the interleaved codes
of the records. -/
private noncomputable def okD (c : ℕ) (P : List (ℕ × ℕ)) (s r m : ℕ) (cs : List Bool)
    (I : List (List Bool)) : Bool :=
  let N := 2 ^ min c r
  (P.length == (Cslib.Complexity.Karp.pairs (min N (2 * P.length + 2))).length) &&
    ok N (2 * N) P (P.map fun e => (2 * e.1 + 1, 2 * e.2 + 1)) &&
    (if c = 0 then s == 0 else ok N 2 [(s, s ^^^ 1)] [(0, 1)]) &&
    ok (2 ^ (m + 4)) (2 ^ (3 * min c r + 3))
      (P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5)) ++ P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4)) ++
        [(8 * s + 4, 6)])
      (I.map (fun z => (Computability.decodeNat (evens z), 0)) ++
        I.map (fun z => (0, Computability.decodeNat (odds z))) ++
        [(Computability.decodeNat cs, 0)]) &&
    I.all (fun z => chk (pairUp z) false false none) && champ cs

open GraphColoring.Verification in
/-- Two records of a passing certificate that share an endpoint give it the same color. -/
private theorem consistent {n K : ℕ} {es cs : List (ℕ × ℕ)} (h : ok n K es cs = true) {r t : Rec}
    (hr : r ∈ recs es cs) (ht : t ∈ recs es cs) :
    (r.1 = t.1 → r.2.2.1 = t.2.2.1) ∧ (r.1 = t.2.1 → r.2.2.1 = t.2.2.2) ∧
      (r.2.1 = t.1 → r.2.2.2 = t.2.2.1) ∧ (r.2.1 = t.2.1 → r.2.2.2 = t.2.2.2) := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hs⟩, hp⟩ := h
  by_cases hrt : r = t
  · subst hrt
    have := (single_iff n K r).1 (hs r hr)
    exact ⟨fun _ => rfl, fun h' => absurd h' this.2.2.2.2.1,
      fun h' => absurd h'.symm this.2.2.2.2.1,
      fun _ => rfl⟩
  · have := (pairOk_iff r t).1 (pairOk_of_mem hp hr ht hrt)
    exact this.2.2

private theorem two_mul_add_two_lt_pow (k : ℕ) (hk : 1 ≤ k) : 2 * k + 2 < 2 ^ (6 * k + 1) := by
  have := Nat.lt_two_pow_self (n := 6 * k + 1)
  omega

private theorem length_pairs_eq (n : ℕ) :
    2 * (Cslib.Complexity.Karp.pairs n).length = n * (n - 1) :=
  Cslib.Complexity.Karp.two_mul_length_pairs n

open GraphColoring.Verification in
/-- A passing check on decoded data gives a well-formed instance under which some seeding makes
`i*` win. -/
private theorem feasible_of_okD {c : ℕ} {P : List (ℕ × ℕ)} {s r m : ℕ} {cs : List Bool}
    {I : List (List Bool)} (hr : 6 * P.length + 1 ≤ r) (h : okD c P s r m cs I = true) :
    WellFormed (c, P, s) ∧ BalancedKnockoutTournamentFixingFeasible (c, P, s) := by
  simp only [okD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hkg, hB⟩, hstar⟩, hA⟩, hS1⟩, hch⟩ := h
  -- the bracket size
  have hNle : 2 ^ min c r ≤ 2 * P.length + 2 := by
    by_contra hlt
    rw [min_eq_right (by omega)] at hkg
    have := length_pairs_eq (2 * P.length + 2)
    rw [← hkg] at this
    have h2 : (2 * P.length + 2) * (2 * P.length + 2 - 1) =
        (2 * P.length + 2) * (2 * P.length + 1) := by
      congr 1
    nlinarith
  rw [min_eq_left hNle] at hkg
  have hcr : c ≤ r := by
    by_contra hcr
    rw [min_eq_right (by omega)] at hNle hkg
    rcases Nat.eq_zero_or_pos P.length with h0 | h0
    · rw [h0] at hNle hkg hr
      have : r = 1 := by
        have h2 : 2 ^ r ≤ 2 ^ 1 := by simpa using hNle
        have := (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
        omega
      subst this
      have := length_pairs_eq (2 ^ 1)
      rw [← hkg] at this
      norm_num at this
    · have h1 : 2 ^ (6 * P.length + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      have := two_mul_add_two_lt_pow P.length h0
      omega
  rw [min_eq_left hcr] at hNle hkg hB hstar hA
  set N := 2 ^ c with hN
  -- well-formedness
  obtain ⟨⟨hnd, hrec⟩, -⟩ := sound hB
  have hcomp := complete_of_length hnd hrec hkg
  have hsN : s < N := by
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte, beq_iff_eq] at hstar
      simp [hN, hc, hstar]
    · simp only [hc, ↓reduceIte] at hstar
      obtain ⟨⟨-, hr'⟩, -⟩ := sound hstar
      exact (hr' (s, s ^^^ 1) (by simp)).1
  have hw : WellFormed (c, P, s) := ⟨hnd, hrec, hcomp, hsN⟩
  refine ⟨hw, ?_⟩
  -- the bracket with one player
  by_cases hc : c = 0
  · have hP : P = [] := by
      rcases P with _ | ⟨e, P⟩
      · rfl
      · exfalso
        obtain ⟨h1, h2, h3, -⟩ := hrec e (by simp)
        simp only [hN, hc, pow_zero] at h1 h2
        omega
    refine feasible_of_codes hw (fun _ => 0) (fun _ => 0) (fun u hu => by simp [hc])
      (fun u hu v hv _ => by simp only [hc, pow_zero] at hu hv; omega) (by simp [hc]) ?_
    intro e he
    simp [hP] at he
  -- the codes of the records
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc
  have hN2 : 2 ≤ N := by
    rw [hN]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA
  obtain ⟨⟨⟨hlA, -⟩, hsA⟩, hpA⟩ := hA
  have hlenI : I.length = P.length := by simp at hlA; omega
  have hS1' : ∀ j (hj : j < I.length), chk (pairUp I[j]) false false none = true := by
    intro j hj
    rw [List.all_eq_true] at hS1
    exact hS1 _ (List.getElem_mem hj)
  choose L pu wu pv wv hpu hpv hwu hwv he ho hne hm using fun j hj => chkBits_sound _ (hS1' j hj)
  have hok : ok (2 ^ (m + 4)) (2 ^ (3 * c + 3))
      (P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5)) ++ P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4)) ++
        [(8 * s + 4, 6)])
      (I.map (fun z => (Computability.decodeNat (evens z), 0)) ++
        I.map (fun z => (0, Computability.decodeNat (odds z))) ++
        [(Computability.decodeNat cs, 0)]) = true := by
    simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hlA, by simp⟩, hsA⟩, hpA⟩
  -- membership of the records
  set ES := P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5)) ++
    P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4)) ++
    [(8 * s + 4, 6)] with hES
  set CS := I.map (fun z => (Computability.decodeNat (evens z), 0)) ++
    I.map (fun z => (0, Computability.decodeNat (odds z))) ++
    [(Computability.decodeNat cs, 0)] with hCS
  have hmemR : ∀ (k : ℕ) (h₁ : k < ES.length) (h₂ : k < CS.length),
      (ES[k].1, ES[k].2, CS[k].1, CS[k].2) ∈ recs ES CS := by
    intro k h₁ h₂
    have hk : k < (recs ES CS).length := by simp [recs, h₁, h₂]
    have := List.getElem_mem hk
    simpa [recs, List.getElem_zipWith] using this
  have hr1 : ∀ j (hj : j < P.length), (8 * P[j].1 + 4, 8 * P[j].2 + 5,
      Computability.decodeNat (evens (I[j]'(by omega))), 0) ∈ recs ES CS := by
    intro j hj
    have h₁ : j < ES.length := by simp [hES]; omega
    have h₂ : j < CS.length := by simp [hCS]; omega
    have e₁ : ES[j] = (8 * P[j].1 + 4, 8 * P[j].2 + 5) := by
      simp only [hES]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    have e₂ : CS[j] = (Computability.decodeNat (evens (I[j]'(by omega))), 0) := by
      simp only [hCS]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    have := hmemR j h₁ h₂
    rw [e₁, e₂] at this
    exact this
  have hr2 : ∀ j (hj : j < P.length), (8 * P[j].1 + 5, 8 * P[j].2 + 4, 0,
      Computability.decodeNat (odds (I[j]'(by omega)))) ∈ recs ES CS := by
    intro j hj
    have h₁ : P.length + j < ES.length := by simp [hES]; omega
    have h₂ : P.length + j < CS.length := by simp [hCS]; omega
    have e₁ : ES[P.length + j] = (8 * P[j].1 + 5, 8 * P[j].2 + 4) := by
      simp only [hES]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp
    have e₂ : CS[P.length + j] = (0, Computability.decodeNat (odds (I[j]'(by omega)))) := by
      simp only [hCS]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp [hlenI]
    have := hmemR (P.length + j) h₁ h₂
    rw [e₁, e₂] at this
    exact this
  have hrc : (8 * s + 4, 6, Computability.decodeNat cs, 0) ∈ recs ES CS := by
    have h₁ : 2 * P.length < ES.length := by simp [hES]; omega
    have h₂ : 2 * P.length < CS.length := by simp [hCS]; omega
    have e₁ : ES[2 * P.length] = (8 * s + 4, 6) := by
      simp only [hES]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    have e₂ : CS[2 * P.length] = (Computability.decodeNat cs, 0) := by
      simp only [hCS]
      rw [List.getElem_append_right (by simp; omega)]
      simp
    have := hmemR (2 * P.length) h₁ h₂
    rw [e₁, e₂] at this
    exact this
  -- the code strings of players are consistent
  have hlast_e : ∀ j (hj : j < P.length), (evens (I[j]'(by omega))).getLast? = some true := by
    intro j hj; rw [he j (by omega)]; exact getLast_code _ _ _
  have hlast_o : ∀ j (hj : j < P.length), (odds (I[j]'(by omega))).getLast? = some true := by
    intro j hj; rw [ho j (by omega)]; exact getLast_code _ _ _
  obtain ⟨Lc, pc, hpc, hcs⟩ := champ_sound cs hch
  have hlast_c : cs.getLast? = some true := by rw [hcs]; exact getLast_code _ _ _
  have F1 : ∀ j (hj : j < P.length) j' (hj' : j' < P.length), P[j].1 = P[j'].1 →
      evens (I[j]'(by omega)) = evens (I[j']'(by omega)) := by
    intro j hj j' hj' heq
    apply decodeNat_inj_of_getLast (hlast_e j hj) (hlast_e j' hj')
    exact (consistent hok (hr1 j hj) (hr1 j' hj')).1 (by simp [heq])
  have F2 : ∀ j (hj : j < P.length) j' (hj' : j' < P.length), P[j].2 = P[j'].2 →
      odds (I[j]'(by omega)) = odds (I[j']'(by omega)) := by
    intro j hj j' hj' heq
    apply decodeNat_inj_of_getLast (hlast_o j hj) (hlast_o j' hj')
    exact (consistent hok (hr2 j hj) (hr2 j' hj')).2.2.2 (by simp [heq])
  have F3 : ∀ j (hj : j < P.length) j' (hj' : j' < P.length), P[j].1 = P[j'].2 →
      evens (I[j]'(by omega)) = odds (I[j']'(by omega)) := by
    intro j hj j' hj' heq
    apply decodeNat_inj_of_getLast (hlast_e j hj) (hlast_o j' hj')
    exact (consistent hok (hr1 j hj) (hr2 j' hj')).2.1 (by simp [heq])
  have F4 : ∀ j (hj : j < P.length), P[j].1 = s → evens (I[j]'(by omega)) = cs := by
    intro j hj heq
    apply decodeNat_inj_of_getLast (hlast_e j hj) hlast_c
    exact (consistent hok (hr1 j hj) hrc).1 (by simp [heq])
  have F5 : ∀ j (hj : j < P.length), P[j].2 = s → odds (I[j]'(by omega)) = cs := by
    intro j hj heq
    apply decodeNat_inj_of_getLast (hlast_o j hj) hlast_c
    exact (consistent hok (hr2 j hj) hrc).2.2.1 (by simp [heq])
  -- every player meets every other player in some record
  have hmeet : ∀ u < N, ∀ v < N, u ≠ v → ∃ j, ∃ hj : j < P.length,
      (P[j].1 = u ∧ P[j].2 = v) ∨ (P[j].1 = v ∧ P[j].2 = u) := by
    intro u hu v hv huv
    rcases hcomp u hu v hv huv with h' | h'
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h'
      exact ⟨j, hj, Or.inl ⟨by rw [hje], by rw [hje]⟩⟩
    · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h'
      exact ⟨j, hj, Or.inr ⟨by rw [hje], by rw [hje]⟩⟩
  have hplays : ∀ u < N, ∃ j, ∃ hj : j < P.length, P[j].1 = u ∨ P[j].2 = u := by
    intro u hu
    obtain ⟨j, hj, h'⟩ := hmeet u hu (if u = 0 then 1 else 0) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
    exact ⟨j, hj, by rcases h' with h' | h' <;> simp_all⟩
  -- the code string of a player
  let K : ℕ → List Bool := fun u =>
    if h : ∃ j, ∃ hj : j < P.length, P[j].1 = u then
      evens (I[h.choose]'(by have := h.choose_spec.1; omega))
    else if h' : ∃ j, ∃ hj : j < P.length, P[j].2 = u then
      odds (I[h'.choose]'(by have := h'.choose_spec.1; omega))
    else []
  have K1 : ∀ j (hj : j < P.length), K P[j].1 = evens (I[j]'(by omega)) := by
    intro j hj
    have hex : ∃ j', ∃ hj' : j' < P.length, P[j'].1 = P[j].1 := ⟨j, hj, rfl⟩
    simp only [K, hex, ↓reduceDIte]
    exact F1 _ hex.choose_spec.1 j hj hex.choose_spec.2
  have K2 : ∀ j (hj : j < P.length), K P[j].2 = odds (I[j]'(by omega)) := by
    intro j hj
    by_cases hex : ∃ j', ∃ hj' : j' < P.length, P[j'].1 = P[j].2
    · simp only [K, hex, ↓reduceDIte]
      exact F3 _ hex.choose_spec.1 j hj hex.choose_spec.2
    · have hex' : ∃ j', ∃ hj' : j' < P.length, P[j'].2 = P[j].2 := ⟨j, hj, rfl⟩
      simp only [K, hex, hex', ↓reduceDIte]
      exact F2 _ hex'.choose_spec.1 j hj hex'.choose_spec.2
  -- positions, win counts and slot counts of players
  have hKcode : ∀ u < N, ∃ p w l, p < 2 ^ l ∧ w ≤ l ∧ l ≤ c ∧ K u = code p w l := by
    intro u hu
    obtain ⟨j, hj, h'⟩ := hplays u hu
    have hbe : Computability.decodeNat (evens (I[j]'(by omega))) < 2 ^ (3 * c + 3) :=
      ((single_iff _ _ _).1 (hsA _ (hr1 j hj))).2.2.1
    have hbo : Computability.decodeNat (odds (I[j]'(by omega))) < 2 ^ (3 * c + 3) :=
      ((single_iff _ _ _).1 (hsA _ (hr2 j hj))).2.2.2.1
    rcases h' with h' | h'
    · rw [he j (by omega), decodeNat_code_lt_iff] at hbe
      refine ⟨pu j (by omega), wu j (by omega), L j (by omega), hpu _ _, hwu _ _, by omega, ?_⟩
      rw [← h', K1 j hj, he j (by omega)]
    · rw [ho j (by omega), decodeNat_code_lt_iff] at hbo
      refine ⟨pv j (by omega), wv j (by omega), L j (by omega), hpv _ _, hwv _ _, by omega, ?_⟩
      rw [← h', K2 j hj, ho j (by omega)]
  choose! pos wins Ls hposlt hwinsle hLsle hKeq using hKcode
  -- codes of the records
  have R1 : ∀ j (hj : j < P.length), pos P[j].1 = pu j (by omega) ∧ wins P[j].1 = wu j (by omega) ∧
      Ls P[j].1 = L j (by omega) := by
    intro j hj
    have hu : P[j].1 < N := (hrec _ (List.getElem_mem hj)).1
    have := (hKeq _ hu).symm.trans ((K1 j hj).trans (he j (by omega)))
    obtain ⟨a, b, c'⟩ := code_inj (hposlt _ hu) (hpu j _) (hwinsle _ hu) (hwu j _) this
    exact ⟨a, b, c'⟩
  have R2 : ∀ j (hj : j < P.length), pos P[j].2 = pv j (by omega) ∧ wins P[j].2 = wv j (by omega) ∧
      Ls P[j].2 = L j (by omega) := by
    intro j hj
    have hv : P[j].2 < N := (hrec _ (List.getElem_mem hj)).2.1
    have := (hKeq _ hv).symm.trans ((K2 j hj).trans (ho j (by omega)))
    obtain ⟨a, b, c'⟩ := code_inj (hposlt _ hv) (hpv j _) (hwinsle _ hv) (hwv j _) this
    exact ⟨a, b, c'⟩
  -- slot counts agree, so positions fill the bracket
  have hLeq : ∀ u < N, ∀ v < N, Ls u = Ls v := by
    intro u hu v hv
    by_cases huv : u = v
    · rw [huv]
    obtain ⟨j, hj, h'⟩ := hmeet u hu v hv huv
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, (R1 j hj).2.2, (R2 j hj).2.2]
    · rw [← h1, ← h2, (R1 j hj).2.2, (R2 j hj).2.2]
  have hinj : ∀ u < N, ∀ v < N, pos u = pos v → u = v := by
    intro u hu v hv hp
    by_contra huv
    obtain ⟨j, hj, h'⟩ := hmeet u hu v hv huv
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hne j (by omega)
      rw [← (R1 j hj).1, ← (R2 j hj).1, h1, h2, hp]
    · apply hne j (by omega)
      rw [← (R1 j hj).1, ← (R2 j hj).1, h1, h2, hp]
  have hLs : Ls s = c := by
    apply le_antisymm (hLsle s hsN)
    have hcard : (Finset.range N).card ≤ (Finset.range (2 ^ Ls s)).card := by
      apply Finset.card_le_card_of_injOn pos
      · intro u hu
        simp only [Finset.coe_range, Set.mem_Iio] at hu ⊢
        have := hposlt u hu
        rw [hLeq u hu s hsN] at this
        exact this
      · intro u hu v hv huv
        simp only [Finset.coe_range, Set.mem_Iio] at hu hv
        exact hinj u hu v hv huv
    simp only [Finset.card_range, hN] at hcard
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard
  have hwin : c ≤ wins s := by
    obtain ⟨j, hj, h'⟩ := hplays s hsN
    have hKs : K s = cs := by
      rcases h' with h' | h'
      · rw [← h', K1 j hj]; exact F4 j hj h'
      · rw [← h', K2 j hj]; exact F5 j hj h'
    have := (hKeq _ hsN).symm.trans (hKs.trans hcs)
    obtain ⟨-, hw', hl'⟩ := code_inj (hposlt _ hsN) hpc (hwinsle _ hsN) le_rfl this
    omega
  refine feasible_of_codes hw pos wins (fun u hu => ?_) hinj hwin ?_
  · have := hposlt u hu
    have hle : 2 ^ Ls u ≤ N := by rw [hN]; exact Nat.pow_le_pow_right (by norm_num) (hLsle u hu)
    change pos u < N
    omega
  · intro e he'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    rw [(R1 j hj).1, (R1 j hj).2.1, (R2 j hj).1, (R2 j hj).2.1]
    exact hm j (by rw [hlenI]; exact hj)

open GraphColoring.Verification in
private theorem recs_append {a b c d : List (ℕ × ℕ)} (h : a.length = c.length) :
    recs (a ++ b) (c ++ d) = recs a c ++ recs b d := by
  simp only [recs]
  exact List.zipWith_append h

open GraphColoring.Verification in
private theorem recs_map_map (P : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℕ × ℕ) :
    recs (P.map f) (P.map g) = P.map fun e => ((f e).1, (f e).2, (g e).1, (g e).2) := by
  induction P with
  | nil => rfl
  | cons e P ih => simp [recs, List.zipWith_cons_cons]

open GraphColoring.Verification in
/-- A well-formed instance under which some seeding makes `i*` win passes the check on decoded
data with the certificate built from the positions and win counts of that seeding. -/
private theorem okD_of_feasible {c : ℕ} {P : List (ℕ × ℕ)} {s r m : ℕ} (hcr : c ≤ r) (hcm : c ≤ m)
    (hw : WellFormed (c, P, s)) (hf : BalancedKnockoutTournamentFixingFeasible (c, P, s)) :
    ∃ pos wins : ℕ → ℕ, (∀ u < 2 ^ c, pos u < 2 ^ c) ∧ (∀ u, wins u ≤ c) ∧
      okD c P s r m (code (pos s) (wins s) c)
        (P.map fun e => interleave (code (pos e.1) (wins e.1) c) (code (pos e.2) (wins e.2) c)) =
        true := by
  obtain ⟨pos, wins, hlt, hinj, hle, hwin, hmatch⟩ := codes_of_feasible hw hf
  refine ⟨pos, wins, hlt, hle, ?_⟩
  obtain ⟨hnd, hrec, hcomp, hsN⟩ := hw
  simp only [] at hnd hrec hcomp hsN
  set N := 2 ^ c with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hlen := length_of_complete hnd hrec hcomp
  have h2len := length_pairs_eq N
  rw [← hlen] at h2len
  have hNle : N ≤ 2 * P.length + 2 := by
    rcases Nat.lt_or_ge N 2 with h | h
    · omega
    · have : N ≤ N * (N - 1) := Nat.le_mul_of_pos_right N (by omega)
      omega
  simp only [okD, min_eq_left hcr, ← hN, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [min_eq_left hNle]; exact hlen
  · -- the well-formedness check
    simp only [ok, Bool.and_eq_true, beq_iff_eq, List.length_map, Bool.or_eq_true, bne_iff_ne,
      ne_eq, List.all_eq_true, recs_map, true_and]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2, h3, -⟩ := hrec e he
      rw [single_iff]
      dsimp only
      refine ⟨h1, h2, by omega, by omega, h3, by omega⟩
    · rw [allPairs_iff, List.pairwise_map]
      refine (List.Nodup.pairwise_of_forall_ne hnd fun e he e' he' hne => ?_)
      rw [pairOk_iff]
      dsimp only
      obtain ⟨-, -, -, hrev⟩ := hrec e he
      refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => hrev ?_, fun h => by rw [h],
        fun h => by rw [h], fun h => by rw [h], fun h => by rw [h]⟩
      have : (e.2, e.1) = e' := Prod.ext h.2 h.1
      rw [this]; exact he'
  · -- the champion's partner
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte, beq_iff_eq]
      simp only [hc, pow_zero] at hN
      omega
    · simp only [hc, ↓reduceIte]
      have hN2 : 2 ≤ N := by
        rw [hN]; calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hs1 : single N 2 (s, s ^^^ 1, 0, 1) = true := by
        rw [single_iff]
        dsimp only
        have hx : s ^^^ 1 < N := by
          rw [hN]; exact Nat.xor_lt_two_pow (hN ▸ hsN) (by omega)
        have hne : s ≠ s ^^^ 1 := by
          intro h
          have := congrArg (fun n => n.testBit 0) h
          simp only [Nat.testBit_xor, Nat.testBit_one_zero, Bool.xor_true] at this
          cases hb : s.testBit 0 <;> simp [hb] at this
        exact ⟨hsN, hx, by norm_num, by norm_num, hne, by norm_num⟩
      simp [ok, recs, allPairs, hs1]
  · -- the code check
    set K : ℕ → List Bool := fun u => code (pos u) (wins u) c with hK
    set V : ℕ → ℕ := fun u => Computability.decodeNat (K u) with hV
    have hlenK : ∀ u, (K u).length = 3 * c + 3 := fun u => length_code _ _ _
    have hev : ∀ e : ℕ × ℕ, evens (interleave (K e.1) (K e.2)) = K e.1 :=
      fun e => evens_interleave _ _ (by rw [hlenK, hlenK])
    have hod : ∀ e : ℕ × ℕ, odds (interleave (K e.1) (K e.2)) = K e.2 :=
      fun e => odds_interleave _ _ (by rw [hlenK, hlenK])
    have hVlt : ∀ u, V u < 2 ^ (3 * c + 3) := fun u => (decodeNat_code_lt_iff _ _ _ _).mpr le_rfl
    have hVpos : ∀ u, 0 < V u := fun u => decodeNat_code_pos _ _ _
    have hpow : ∀ u < N, 8 * u + 7 < 2 ^ (m + 4) := by
      intro u hu
      have : 2 ^ c ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hcm
      have h16 : 2 ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
      omega
    have hCS : (P.map fun e => interleave (K e.1) (K e.2)).map
        (fun z => (Computability.decodeNat (evens z), 0)) = P.map fun e => (V e.1, 0) := by
      simp only [List.map_map, Function.comp_def, hev]
      rfl
    have hCS2 : (P.map fun e => interleave (K e.1) (K e.2)).map
        (fun z => (0, Computability.decodeNat (odds z))) = P.map fun e => (0, V e.2) := by
      simp only [List.map_map, Function.comp_def, hod]
      rfl
    rw [hCS, hCS2]
    have hR : recs (P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5)) ++
        P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4)) ++ [(8 * s + 4, 6)])
        (P.map (fun e => (V e.1, 0)) ++ P.map (fun e => (0, V e.2)) ++ [(V s, 0)]) =
        P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5, V e.1, 0)) ++
          P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4, 0, V e.2)) ++ [(8 * s + 4, 6, V s, 0)] := by
      rw [recs_append (by simp), recs_append (by simp), recs_map_map, recs_map_map]
      rfl
    unfold ok
    rw [hR]
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    refine ⟨⟨⟨by simp, Or.inr (by positivity)⟩, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
      rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | rfl
      · obtain ⟨h1, h2, -, -⟩ := hrec e he
        rw [single_iff]; dsimp only
        have := hpow _ h1; have := hpow _ h2; have := hVlt e.1; have := hVpos e.1
        refine ⟨by omega, by omega, by omega, by positivity, by omega, by omega⟩
      · obtain ⟨h1, h2, -, -⟩ := hrec e he
        rw [single_iff]; dsimp only
        have := hpow _ h1; have := hpow _ h2; have := hVlt e.2; have := hVpos e.2
        refine ⟨by omega, by omega, by positivity, by omega, by omega, by omega⟩
      · rw [single_iff]; dsimp only
        have := hpow _ hsN; have := hVlt s; have := hVpos s
        have h16 : 6 < 2 ^ (m + 4) := by
          calc 6 < 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
        refine ⟨by omega, h16, by omega, by positivity, by omega, by omega⟩
    · rw [allPairs_iff, List.pairwise_append, List.pairwise_append]
      refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_⟩
      · rw [List.pairwise_map]
        refine List.Nodup.pairwise_of_forall_ne hnd fun e he e' he' hne => ?_
        rw [pairOk_iff]; dsimp only
        refine ⟨fun h => hne (Prod.ext (by omega) (by omega)), fun h => by omega,
          fun h => by rw [show e.1 = e'.1 by omega], fun h => by omega, fun h => by omega,
          fun _ => rfl⟩
      · rw [List.pairwise_map]
        refine List.Nodup.pairwise_of_forall_ne hnd fun e he e' he' hne => ?_
        rw [pairOk_iff]; dsimp only
        refine ⟨fun h => hne (Prod.ext (by omega) (by omega)), fun h => by omega,
          fun _ => rfl, fun h => by omega, fun h => by omega,
          fun h => by rw [show e.2 = e'.2 by omega]⟩
      · intro a ha b hb
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
        rw [pairOk_iff]; dsimp only
        obtain ⟨-, -, -, hrev⟩ := hrec e he
        refine ⟨fun h => by omega, fun h => hrev ?_, fun h => by omega,
          fun h => by rw [show e.1 = e'.2 by omega], fun _ => rfl, fun h => by omega⟩
        have : (e.2, e.1) = e' := Prod.ext (by omega) (by omega)
        rw [this]; exact he'
      · intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        simp only [List.mem_append, List.mem_map] at ha
        rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · rw [pairOk_iff]; dsimp only
          refine ⟨fun h => by omega, fun h => by omega,
            fun h => by rw [show e.1 = s by omega], fun h => by omega, fun h => by omega,
            fun h => by omega⟩
        · rw [pairOk_iff]; dsimp only
          refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
            fun h => by rw [show e.2 = s by omega], fun h => by omega⟩
  · rw [List.all_eq_true]
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2, h3, -⟩ := hrec e he
    rw [pairUp_interleave, chk_code (hlt _ h1) (hlt _ h2) (hle _) (hle _)]
    exact ⟨fun h => h3 (hinj _ h1 _ h2 h), hmatch e he⟩
  · rw [hwin]; exact champ_code _ _

/-! ## The verifier on bit strings -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Framing -/

private theorem delimit_eq (l : List Bool) :
    delimit l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]

private theorem flatten_of_undelimitBlocksAux :
    ∀ (fuel : ℕ) (x : List Bool) (bs : List (List Bool)), undelimitBlocksAux fuel x = some bs →
      x = (bs.map delimit).flatten := by
  intro fuel
  induction fuel with
  | zero =>
    intro x bs h
    cases x with
    | nil => obtain rfl : bs = [] := by simpa [undelimitBlocksAux] using h.symm
             rfl
    | cons b x => simp [undelimitBlocksAux] at h
  | succ n ih =>
    intro x bs h
    cases x with
    | nil => obtain rfl : bs = [] := by simpa [undelimitBlocksAux] using h.symm
             rfl
    | cons b x =>
      simp only [undelimitBlocksAux] at h
      cases hu : undelimit (b :: x) with
      | none => rw [hu] at h; simp at h
      | some pr =>
        obtain ⟨p, r⟩ := pr
        rw [hu] at h
        simp only [Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨bs', hbs', rfl⟩ := h
        have := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [this, ih r bs' hbs']
        simp

private theorem flatten_of_undelimitBlocks {x : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks x = some bs) : x = (bs.map delimit).flatten :=
  flatten_of_undelimitBlocksAux _ _ _ h

/-! ### Re-encoding the records of an instance -/

/-- The bits of `l`, each preceded by `true`: the body of `delimit l`. -/
private def enc1 (l : List Bool) : List Bool := l.flatMap fun y => [true, y]

private theorem delimit_eq' (l : List Bool) : delimit l = enc1 l ++ [false] := delimit_eq l

@[simp] private theorem enc1_nil : enc1 [] = [] := rfl
@[simp] private theorem enc1_cons (y : Bool) (l : List Bool) :
    enc1 (y :: l) = true :: y :: enc1 l := rfl
private theorem enc1_append (l l' : List Bool) : enc1 (l ++ l') = enc1 l ++ enc1 l' := by
  simp [enc1, List.flatMap_append]

/-- One step of the record re-encoder with prefixes `a` and `b`. States: `0` expects the marker
of a record's first bit, `1` an inner marker or terminator, `2` the marker of a position bit,
`3` a position bit, `4` the marker of the next inner marker, `5` the marker of a bit of the second
field or the record's terminator, `6` a bit of the second field. -/
private def recStep (a b : List Bool) : Fin 7 → Bool → Fin 7 × List Bool
  | 0, true => (1, enc1 (enc1 a))
  | 0, false => (0, [])
  | 1, true => (2, [])
  | 1, false => (5, [true, false] ++ enc1 b)
  | 2, _ => (3, [])
  | 3, x => (4, [true, true, true, x])
  | 4, _ => (1, [])
  | 5, true => (6, [])
  | 5, false => (0, [false])
  | 6, x => (5, [true, x])

/-- The record re-encoder: each record frame `delimit (delimit p ++ r)` becomes
`delimit (delimit (a ++ p) ++ (b ++ r))`. -/
private def recT (a b : List Bool) : List Bool → List Bool := scan (recStep a b) (fun _ => []) 0

private theorem polyRecT (a b : List Bool) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (recT a b) :=
  polyScan _ _ _

private theorem recT_frame (a b p r rest : List Bool) :
    scan (recStep a b) (fun _ => []) 0 (delimit (delimit p ++ r) ++ rest) =
      delimit (delimit (a ++ p) ++ (b ++ r)) ++ scan (recStep a b) (fun _ => []) 0 rest := by
  have hr : ∀ r : List Bool, scan (recStep a b) (fun _ => []) 5 (enc1 r ++ false :: rest) =
      enc1 r ++ false :: scan (recStep a b) (fun _ => []) 0 rest := by
    intro r
    induction r with
    | nil => simp [scan, recStep]
    | cons y r ih => simp only [enc1_cons, List.cons_append, scan, recStep, ih, List.nil_append]
  have hp : ∀ p : List Bool, scan (recStep a b) (fun _ => []) 4
      (enc1 (enc1 p ++ false :: r) ++ false :: rest) =
      enc1 (enc1 p) ++ true :: false :: (enc1 b ++ (enc1 r ++
        false :: scan (recStep a b) (fun _ => []) 0 rest)) := by
    intro p
    induction p with
    | nil =>
      simp only [enc1_nil, List.nil_append, enc1_cons, List.cons_append, scan, recStep]
      rw [hr]
    | cons y p ih =>
      simp only [enc1_cons, List.cons_append, scan, recStep, List.nil_append, ih]
  have hstart : ∀ t : List Bool, scan (recStep a b) (fun _ => []) 0 (true :: t) =
      enc1 (enc1 a) ++ scan (recStep a b) (fun _ => []) 4 (true :: t) := by
    intro t; simp [scan, recStep]
  rw [delimit_eq' (delimit p ++ r), delimit_eq' p, delimit_eq' (delimit (a ++ p) ++ (b ++ r)),
    delimit_eq' (a ++ p)]
  have hne : ∃ t, enc1 (enc1 p ++ [false] ++ r) ++ [false] ++ rest = true :: t := by
    cases p <;> simp [enc1]
  obtain ⟨t, ht⟩ := hne
  rw [ht, hstart, ← ht]
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hp ⊢
  rw [hp]
  simp [enc1_append, List.append_assoc]

private theorem recT_blocks (a b : List Bool) :
    ∀ (bs : List (List Bool × List Bool)),
      recT a b ((bs.map fun pr => delimit (delimit pr.1 ++ pr.2)).flatten) =
        (bs.map fun pr => delimit (delimit (a ++ pr.1) ++ (b ++ pr.2))).flatten := by
  intro bs
  induction bs with
  | nil => rfl
  | cons pr bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold recT at ih ⊢
    rw [recT_frame, ih]

/-! ### Binary payloads -/

private theorem decodeNat_cons (b : Bool) {l : List Bool} (hl : l ≠ []) :
    Computability.decodeNat (b :: l) = (if b then 1 else 0) + 2 * Computability.decodeNat l := by
  have h : ∀ l : List Bool, l ≠ [] →
      (Computability.decodeNat l : ℕ) = ((Computability.decodePosNum l : PosNum) : ℕ) := by
    intro l hl
    simp [Computability.decodeNat, Computability.decodeNum, hl]
  rw [h _ (List.cons_ne_nil _ _), h _ hl]
  cases b <;> simp [Computability.decodePosNum, hl, PosNum.cast_bit0, PosNum.cast_bit1] <;> ring

/-- Exclusive or with one, on raw payloads. States: `0` before the first bit, `1` and `2` after a
first bit `true` and `false`, `3` copying. -/
private def flipStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, b => (if b then 1 else 2, [])
  | 1, c => (3, [false, c])
  | 2, c => (3, [true, c])
  | 3, c => (3, [c])

private def flipFinish : Fin 4 → List Bool
  | 0 => [true]
  | 1 => []
  | 2 => [true, true]
  | 3 => []

private def flipT : List Bool → List Bool := scan flipStep flipFinish 0

private theorem scan_copy (l : List Bool) : scan flipStep flipFinish 3 l = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [scan, flipStep, ih]

private theorem decodeNat_flipT (p : List Bool) :
    Computability.decodeNat (flipT p) = Computability.decodeNat p ^^^ 1 := by
  match p with
  | [] => rfl
  | [true] => rfl
  | [false] => rfl
  | b :: c :: rest =>
    have hne : c :: rest ≠ [] := List.cons_ne_nil _ _
    have hflip : flipT (b :: c :: rest) = (!b) :: c :: rest := by
      cases b <;> simp [flipT, scan, flipStep, scan_copy]
    rw [hflip, decodeNat_cons _ hne, decodeNat_cons _ hne]
    set k := Computability.decodeNat (c :: rest)
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero => cases b <;> simp [Nat.testBit_zero]; omega
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : ((if (!b) = true then 1 else 0) + 2 * k) / 2 = k := by cases b <;> simp; omega
      have h2 : ((if b = true then 1 else 0) + 2 * k) / 2 = k := by cases b <;> simp; omega
      rw [h1, h2]
      simp

/-! ### Re-encoding the certificate frames -/

/-- Keep the bits at even positions of each frame `z`, giving `delimit (delimit (evens z))`.
States: `0` the marker of an even bit or the terminator, `1` an even bit, `2` the marker of an odd
bit or the terminator, `3` an odd bit. -/
private def evStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, true => (1, [])
  | 0, false => (0, [true, false, false])
  | 1, b => (2, [true, true, true, b])
  | 2, true => (3, [])
  | 2, false => (0, [true, false, false])
  | 3, _ => (0, [])

/-- Keep the bits at odd positions of each frame `z`, giving `delimit (false :: odds z)`.
States: `0` the start of a frame, `1` an even bit, `2` the marker of an odd bit or the terminator,
`3` an odd bit, `4` the marker of an even bit or the terminator. -/
private def odStep : Fin 5 → Bool → Fin 5 × List Bool
  | 0, true => (1, [true, false])
  | 0, false => (0, [true, false, false])
  | 1, _ => (2, [])
  | 2, true => (3, [])
  | 2, false => (0, [false])
  | 3, b => (4, [true, b])
  | 4, true => (1, [])
  | 4, false => (0, [false])

private def evT : List Bool → List Bool := scan evStep (fun _ => []) 0
private def odT : List Bool → List Bool := scan odStep (fun _ => []) 0

private theorem evT_frame (z rest : List Bool) :
    scan evStep (fun _ => []) 0 (delimit z ++ rest) =
      delimit (delimit (evens z)) ++ scan evStep (fun _ => []) 0 rest := by
  rw [delimit_eq' z, delimit_eq' (delimit (evens z)), delimit_eq' (evens z)]
  induction z using evens.induct with
  | case1 a b z ih =>
    simp only [enc1_cons, evens, List.cons_append, List.append_assoc] at ih ⊢
    simp only [scan, evStep, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]
  | case2 a => simp [scan, evStep, evens, enc1]
  | case3 => simp [scan, evStep, evens, enc1]

private theorem odT_frame (z rest : List Bool) :
    scan odStep (fun _ => []) 0 (delimit z ++ rest) =
      delimit (false :: odds z) ++ scan odStep (fun _ => []) 0 rest := by
  have h4 : ∀ z : List Bool, scan odStep (fun _ => []) 4 (enc1 z ++ false :: rest) =
      enc1 (odds z) ++ false :: scan odStep (fun _ => []) 0 rest := by
    intro z
    induction z using odds.induct with
    | case1 a b z ih =>
      simp only [enc1_cons, odds, List.cons_append] at ih ⊢
      simp only [scan, odStep, List.cons_append, List.nil_append] at ih ⊢
      rw [ih]
    | case2 z hz =>
      match z, hz with
      | [], _ => simp [scan, odStep, odds]
      | [a], _ => simp [scan, odStep, odds, enc1]
      | _ :: _ :: _, hz => exact (hz _ _ _ rfl).elim
  rw [delimit_eq' z, delimit_eq' (false :: odds z)]
  cases z with
  | nil => simp [scan, odStep, odds]
  | cons a z =>
    have hs : scan odStep (fun _ => []) 0 (enc1 (a :: z) ++ [false] ++ rest) =
        [true, false] ++ scan odStep (fun _ => []) 4 (enc1 (a :: z) ++ false :: rest) := by
      simp [scan, odStep]
    rw [hs, h4]
    simp

private theorem evT_blocks (I : List (List Bool)) :
    evT ((I.map delimit).flatten) = (I.map fun z => delimit (delimit (evens z))).flatten := by
  induction I with
  | nil => rfl
  | cons z I ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold evT at ih ⊢
    rw [evT_frame, ih]

private theorem odT_blocks (I : List (List Bool)) :
    odT ((I.map delimit).flatten) = (I.map fun z => delimit (false :: odds z)).flatten := by
  induction I with
  | nil => rfl
  | cons z I ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold odT at ih ⊢
    rw [odT_frame, ih]

/-! ### The record check as a finite automaton -/

/-- States of the record automaton: the phase, the two marker flags, the verdict, whether the
positions differ at the current slot, and whether the input is already rejected. -/
private abbrev CSt := Fin 6 × Bool × Bool × Option Bool × Bool × Bool

/-- One step of the record automaton on a pair of bits. -/
private def cStep : CSt → Bool × Bool → CSt
  | (_, mu, mv, vd, d, true), _ => (0, mu, mv, vd, d, true)
  | (0, mu, mv, vd, d, false), (true, true) => (1, mu, mv, vd, d, false)
  | (0, mu, mv, vd, d, false), (false, false) => (3, mu, mv, vd, d, false)
  | (0, mu, mv, vd, d, false), (true, false) => (0, mu, mv, vd, d, true)
  | (0, mu, mv, vd, d, false), (false, true) => (0, mu, mv, vd, d, true)
  | (1, mu, mv, vd, _, false), (pa, pb) => (2, mu, mv, vd, pa != pb, false)
  | (2, mu, mv, vd, d, false), (ma, mb) =>
      if (mu && ma) || (mv && mb) then (0, mu, mv, vd, d, true)
      else (0, mu || ma, mv || mb, if d then some (mu || mv || (!ma && mb)) else vd, d, false)
  | (3, mu, mv, vd, d, false), (fa, fb) =>
      if (mu != fa) && (mv != fb) then (4, mu, mv, vd, d, false) else (0, mu, mv, vd, d, true)
  | (4, mu, mv, vd, d, false), (true, true) => (5, mu, mv, vd, d, false)
  | (4, mu, mv, vd, d, false), (true, false) => (0, mu, mv, vd, d, true)
  | (4, mu, mv, vd, d, false), (false, _) => (0, mu, mv, vd, d, true)
  | (5, mu, mv, vd, d, false), _ => (0, mu, mv, vd, d, true)

/-- Acceptance of the record automaton. -/
private def cAcc : CSt → Bool
  | (5, _, _, vd, _, false) => vd == some true
  | _ => false

private theorem cfold_dead (l : List (Bool × Bool)) (st : CSt) (h : st.2.2.2.2.2 = true) :
    cAcc (l.foldl cStep st) = false := by
  induction l generalizing st with
  | nil =>
    obtain ⟨ph, mu, mv, vd, d, dd⟩ := st
    simp only at h; subst h; simp [cAcc]
  | cons x l ih =>
    obtain ⟨ph, mu, mv, vd, d, dd⟩ := st
    simp only at h; subst h
    exact ih _ rfl

private theorem cfold_chk (z : List (Bool × Bool)) (mu mv : Bool) (vd : Option Bool) (d : Bool) :
    cAcc (z.foldl cStep (0, mu, mv, vd, d, false)) = chk z mu mv vd := by
  induction z, mu, mv, vd using chk.induct generalizing d with
  | case1 pa pb ma mb rest mu mv vd ih =>
    simp only [List.foldl_cons, cStep]
    by_cases hb : ((mu && ma) || (mv && mb)) = true
    · simp only [hb, ↓reduceIte]
      rw [cfold_dead _ _ rfl, chk]
      cases mu <;> cases ma <;> cases mv <;> cases mb <;> simp_all
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih, chk]
      cases mu <;> cases ma <;> cases mv <;> cases mb <;> simp_all
  | case2 fa fb mu mv vd =>
    simp only [List.foldl_cons, List.foldl_nil, cStep]
    rw [chk]
    by_cases hf : ((mu != fa) && (mv != fb)) = true
    · simp only [hf, ↓reduceIte]; simp [cAcc]
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, cAcc]; simp_all
  | case3 z mu mv vd h1 h2 =>
    rw [chk]
    · have h3 : ∀ (y : Bool × Bool) (l : List (Bool × Bool)),
          cAcc (l.foldl cStep (cStep (3, mu, mv, vd, d, false) y)) = false ∨
            (l = [(true, true)] ∧
              cStep (3, mu, mv, vd, d, false) y = (4, mu, mv, vd, d, false)) := by
        intro y l
        obtain ⟨fa, fb⟩ := y
        simp only [cStep]
        split_ifs with hf
        · match l with
          | [] => left; simp [cAcc]
          | [(true, true)] => right; exact ⟨rfl, rfl⟩
          | [(true, false)] => left; simp [cStep, cAcc]
          | [(false, w)] => left; simp [cStep, cAcc]
          | (true, true) :: v :: more => left; simp only [List.foldl_cons, cStep]
                                         exact cfold_dead _ _ rfl
          | (true, false) :: v :: more => left; simp only [List.foldl_cons, cStep]
                                          exact cfold_dead _ _ rfl
          | (false, w) :: v :: more => left; simp only [List.foldl_cons, cStep]
                                       exact cfold_dead _ _ rfl
        · left; exact cfold_dead _ _ rfl
      match z, h1, h2 with
      | [], _, _ => simp [cAcc]
      | [(true, true)], _, _ => simp [cStep, cAcc]
      | [(true, true), _], _, _ => simp [cStep, cAcc]
      | (true, true) :: _ :: _ :: _, h1, _ => exact (h1 _ _ _ _ _ rfl).elim
      | (true, false) :: l, _, _ => simp only [List.foldl_cons, cStep]; exact cfold_dead _ _ rfl
      | (false, true) :: l, _, _ => simp only [List.foldl_cons, cStep]; exact cfold_dead _ _ rfl
      | [(false, false)], _, _ => simp [cStep, cAcc]
      | (false, false) :: y :: l, _, h2 =>
        simp only [List.foldl_cons]
        rcases h3 y l with h | ⟨rfl, -⟩
        · simp only [cStep] at h ⊢; exact h
        · obtain ⟨fa, fb⟩ := y
          exact (h2 fa fb rfl).elim
    · exact h1
    · exact h2

private theorem scan_silent {Q : Type} (f : Q → Bool → Q) (fin : Q → List Bool) (q : Q)
    (z : List Bool) :
    scan (fun q b => (f q b, [])) fin q z = fin (z.foldl f q) := by
  induction z generalizing q with
  | nil => rfl
  | cons b z ih => simp [scan, ih]

private theorem cAcc_junk (st : CSt) (a : Bool) : cAcc (cStep st (a, !a)) = false := by
  obtain ⟨ph, mu, mv, vd, d, dd⟩ := st
  cases dd
  · fin_cases ph <;> cases a <;> simp only [cStep] <;> (try split_ifs) <;> simp [cAcc]
  · simp [cStep, cAcc]

/-- The initial state of the record automaton. -/
private def c0 : CSt := (0, false, false, none, false, false)

/-- One step of the frame checker: the first component says a payload bit is due, the second
holds an unpaired payload bit, the third is the record automaton and the fourth says every
complete frame so far passed. -/
private def s1Step : Bool × Option Bool × CSt × Bool → Bool → Bool × Option Bool × CSt × Bool
  | (false, buf, st, ok), true => (true, buf, st, ok)
  | (false, buf, st, ok), false => (false, none, c0, ok && buf.isNone && cAcc st)
  | (true, none, st, ok), b => (false, some b, st, ok)
  | (true, some a, st, ok), b => (false, none, cStep st (a, b), ok)

private theorem s1_frame (z rest : List Bool) (st : CSt) (ok : Bool) :
    (delimit z ++ rest).foldl s1Step (false, none, st, ok) =
      rest.foldl s1Step (false, none, c0, ok && cAcc ((pairUp z).foldl cStep st)) := by
  rw [delimit_eq']
  induction z using pairUp.induct generalizing st with
  | case1 a b z ih =>
    simp only [enc1_cons, List.cons_append, List.foldl_cons, s1Step, pairUp]
    exact ih _
  | case2 a =>
    simp only [enc1_cons, enc1_nil, List.cons_append, List.nil_append, List.foldl_cons, s1Step,
      pairUp, List.foldl_nil, Option.isNone_some, Bool.and_false, Bool.false_and, cAcc_junk]
  | case3 => simp [s1Step, pairUp]

private theorem s1_blocks (I : List (List Bool)) (ok : Bool) :
    ((I.map delimit).flatten).foldl s1Step (false, none, c0, ok) =
      (false, none, c0, ok && I.all fun z => chk (pairUp z) false false none) := by
  induction I generalizing ok with
  | nil => simp
  | cons z I ih =>
    simp only [List.map_cons, List.flatten_cons, List.foldl_append] at ih ⊢
    rw [← List.foldl_append, s1_frame, ih]
    simp only [c0, cfold_chk, List.all_cons, Bool.and_assoc]

/-! ### The champion check as a finite automaton -/

/-- One step of the champion automaton; `3` accepts and `6` rejects. -/
private def chStep : Fin 7 → Bool → Fin 7
  | 0, true => 1
  | 0, false => 4
  | 1, _ => 2
  | 2, false => 0
  | 2, true => 6
  | 4, true => 5
  | 4, false => 6
  | 5, true => 3
  | 5, false => 6
  | 3, _ => 6
  | 6, _ => 6

private theorem chfold_dead (l : List Bool) : l.foldl chStep 6 = 6 := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [chStep] using ih

private theorem chfold_champ (z : List Bool) : decide (z.foldl chStep 0 = 3) = champ z := by
  induction z using champ.induct with
  | case1 b rest ih =>
    rw [champ, ← ih]
    simp only [List.foldl_cons, chStep]
    congr
  | case2 => rfl
  | case3 z h1 h2 =>
    rw [champ]
    · match z, h1, h2 with
      | [], _, _ => rfl
      | [true], _, _ => rfl
      | [true, _], _, _ => rfl
      | true :: _ :: false :: _, h1, _ => exact (h1 _ _ rfl).elim
      | true :: _ :: true :: l, _, _ => simp [chStep, chfold_dead]
      | [false], _, _ => rfl
      | [false, false], _, _ => rfl
      | false :: false :: l, _, _ => simp [chStep, chfold_dead]
      | [false, true], _, _ => rfl
      | [false, true, false], _, _ => rfl
      | false :: true :: false :: l, _, _ => simp [chStep, chfold_dead]
      | [false, true, true], _, h2 => exact (h2 rfl).elim
      | false :: true :: true :: b :: l, _, _ => simp [chStep, chfold_dead]
    · exact h1
    · exact h2

/-! ### Decoding -/

private theorem bitDecode_nat (l : List Bool) :
    bitDecode (α := ℕ) l = some (Computability.decodeNat l) := rfl

-- The pair decoder, proved as `Karp/ManipulationInstanceCheck.lean` proves its private
-- `bitDecode_prod_eq`.
private theorem bitDecode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (l : List Bool) :
    bitDecode (α := α × β) l = (undelimit l).bind fun pr =>
      (bitDecode (α := α) pr.1).bind fun a => (bitDecode (α := β) pr.2).map fun b => (a, b) := by
  change (match undelimit l with
    | none => none
    | some (block, rest) =>
      match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rcases undelimit l with _ | ⟨block, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases bitDecode (α := α) block with _ | a <;> rcases bitDecode (α := β) rest with _ | b <;> rfl

private theorem bitDecode_list {α : Type} [BitstringEncoding α] (l : List Bool) :
    bitDecode (α := List α) l = (undelimitBlocks l).bind (·.mapM bitDecode) := rfl

/-- The raw form of a decoded list of pairs of numbers. -/
private theorem decode_pairs_inv {pP : List Bool} {P : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) pP = some P) :
    ∃ bs : List (List Bool × List Bool),
      pP = (bs.map fun pr => delimit (delimit pr.1 ++ pr.2)).flatten ∧
        P = bs.map fun pr => (Computability.decodeNat pr.1, Computability.decodeNat pr.2) := by
  rw [bitDecode_list] at h
  cases hb : undelimitBlocks pP with
  | none => rw [hb] at h; simp at h
  | some blocks =>
    rw [hb, Option.bind_some] at h
    have hx := flatten_of_undelimitBlocks hb
    subst hx
    clear hb
    induction blocks generalizing P with
    | nil =>
      obtain rfl : P = [] := by simpa using h.symm
      exact ⟨[], rfl, rfl⟩
    | cons b blocks ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨p₀, hp₀, P', hP', rfl⟩ := h
      obtain ⟨bs, hbs, rfl⟩ := ih hP'
      rw [bitDecode_prod] at hp₀
      cases hu : undelimit b with
      | none => rw [hu] at hp₀; simp at hp₀
      | some uv =>
        rw [hu] at hp₀
        simp only [Option.bind_some, bitDecode_nat, Option.map_some, Option.some.injEq] at hp₀
        refine ⟨uv :: bs, ?_, ?_⟩
        · rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu]
          simp [hbs]
        · simp [← hp₀]

private theorem mapM_decode_pairs (bs : List (List Bool × List Bool)) :
    (bs.map fun pr => delimit pr.1 ++ pr.2).mapM (bitDecode (α := ℕ × ℕ)) =
      some (bs.map fun pr => (Computability.decodeNat pr.1, Computability.decodeNat pr.2)) := by
  induction bs with
  | nil => rfl
  | cons pr bs ih =>
    simp only [List.map_cons, List.mapM_cons, ih, bitDecode_prod, undelimit_delimit,
      Option.bind_some, bitDecode_nat, Option.map_some]
    rfl

private theorem decode_pairs (bs : List (List Bool × List Bool)) :
    bitDecode (α := List (ℕ × ℕ)) ((bs.map fun pr => delimit (delimit pr.1 ++ pr.2)).flatten) =
      some (bs.map fun pr => (Computability.decodeNat pr.1, Computability.decodeNat pr.2)) := by
  rw [bitDecode_list]
  have : (bs.map fun pr => delimit (delimit pr.1 ++ pr.2)) =
      (bs.map fun pr => delimit pr.1 ++ pr.2).map delimit := by simp
  rw [this, undelimitBlocks_flatten_delimit, Option.bind_some, mapM_decode_pairs]

/-- The decoding of an instance of the shape shared by TOURNAMENT FIXING and GRAPH COLORING. -/
private theorem decode_triple (pa pP pb : List Bool) :
    bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) (delimit pa ++ (delimit pP ++ pb)) =
      (bitDecode (α := List (ℕ × ℕ)) pP).map fun P =>
        (Computability.decodeNat pa, P, Computability.decodeNat pb) := by
  rw [bitDecode_prod, undelimit_delimit, Option.bind_some, bitDecode_nat, Option.bind_some,
    bitDecode_prod, undelimit_delimit, Option.bind_some, bitDecode_nat]
  cases bitDecode (α := List (ℕ × ℕ)) pP <;> rfl

private theorem decode_triple_inv {x : List Bool} {i : ℕ × List (ℕ × ℕ) × ℕ}
    (h : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x = some i) :
    ∃ pa pP pb, x = delimit pa ++ (delimit pP ++ pb) ∧
      bitDecode (α := List (ℕ × ℕ)) pP = some i.2.1 ∧ i.1 = Computability.decodeNat pa ∧
        i.2.2 = Computability.decodeNat pb := by
  rw [bitDecode_prod] at h
  cases hu : undelimit x with
  | none => rw [hu] at h; simp at h
  | some ar =>
    rw [hu, Option.bind_some, bitDecode_nat, Option.bind_some, bitDecode_prod] at h
    cases hv : undelimit ar.2 with
    | none => rw [hv] at h; simp at h
    | some qr =>
      rw [hv, Option.bind_some] at h
      cases hP : bitDecode (α := List (ℕ × ℕ)) qr.1 with
      | none => rw [hP] at h; simp at h
      | some P =>
        rw [hP] at h
        simp only [Option.bind_some, bitDecode_nat, Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨ar.1, qr.1, qr.2, ?_, hP, rfl, rfl⟩
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu,
          (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hv]

/-! ### Per-bit maps -/

/-- Replace each bit `b` by `f b` and append `fin`. -/
private def mapT (f : Bool → List Bool) (fin : List Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), f b)) (fun _ => fin) ()

private theorem mapT_eq (f : Bool → List Bool) (fin l : List Bool) :
    mapT f fin l = l.flatMap f ++ fin := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold mapT at ih ⊢
    simp only [scan, List.flatMap_cons, List.append_assoc, ih]

private theorem polyMapT (f : Bool → List Bool) (fin : List Bool) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime (mapT f fin) := polyScan _ _ _

/-! ### Binary payloads -/

private theorem decodeNat_true_cons (l : List Bool) :
    Computability.decodeNat (true :: l) = 1 + 2 * Computability.decodeNat l := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  · rw [decodeNat_cons _ hl]; rfl

private theorem decodeNat_pow (k : ℕ) :
    Computability.decodeNat (List.replicate k false ++ [true]) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, decodeNat_cons _ (by simp), ih]
    simp [pow_succ]; ring

/-- A payload prefix ending in `true` contributes its value and shifts the rest. -/
private theorem decodeNat_append {a : List Bool} (ha : a.getLast? = some true) (l : List Bool) :
    Computability.decodeNat (a ++ l) =
      Computability.decodeNat a + 2 ^ a.length * Computability.decodeNat l := by
  induction a with
  | nil => simp at ha
  | cons b a ih =>
    rcases eq_or_ne a [] with rfl | hne
    · obtain rfl : b = true := by simpa using ha
      simp [decodeNat_true_cons]
      rfl
    · have ha' : a.getLast? = some true := by
        obtain ⟨c, a', rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons] at ha; exact ha
      rw [List.cons_append, decodeNat_cons _ (by simp [hne]), decodeNat_cons _ hne, ih ha']
      simp [pow_succ]; ring

/-! ### The pair count of CLIQUE's verifier -/

open Cslib.Complexity.Karp in
private theorem kgCheck_zero (n : ℕ) (bits : List Bool) :
    KGVerify.kgCheck .clique (encodeKG 0 n bits) (List.replicate (n + 1) false) =
      (bits.length == (pairs n).length) := by
  simp [KGVerify.kgCheck, decodeKG_encodeKG, KGVerify.Mode.ok, List.count_replicate]

/-! ### The verifier -/

open Cslib.Complexity.PolynomialEncoding (clampedUnary)
open GraphColoring.Verification (gcCheck ok)
open Cslib.Complexity.Karp (pairs encodeKG)

/-- The four fields of an instance string: `c`, the rest, `P` and `i*`. -/
private def fC (x : List Bool) : List Bool := field true false x
private def fR (x : List Bool) : List Bool := field false true x
private def fP (x : List Bool) : List Bool := field true false (fR x)
private def fS (x : List Bool) : List Bool := field false true (fR x)

/-- `2^min(c, r)` in binary, and one bit per record. -/
private def eN (x : List Bool) : List Bool := clampedUnary x
private def uP (x : List Bool) : List Bool := marks [true] (fP x)

/-- `min(2^min(c, r), 2|P| + 2)` in unary, and CLIQUE's instance and witness counting the pairs
of that many vertices against the records. -/
private def eK (x : List Bool) : List Bool :=
  clampedUnary (delimit (eN x) ++ (uP x ++ (uP x ++ [true, true])))
private def kgX (x : List Bool) : List Bool := [false] ++ (mapT (fun b => [!b]) [] (eK x) ++ uP x)
private def kgW (x : List Bool) : List Bool := mapT (fun _ => [false]) [] (eK x)

/-- GRAPH COLORING's instance and certificate checking that the records are a tournament. -/
private def xB (x : List Bool) : List Bool :=
  delimit (eN x) ++ (delimit (fP x) ++ ([false] ++ eN x))
private def wB (x : List Bool) : List Bool := recT [true] [true] (fP x)

/-- GRAPH COLORING's instance and certificate checking that `i*` is a player. -/
private def xC (x : List Bool) : List Bool :=
  delimit (eN x) ++ (delimit (delimit (delimit (fS x) ++ flipT (fS x))) ++ [false, true])
private def wC : List Bool := delimit (delimit [] ++ [true])
private def istar (x : List Bool) : Bool :=
  if (fC x).isEmpty then (fS x).isEmpty else gcCheck (xC x) wC

/-- GRAPH COLORING's instance and certificate checking that the codes are consistent. -/
private def nA (x : List Bool) : List Bool :=
  mapT (fun _ => [false]) [false, false, false, false, true] x
private def eA (x : List Bool) : List Bool :=
  recT [false, false, true] [true, false, true] (fP x) ++
    (recT [true, false, true] [false, false, true] (fP x) ++
      delimit (delimit ([false, false, true] ++ fS x) ++ [false, true, true]))
private def kA (x : List Bool) : List Bool :=
  mapT (fun b => if b then [false, false, false, true] else [false, false, false]) [] (eN x)
private def xA (x : List Bool) : List Bool := delimit (nA x) ++ (delimit (eA x) ++ kA x)
private def wA (w : List Bool) : List Bool :=
  evT (field false true w) ++ (odT (field false true w) ++ delimit (delimit (field true false w)))

/-- Framing, and the two scans of the certificate. -/
private def okX (x : List Bool) : Bool := (undelimit x).isSome && (undelimit (fR x)).isSome
private def okW (w : List Bool) : Bool :=
  (undelimit w).isSome && (undelimitBlocks (field false true w)).isSome
private def s1 (w : List Bool) : Bool :=
  ((field false true w).foldl s1Step (false, none, c0, true)).2.2.2
private def s2 (w : List Bool) : Bool := decide ((field true false w).foldl chStep 0 = 3)

/-- The verifier. -/
private def verify (q : List Bool × List Bool) : Bool :=
  okX q.1 && Cslib.Complexity.Karp.KGVerify.kgCheck .clique (kgX q.1) (kgW q.1) &&
    gcCheck (xB q.1) (wB q.1) && istar q.1 && okW q.2 && gcCheck (xA q.1) (wA q.2) && s1 q.2 &&
    s2 q.2

/-! ### The verifier on parsed strings -/

private theorem decodeNat_pos : ∀ l : List Bool, l ≠ [] → 0 < Computability.decodeNat l
  | [true], _ => by decide
  | [false], _ => by decide
  | b :: c :: l, _ => by
    rw [decodeNat_cons _ (List.cons_ne_nil _ _)]
    have := decodeNat_pos (c :: l) (List.cons_ne_nil _ _)
    omega

private theorem decodeNat_eq_zero_iff (l : List Bool) : Computability.decodeNat l = 0 ↔ l = [] := by
  constructor
  · intro h
    by_contra hl
    have := decodeNat_pos l hl
    omega
  · rintro rfl; rfl

private theorem flatten_replicate_singleton (n : ℕ) (a : Bool) :
    (List.replicate n [a]).flatten = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- The frames of a list of raw records. -/
private def pairFrames (bs : List (List Bool × List Bool)) : List Bool :=
  (bs.map fun pr => delimit (delimit pr.1 ++ pr.2)).flatten

/-- The decoding of a raw record. -/
private def dec2 (pr : List Bool × List Bool) : ℕ × ℕ :=
  (Computability.decodeNat pr.1, Computability.decodeNat pr.2)

private theorem decode_frames (bs : List (List Bool × List Bool)) :
    bitDecode (α := List (ℕ × ℕ)) (pairFrames bs) = some (bs.map dec2) :=
  decode_pairs bs

private theorem pairFrames_append (bs bs' : List (List Bool × List Bool)) :
    pairFrames (bs ++ bs') = pairFrames bs ++ pairFrames bs' := by
  simp [pairFrames]

private theorem pairFrames_single (p r : List Bool) :
    pairFrames [(p, r)] = delimit (delimit p ++ r) := by
  simp [pairFrames]

private theorem uP_frames (bs : List (List Bool × List Bool)) :
    marks [true] (pairFrames bs) = List.replicate bs.length true := by
  have : pairFrames bs = ((bs.map fun pr => delimit pr.1 ++ pr.2).map delimit).flatten := by
    simp [pairFrames, Function.comp_def]
  rw [this, marks_frames, List.length_map, flatten_replicate_singleton]

private theorem recT_frames (a b : List Bool) (bs : List (List Bool × List Bool)) :
    recT a b (pairFrames bs) = pairFrames (bs.map fun pr => (a ++ pr.1, b ++ pr.2)) := by
  unfold pairFrames
  rw [recT_blocks]
  simp [Function.comp_def]

private theorem gcCheck_eq {x w : List Bool} {i : ℕ × List (ℕ × ℕ) × ℕ} {cs : List (ℕ × ℕ)}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x = some i)
    (hw : bitDecode (α := List (ℕ × ℕ)) w = some cs) :
    gcCheck x w = ok i.1 i.2.2 i.2.1 cs := by
  unfold gcCheck
  rw [hx, hw]

private theorem decodeNat_prefix (a l : List Bool) (ha : a.getLast? = some true) (v : ℕ)
    (hv : Computability.decodeNat a = v) :
    Computability.decodeNat (a ++ l) = 2 ^ a.length * Computability.decodeNat l + v := by
  rw [decodeNat_append ha, hv]; ring

private theorem flatMap_const_false (l : List Bool) :
    l.flatMap (fun _ => [false]) = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih, List.replicate_succ]

private theorem flatMap_replicate_false (k : ℕ) (g : Bool → List Bool) :
    (List.replicate k false).flatMap g = (List.replicate k (g false)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem flatten_replicate_fff (k : ℕ) :
    (List.replicate k [false, false, false]).flatten = List.replicate (3 * k) false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 3 * (k + 1) = 3 + 3 * k by ring,
      List.replicate_add]
    rfl

private theorem verify_eq (pc ps pcs : List Bool) (bs : List (List Bool × List Bool))
    (I : List (List Bool)) :
    verify (delimit pc ++ (delimit (pairFrames bs) ++ ps), delimit pcs ++ (I.map delimit).flatten) =
      okD (Computability.decodeNat pc) (bs.map dec2) (Computability.decodeNat ps)
        (delimit (pairFrames bs) ++ ps).length
        (delimit pc ++ (delimit (pairFrames bs) ++ ps)).length pcs I := by
  set x := delimit pc ++ (delimit (pairFrames bs) ++ ps) with hx
  set w := delimit pcs ++ (I.map delimit).flatten with hw
  set c := Computability.decodeNat pc with hc
  set s := Computability.decodeNat ps with hs
  set r := (delimit (pairFrames bs) ++ ps).length with hr
  set P := bs.map dec2 with hP
  -- fields
  have hfC : fC x = pc := by simp [fC, hx, field_delimit]
  have hfR : fR x = delimit (pairFrames bs) ++ ps := by simp [fR, hx, field_delimit]
  have hfP : fP x = pairFrames bs := by simp [fP, hfR, field_delimit]
  have hfS : fS x = ps := by simp [fS, hfR, field_delimit]
  have hokX : okX x = true := by
    unfold okX
    rw [hfR, hx]
    simp [undelimit_delimit]
  have heN : eN x = List.replicate (min c r) false ++ [true] := by
    simp [eN, clampedUnary, hx, undelimit_delimit, hc, hr]
  have hN : Computability.decodeNat (eN x) = 2 ^ min c r := by rw [heN, decodeNat_pow]
  have huP : uP x = List.replicate P.length true := by
    rw [uP, hfP, uP_frames, hP, List.length_map]
  -- the pair count
  set n := min (2 ^ min c r) (2 * P.length + 2) with hn
  have heK : eK x = List.replicate n false ++ [true] := by
    simp only [eK, clampedUnary, undelimit_delimit, hN, huP, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil, hn]
    congr 2
    omega
  have hkgX : kgX x = encodeKG 0 n (List.replicate P.length true) := by
    rw [kgX, heK, mapT_eq, huP]
    simp [encodeKG, flatMap_replicate_false]
  have hkgW : kgW x = List.replicate (n + 1) false := by
    rw [kgW, heK, mapT_eq, List.append_nil, flatMap_const_false]
    simp
  have hkg : Cslib.Complexity.Karp.KGVerify.kgCheck .clique (kgX x) (kgW x) =
      (P.length == (pairs n).length) := by
    rw [hkgX, hkgW, kgCheck_zero, List.length_replicate]
  -- the tournament check
  have heN0 : eN x ≠ [] := by rw [heN]; simp
  have hxB : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) (xB x) =
      some (2 ^ min c r, P, 2 * 2 ^ min c r) := by
    rw [xB, hfP, decode_triple, decode_frames, List.singleton_append, decodeNat_cons _ heN0, hN]
    simp [hP]
  have hwB : bitDecode (α := List (ℕ × ℕ)) (wB x) =
      some (P.map fun e => (2 * e.1 + 1, 2 * e.2 + 1)) := by
    rw [wB, hfP, recT_frames, decode_frames, hP, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro pr _
    simp only [Function.comp_apply, dec2, List.singleton_append, decodeNat_true_cons]
    ext <;> simp <;> ring
  have hB := gcCheck_eq hxB hwB
  -- the champion is a player
  have hist : istar x = if c = 0 then s == 0 else
      ok (2 ^ min c r) 2 [(s, s ^^^ 1)] [(0, 1)] := by
    unfold istar
    rw [hfC, hfS]
    by_cases hc0 : c = 0
    · have hpc : pc = [] := (decodeNat_eq_zero_iff pc).mp hc0
      simp only [hpc, List.isEmpty_nil, ↓reduceIte, hc0]
      rw [Bool.eq_iff_iff, List.isEmpty_iff, beq_iff_eq, hs, decodeNat_eq_zero_iff]
    · have hpc : pc ≠ [] := fun h => hc0 (by rw [hc, h]; rfl)
      simp only [List.isEmpty_iff, hpc, ↓reduceIte, hc0]
      have hxC : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) (xC x) =
          some (2 ^ min c r, [(s, s ^^^ 1)], 2) := by
        rw [xC, hfS, ← pairFrames_single, decode_triple, decode_frames, hN]
        simp [dec2, decodeNat_flipT, hs]
        rfl
      have hwC : bitDecode (α := List (ℕ × ℕ)) wC = some [(0, 1)] := by
        rw [wC, ← pairFrames_single, decode_frames]
        rfl
      exact gcCheck_eq hxC hwC
  -- the certificate
  have hokW : okW w = true := by
    simp [okW, hw, undelimit_delimit, field_delimit, undelimitBlocks_flatten_delimit]
  have hnA : nA x = List.replicate (x.length + 4) false ++ [true] := by
    rw [nA, mapT_eq, flatMap_const_false, List.replicate_add]
    simp
  have heA : eA x = pairFrames
      (bs.map (fun pr => ([false, false, true] ++ pr.1, [true, false, true] ++ pr.2)) ++
        (bs.map (fun pr => ([true, false, true] ++ pr.1, [false, false, true] ++ pr.2)) ++
          [([false, false, true] ++ ps, [false, true, true])])) := by
    rw [eA, hfP, hfS, recT_frames, recT_frames, ← pairFrames_single, pairFrames_append,
      pairFrames_append]
  have hkA : kA x = List.replicate (3 * min c r + 3) false ++ [true] := by
    rw [kA, mapT_eq, heN, List.flatMap_append, flatMap_replicate_false]
    simp only [Bool.false_eq_true, ↓reduceIte, flatten_replicate_fff, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [show 3 * min c r + 3 = 3 * min c r + 3 by rfl, List.replicate_add]
    simp
  have hxA : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) (xA x) =
      some (2 ^ (x.length + 4),
        P.map (fun e => (8 * e.1 + 4, 8 * e.2 + 5)) ++
          P.map (fun e => (8 * e.1 + 5, 8 * e.2 + 4)) ++ [(8 * s + 4, 6)],
        2 ^ (3 * min c r + 3)) := by
    have h1 : (bs.map fun pr => ([false, false, true] ++ pr.1, [true, false, true] ++ pr.2)).map
        dec2 = P.map fun e => (8 * e.1 + 4, 8 * e.2 + 5) := by
      rw [hP, List.map_map, List.map_map]
      apply List.map_congr_left
      intro pr _
      simp only [Function.comp_apply, dec2]
      rw [decodeNat_prefix _ _ (by rfl) 4 rfl, decodeNat_prefix _ _ (by rfl) 5 rfl]
      simp only [List.length_cons, List.length_nil, Prod.mk.injEq]
      constructor <;> ring
    have h2 : (bs.map fun pr => ([true, false, true] ++ pr.1, [false, false, true] ++ pr.2)).map
        dec2 = P.map fun e => (8 * e.1 + 5, 8 * e.2 + 4) := by
      rw [hP, List.map_map, List.map_map]
      apply List.map_congr_left
      intro pr _
      simp only [Function.comp_apply, dec2]
      rw [decodeNat_prefix _ _ (by rfl) 5 rfl, decodeNat_prefix _ _ (by rfl) 4 rfl]
      simp only [List.length_cons, List.length_nil, Prod.mk.injEq]
      constructor <;> ring
    have h3 : [([false, false, true] ++ ps, [false, true, true])].map dec2 = [(8 * s + 4, 6)] := by
      simp only [List.map_cons, List.map_nil, dec2]
      rw [decodeNat_prefix _ _ (by rfl) 4 rfl, ← hs]
      rfl
    rw [xA, heA, decode_triple, decode_frames, hnA, hkA, decodeNat_pow, decodeNat_pow,
      List.map_append, List.map_append, h1, h2, h3, List.append_assoc]
    rfl
  have hwA : bitDecode (α := List (ℕ × ℕ)) (wA w) =
      some (I.map (fun z => (Computability.decodeNat (evens z), 0)) ++
        I.map (fun z => (0, Computability.decodeNat (odds z))) ++
        [(Computability.decodeNat pcs, 0)]) := by
    have hfw : field false true w = (I.map delimit).flatten := by simp [hw, field_delimit]
    have hcw : field true false w = pcs := by simp [hw, field_delimit]
    have : wA w = pairFrames (I.map (fun z => (evens z, [])) ++
        (I.map (fun z => ([], odds z)) ++ [(pcs, [])])) := by
      rw [wA, hfw, hcw, evT_blocks, odT_blocks, pairFrames_append, pairFrames_append,
        pairFrames_single]
      simp only [pairFrames, List.map_map, Function.comp_def, List.append_nil]
      rfl
    rw [this, decode_frames]
    simp [dec2, List.append_assoc]
    rfl
  have hA := gcCheck_eq hxA hwA
  have hs1 : s1 w = I.all fun z => chk (pairUp z) false false none := by
    simp [s1, hw, field_delimit, s1_blocks]
  have hs2 : s2 w = champ pcs := by
    simp [s2, hw, field_delimit, chfold_champ]
  -- assemble
  unfold verify okD
  simp only [hokX, hkg, hB, hist, hokW, hA, hs1, hs2, Bool.true_and, Bool.and_true]
  simp only [hn, Bool.and_assoc]

/-! ### Soundness and completeness of the verifier -/

private theorem length_pairFrames (bs : List (List Bool × List Bool)) :
    3 * bs.length ≤ (pairFrames bs).length := by
  induction bs with
  | nil => simp [pairFrames]
  | cons pr bs ih =>
    have : (pairFrames (pr :: bs)).length =
        (delimit (delimit pr.1 ++ pr.2)).length + (pairFrames bs).length := by
      simp [pairFrames]
    rw [this, length_delimit, List.length_append, length_delimit]
    simp only [List.length_cons]
    omega

private theorem undelimit_isSome {x : List Bool} (h : (undelimit x).isSome = true) :
    ∃ p r, x = delimit p ++ r := by
  obtain ⟨⟨p, r⟩, hpr⟩ := Option.isSome_iff_exists.mp h
  exact ⟨p, r, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hpr⟩

private theorem verify_sound {x w : List Bool} (h : verify (x, w) = true) :
    balancedKnockoutTournamentFixingDec x = true := by
  have h' := h
  simp only [verify, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨hX, -⟩, hB⟩, -⟩, hW⟩, -⟩, -⟩, -⟩ := h'
  simp only [okX, Bool.and_eq_true] at hX
  obtain ⟨pc, R, rfl⟩ := undelimit_isSome hX.1
  have hfR : fR (delimit pc ++ R) = R := by simp [fR, field_delimit]
  rw [hfR] at hX
  obtain ⟨pP, ps, rfl⟩ := undelimit_isSome hX.2
  have hfP : fP (delimit pc ++ (delimit pP ++ ps)) = pP := by simp [fP, fR, field_delimit]
  -- the records decode
  have hdP : ∃ P, bitDecode (α := List (ℕ × ℕ)) pP = some P := by
    rw [xB, hfP] at hB
    unfold gcCheck at hB
    rw [decode_triple] at hB
    cases hP : bitDecode (α := List (ℕ × ℕ)) pP with
    | none => rw [hP] at hB; simp at hB
    | some P => exact ⟨P, rfl⟩
  obtain ⟨P, hP⟩ := hdP
  obtain ⟨bs, rfl, rfl⟩ := decode_pairs_inv hP
  -- the certificate parses
  simp only [okW, Bool.and_eq_true] at hW
  obtain ⟨pcs, W, rfl⟩ := undelimit_isSome hW.1
  have hfw : field false true (delimit pcs ++ W) = W := by simp [field_delimit]
  rw [hfw] at hW
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.mp hW.2
  rw [flatten_of_undelimitBlocks hI] at h
  change verify (delimit pc ++ (delimit (pairFrames bs) ++ ps),
    delimit pcs ++ (I.map delimit).flatten) = true at h
  rw [verify_eq] at h
  have hr : 6 * (bs.map dec2).length + 1 ≤ (delimit (pairFrames bs) ++ ps).length := by
    have := length_pairFrames bs
    rw [List.length_append, length_delimit, List.length_map]
    omega
  obtain ⟨hw, hf⟩ := feasible_of_okD hr h
  change balancedKnockoutTournamentFixingDec (delimit pc ++ (delimit (pairFrames bs) ++ ps)) = true
  unfold balancedKnockoutTournamentFixingDec
  rw [decode_triple, decode_frames]
  simp only [Option.map_some, decide_eq_true_eq]
  exact ⟨hw, hf⟩

private theorem length_interleave (a b : List Bool) (h : a.length = b.length) :
    (interleave a b).length = a.length + b.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [interleave, List.length_cons]
      rw [ih b (by simpa using h)]
      omega

private theorem le_length_pairs {c : ℕ} (hc : 1 ≤ c) : c ≤ (pairs (2 ^ c)).length := by
  have h2 := length_pairs_eq (2 ^ c)
  have hlt : c < 2 ^ c := Nat.lt_two_pow_self
  have h3 : 2 ≤ 2 ^ c := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have : 2 * c ≤ 2 ^ c * (2 ^ c - 1) :=
    calc 2 * c ≤ 2 ^ c * c := Nat.mul_le_mul_right c h3
      _ ≤ 2 ^ c * (2 ^ c - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

private theorem length_flatten_delimit (I : List (List Bool)) (L : ℕ)
    (h : ∀ z ∈ I, z.length = L) : ((I.map delimit).flatten).length = I.length * (2 * L + 1) := by
  induction I with
  | nil => simp
  | cons z I ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons]
    rw [ih (fun z' hz' => h z' (List.mem_cons_of_mem _ hz')), h z (List.mem_cons_self)]
    ring

private theorem verify_complete {x : List Bool} (h : balancedKnockoutTournamentFixingDec x = true) :
    ∃ w : List Bool, w.length ≤ 12 * x.length ^ 2 + 19 * x.length + 7 ∧ verify (x, w) = true := by
  unfold balancedKnockoutTournamentFixingDec at h
  cases hx : bitDecode (α := BalancedKnockoutTournamentFixingInstance) x with
  | none => rw [hx] at h; simp at h
  | some i =>
    rw [hx] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hw, hf⟩ := h
    obtain ⟨pa, pP, pb, rfl, hP, hi1, hi3⟩ := decode_triple_inv hx
    obtain ⟨bs, rfl, hbs⟩ := decode_pairs_inv hP
    obtain ⟨c, P, s⟩ := i
    simp only at hi1 hi3 hbs
    subst hi1 hi3 hbs
    set c := Computability.decodeNat pa with hc
    set s := Computability.decodeNat pb with hs
    change WellFormed (c, bs.map dec2, s) at hw
    change BalancedKnockoutTournamentFixingFeasible (c, bs.map dec2, s) at hf
    change ∃ w : List Bool,
      w.length ≤ 12 * (delimit pa ++ (delimit (pairFrames bs) ++ pb)).length ^ 2 +
        19 * (delimit pa ++ (delimit (pairFrames bs) ++ pb)).length + 7 ∧
      verify (delimit pa ++ (delimit (pairFrames bs) ++ pb), w) = true
    set r := (delimit (pairFrames bs) ++ pb).length with hr
    set n := (delimit pa ++ (delimit (pairFrames bs) ++ pb)).length with hn
    have hbr : bs.length ≤ r := by
      have := length_pairFrames bs
      rw [hr, List.length_append, length_delimit]
      omega
    have hrn : r ≤ n := by simp only [hr, hn, List.length_append]; omega
    have hcr : c ≤ r := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · omega
      · have hlen := length_of_complete hw.1 hw.2.1 hw.2.2.1
        have := le_length_pairs hpos
        simp only [List.length_map] at hlen
        omega
    obtain ⟨pos, wins, -, hwinsle, hok⟩ := okD_of_feasible hcr (hcr.trans hrn) hw hf
    set I := (bs.map dec2).map fun e =>
      interleave (code (pos e.1) (wins e.1) c) (code (pos e.2) (wins e.2) c) with hI
    refine ⟨delimit (code (pos s) (wins s) c) ++ (I.map delimit).flatten, ?_, ?_⟩
    · have hIl : ∀ z ∈ I, z.length = 6 * c + 6 := by
        intro z hz
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hz
        rw [length_interleave _ _ (by rw [length_code, length_code]), length_code,
          length_code]
        ring
      rw [List.length_append, length_delimit, length_code, length_flatten_delimit I _ hIl, hI,
        List.length_map, List.length_map]
      have hcn : c ≤ n := hcr.trans hrn
      have hbn : bs.length ≤ n := hbr.trans hrn
      nlinarith
    · rw [verify_eq]
      exact hok

/-! ### The verifier runs in polynomial time -/

open MetaMathlibExt.ComplexityTheory

-- Pairing two maps, as `StreamScan`'s private `polyPair` does: `x ↦ (f x, x) ↦ (x, f x) ↦
-- (g x, f x) ↦ (f x, g x)`.
private theorem polyPair' {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  (((isPolyTime_dup.comp hf.map_fst).comp isPolyTime_swap).comp hg.map_fst).comp isPolyTime_swap

private theorem polyConst (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  have h : mapT (fun _ => []) c = fun _ => c := by
    funext l; rw [mapT_eq]; simp
  exact h ▸ polyMapT _ _

private theorem polyFold {Q : Type} [Finite Q] (f : Q → Bool → Q) (q₀ : Q) (out : Q → Bool) :
    IsPolyTime (fun l : List Bool => out (l.foldl f q₀)) := by
  have hs := polyScan (fun q b => (f q b, [])) (fun q => [out q]) q₀
  have hhead : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)
  have h := hs.comp hhead
  have he : (fun x : List Bool => x.headD false) ∘
      scan (fun q b => (f q b, [])) (fun q => [out q]) q₀ = fun l => out (l.foldl f q₀) := by
    funext l; simp [scan_silent]
  exact he ▸ h

private theorem polyIsEmpty : IsPolyTime (fun l : List Bool => l.isEmpty) := by
  have h := polyFold (fun (_ : Bool) _ => false) true id
  have hf : ∀ (l : List Bool) (b : Bool),
      l.foldl (fun (_ : Bool) _ => false) b = (l.isEmpty && b) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro b; simp [ih]
  have he : (fun l : List Bool => id (l.foldl (fun (_ : Bool) _ => false) true)) =
      fun l => l.isEmpty := by
    funext l; simp [hf]
  exact he ▸ h

private theorem polySnd : IsPolyTime (Prod.snd : List Bool × List Bool → List Bool) :=
  isPolyTime_swap.comp Cslib.Complexity.isPolyTime_fst

private theorem polyFst : IsPolyTime (Prod.fst : List Bool × List Bool → List Bool) :=
  Cslib.Complexity.isPolyTime_fst

private theorem polyVerify : IsPolyTime verify := by
  have hfR : IsPolyTime fR := polyField _ _
  have hfC : IsPolyTime fC := polyField _ _
  have hfP : IsPolyTime fP := hfR.comp (polyField _ _)
  have hfS : IsPolyTime fS := hfR.comp (polyField _ _)
  have heN : IsPolyTime eN := Cslib.Complexity.PolynomialEncoding.isPolyTime_clampedUnary
  have huP : IsPolyTime uP := hfP.comp (polyBlocks _ _ _)
  have heK : IsPolyTime eK :=
    (polyAppend (heN.comp polyDelimit) (polyAppend huP (polyAppend huP (polyConst _)))).comp
      Cslib.Complexity.PolynomialEncoding.isPolyTime_clampedUnary
  have hkgX : IsPolyTime kgX := polyAppend (polyConst _) (polyAppend (heK.comp (polyMapT _ _)) huP)
  have hkgW : IsPolyTime kgW := heK.comp (polyMapT _ _)
  have hkg : IsPolyTime (fun x => Cslib.Complexity.Karp.KGVerify.kgCheck .clique (kgX x) (kgW x)) :=
    (polyPair' hkgX hkgW).comp (Cslib.Complexity.Karp.isPolyTime_kgCheck .clique)
  have hxB : IsPolyTime xB :=
    polyAppend (heN.comp polyDelimit)
      (polyAppend (hfP.comp polyDelimit) (polyAppend (polyConst _) heN))
  have hwB : IsPolyTime wB := hfP.comp (polyRecT _ _)
  have hB : IsPolyTime (fun x => gcCheck (xB x) (wB x)) :=
    (polyPair' hxB hwB).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hxC : IsPolyTime xC :=
    polyAppend (heN.comp polyDelimit) (polyAppend
      (((polyAppend (hfS.comp polyDelimit) (hfS.comp (polyScan _ _ _))).comp polyDelimit).comp
        polyDelimit) (polyConst _))
  have hC : IsPolyTime (fun x => gcCheck (xC x) wC) :=
    (polyPair' hxC (polyConst wC)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have he1 : IsPolyTime (fun x => (fC x).isEmpty) := hfC.comp polyIsEmpty
  have he2 : IsPolyTime (fun x => (fS x).isEmpty) := hfS.comp polyIsEmpty
  have hist : IsPolyTime istar := by
    have h := IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.and he1 he2)
      (IsPolyTime.combine (fun a b => !a && b) he1 hC)
    have he : (fun x => ((fC x).isEmpty && (fS x).isEmpty) ||
        (!(fC x).isEmpty && gcCheck (xC x) wC)) = istar := by
      funext x; unfold istar; cases (fC x).isEmpty <;> simp
    exact he ▸ h
  have hokX : IsPolyTime okX :=
    IsPolyTime.combine Bool.and polyUndelimitIsSome (hfR.comp polyUndelimitIsSome)
  have hokW : IsPolyTime okW :=
    IsPolyTime.combine Bool.and polyUndelimitIsSome ((polyField _ _).comp polyUndelimitBlocksIsSome)
  have hs1 : IsPolyTime s1 := (polyField _ _).comp (polyFold s1Step _ fun st => st.2.2.2)
  have hs2 : IsPolyTime s2 := (polyField _ _).comp (polyFold chStep 0 fun q => decide (q = 3))
  have hnA : IsPolyTime nA := polyMapT _ _
  have heA : IsPolyTime eA :=
    polyAppend (hfP.comp (polyRecT _ _)) (polyAppend (hfP.comp (polyRecT _ _))
      (((polyAppend ((polyAppend (polyConst _) hfS).comp polyDelimit) (polyConst _))).comp
        polyDelimit))
  have hkA : IsPolyTime kA := heN.comp (polyMapT _ _)
  have hxA : IsPolyTime xA :=
    polyAppend (hnA.comp polyDelimit) (polyAppend (heA.comp polyDelimit) hkA)
  have hwA : IsPolyTime wA :=
    polyAppend ((polyField _ _).comp (polyScan _ _ _)) (polyAppend ((polyField _ _).comp
      (polyScan _ _ _)) (((polyField _ _).comp polyDelimit).comp polyDelimit))
  have hA : IsPolyTime (fun q : List Bool × List Bool => gcCheck (xA q.1) (wA q.2)) :=
    (((hxA.map_fst.comp isPolyTime_swap).comp hwA.map_fst).comp isPolyTime_swap).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have x1 := fun {g : List Bool → Bool} (hg : IsPolyTime g) =>
    (polyFst.comp hg : IsPolyTime (fun q : List Bool × List Bool => g q.1))
  have x2 := fun {g : List Bool → Bool} (hg : IsPolyTime g) =>
    (polySnd.comp hg : IsPolyTime (fun q : List Bool × List Bool => g q.2))
  exact polyCombinePair (polyCombinePair (polyCombinePair (polyCombinePair (polyCombinePair
    (polyCombinePair (polyCombinePair (x1 hokX) (x1 hkg)) (x1 hB)) (x1 hist)) (x2 hokW)) hA)
    (x2 hs1)) (x2 hs2)

/-- **TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem balancedKnockoutTournamentFixing_mem_NP :
    balancedKnockoutTournamentFixingDec ∈ Cslib.Complexity.NP := by
  refine ⟨12 * Polynomial.X ^ 2 + 19 * Polynomial.X + 7, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := verify_complete h
    refine ⟨w, ?_, hv⟩
    simpa using hw
  · rintro ⟨w, -, hv⟩
    exact verify_sound hv

end MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing
