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
import Mathlib.Tactic

/-!
# TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP

Work in progress.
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

/-- The interleaving `a₀ b₀ a₁ b₁ …` of two lists, as a list of pairs. -/
private def pairsOf : List Bool → List Bool → List (Bool × Bool) := List.zip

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
after its first field and `m` its length, `cs` the champion's code, `t` a second player and `I`
the interleaved codes of the records. -/
private noncomputable def okD (c : ℕ) (P : List (ℕ × ℕ)) (s r m : ℕ) (cs : List Bool) (t : ℕ)
    (I : List (List Bool)) : Bool :=
  let N := 2 ^ min c r
  (P.length == (Cslib.Complexity.Karp.pairs (min N (2 * P.length + 2))).length) &&
    ok N (2 * N) P (P.map fun e => (2 * e.1 + 1, 2 * e.2 + 1)) &&
    (if c = 0 then s == 0 else ok N 2 [(s, t)] [(0, 1)]) &&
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
private theorem feasible_of_okD {c : ℕ} {P : List (ℕ × ℕ)} {s r m : ℕ} {cs : List Bool} {t : ℕ}
    {I : List (List Bool)} (hr : 6 * P.length + 1 ≤ r) (h : okD c P s r m cs t I = true) :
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
      exact (hr' (s, t) (by simp)).1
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
      okD c P s r m (code (pos s) (wins s) c) (if s + 1 < 2 ^ c then s + 1 else 0)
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
      have hs1 : single N 2 (s, if s + 1 < N then s + 1 else 0, 0, 1) = true := by
        rw [single_iff]
        dsimp only
        split_ifs with h
        · exact ⟨hsN, h, by norm_num, by norm_num, by omega, by norm_num⟩
        · exact ⟨hsN, by omega, by norm_num, by norm_num, by omega, by norm_num⟩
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

end MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing
