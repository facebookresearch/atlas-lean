/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegman
public import CSLibExt.Crypto.SymmetricKey.CarterWegmanPRF
import CSLibExt.Crypto.Hash.Birthday

/-!
# Security of the Carter–Wegman MAC with a difference-unpredictable hash

The Carter–Wegman MAC (Boneh and Shoup, Section 7.4, `CarterWegman.carterWegman`) tags a message
`m` under the key `(k₁, k₂)` with `(r, H(k₁, m) + F(k₂, r))` for a fresh uniform randomizer `r`.
This file proves Boneh and Shoup's Theorem 7.9 for a hash `H` that is an `ε`-DUF in the per-pair
form of Definition 7.5 (`CarterWegman.IsDifferenceUnpredictable`): every pair of distinct messages
has every hash difference with probability at most `ε` under a uniform key. That bound takes the
place of the advantage `DUFadv[B_H, H]` of the theorem's difference adversary.

* `IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le`: Games 1 and 2
  of the proof. Against the Carter–Wegman MAC built from a truly random function `f : R → T`,
  which serves as its own key, a forger with any coins that makes at most `Q` tagging queries
  outputs a strong forgery (Attack Game 6.1) with probability at most
  `ε + Q² / (2 |R|) + 1 / |T|`. Each term bounds one way to forge in the proof. `ε`: the forgery
  `(m, (r, v))` reuses the randomizer of a signed pair `(mⱼ, (r, vⱼ))`, so that `m ≠ mⱼ` and
  `H(k₁, m) - H(k₁, mⱼ) = v - vⱼ` (equation (7.31)), while the forger's view does not depend on
  `k₁` as long as the tagging queries get distinct randomizers. `Q² / (2 |R|)`: two tagging
  queries get the same randomizer (Remark 7.6). `1 / |T|`: the forgery uses a fresh randomizer
  `r`, and `f(r)` is independent of the forger's view.
* `IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_le`: Theorem 7.9, bound (7.24),
  with `ε` in place of `DUFadv[B_H, H]`. With the PRF step
  (`CarterWegman.advantage_macStrongGame_carterWegman_eq_prfAdvantage`, equation (7.26)), a forger
  with uniform coins forges with probability at most `PRFadv[B_F, F] + ε + Q² / (2 |R|) + 1 / |T|`
  for the PRF adversary `B_F = CarterWegman.prfReduction H Q A.forge`.

**Not in this file.** The computational form of (7.24), with the advantage of an explicit
difference adversary `B_H` in the difference experiment of Attack Game 7.3; the asymptotic
statement that the MAC is secure; and the nonce-based Theorem 7.10.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 6.1 (Attack Game 6.1) and Section 7.4 (Definition 7.5, Theorem 7.9 and its proof,
  equations (7.24)–(7.31), Remarks 7.5 and 7.6).
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- The full run of a forger on a presampled randomizer tape: `runTape` with the Carter–Wegman
answers `(r, H k₁ m + f r)` and the transcript attached by `withLog`, returning the output and
the transcript (`none` if the tape runs out, which the query bound rules out). -/
private def runFullOpt {KH M R T : Type*} [Add T] (H : KH → M → T)
    (c : OracleComp M (R × T) (M × (R × T))) (Q : ℕ) (k1 : KH) (f : R → T)
    (ρ : Fin Q → R) : Option ((M × (R × T)) × List (M × (R × T))) :=
  OracleComp.runTape (fun m r => (r, H k1 m + f r)) none (fun a _ _ => some a)
    (OracleComp.withLog [] c) Q ρ

/-- The win check of Attack Game 6.1 on a full run: the forgery verifies and the signed pair is
not among the logged pairs. -/
private def winPred {KH M R T : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (k1 : KH) (f : R → T)
    : Option ((M × (R × T)) × List (M × (R × T))) → Bool
  | none => false
  | some a => decide (a.1.2.2 = H k1 a.1.1 + f a.1.2.1) && decide (a.1 ∉ a.2)

/-- The randomizers appearing in a transcript. -/
private def logRands {M R T : Type*} : List (M × (R × T)) → List R :=
  List.map fun q => q.2.1

/-- The forgery uses a randomizer no tagging query got. -/
private def freshOf {M R T : Type*} [DecidableEq R]
    (V : (M × (R × T)) × List (M × (R × T))) : Bool :=
  decide (V.1.2.1 ∉ logRands V.2)

/-- The win event of Game 1 on the joint space of keys, functions, coins and tapes. -/
private def winEv {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (k1, f, s, ρ) => winPred H k1 f (runFullOpt H (A.forge s) Q k1 f ρ)

/-- The randomizer-collision event, aligned with `collisionGame`. -/
private noncomputable def badEv {KH R T S : Type*} (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (_, _, _, ρ) => !(@decide (Function.Injective ρ) (Classical.propDecidable _))

/-- The fresh-randomizer event on the joint space. -/
private def freshEv {KH M R T S : Type*} [Add T] [DecidableEq R] (H : KH → M → T)
    (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | (k1, f, s, ρ) => match runFullOpt H (A.forge s) Q k1 f ρ with
    | none => false
    | some V => freshOf V

/-- A win with no collision and a fresh forgery randomizer. -/
private noncomputable def eFresh {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | ω => winEv H A Q ω && !badEv Q ω && freshEv H A Q ω

/-- A win with no collision and a reused forgery randomizer. -/
private noncomputable def eReuse {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    : KH × (R → T) × S × (Fin Q → R) → Bool
  | ω => winEv H A Q ω && !badEv Q ω && !freshEv H A Q ω

/-- The joint distribution of Game 1 after eager sampling: coins, tape, hash key, function. -/
private noncomputable def jointPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ) : PMF (KH × (R → T) × S × (Fin Q → R)) :=
  coins.bind fun s => (uniformOfFintype (Fin Q → R)).bind fun ρ =>
    (uniformOfFintype KH).bind fun k1 =>
      (uniformOfFintype (R → T)).map fun f => (k1, f, s, ρ)

/-- One branch of the joint distribution, at fixed forger coins and tape. -/
private noncomputable def branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) (s : S) (ρ : Fin Q → R) : PMF Bool :=
  (uniformOfFintype KH).bind fun k1 =>
    (uniformOfFintype (R → T)).map fun f => E (k1, f, s, ρ)

/-- Pushing a joint event inside the binds exposes the branches. -/
private theorem map_jointPMF_eq_bind_branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) :
    (jointPMF coins Q).map E = coins.bind fun s =>
      (uniformOfFintype (Fin Q → R)).bind fun ρ => branchPMF Q E s ρ := by
  simp only [jointPMF, branchPMF, PMF.map_bind, PMF.map_comp]
  rfl

/-- Coin fixing for the joint distribution: some coins and tape do at least as well. -/
private theorem exists_winProb_le_branchPMF {KH R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) :
    ∃ s ρ, winProb ((jointPMF coins Q).map E) ≤ winProb (branchPMF Q E s ρ) := by
  rw [map_jointPMF_eq_bind_branchPMF]
  obtain ⟨s, _, hs⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le coins
    (fun s => (uniformOfFintype (Fin Q → R)).bind fun ρ => branchPMF Q E s ρ) true
  obtain ⟨ρ, _, hρ⟩ := Cslib.Probability.PMF.exists_mem_support_bind_apply_le
    (uniformOfFintype (Fin Q → R)) (fun ρ => branchPMF Q E s ρ) true
  exact ⟨s, ρ, ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hs.trans hρ)⟩

/-- A branch is a uniform map over the hash key and the function. -/
private theorem branchPMF_eq_map_uniform {KH R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (Q : ℕ)
    (E : KH × (R → T) × S × (Fin Q → R) → Bool) (s : S) (ρ : Fin Q → R) :
    branchPMF Q E s ρ =
      (uniformOfFintype (KH × (R → T))).map fun k => E (k.1, k.2, s, ρ) := by
  simp only [branchPMF, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
    PMF.map_comp]
  rfl

/-- Entries of `pre` persist in the log of a `withLog` tape run. -/
private theorem pre_mem_log {M R T α : Type*} (e : M → R → R × T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape e none (fun a _ _ => some a)
      (OracleComp.withLog pre c) n ρ = some V) :
    ∀ x ∈ pre, x ∈ V.2 := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun
      cases hrun
      intro x hx
      exact hx
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          intro x hx
          exact ih _ _ _ _ hrun x (List.mem_append.mpr (Or.inl hx))

/-- A `withLog` tape run only depends on the function at the logged randomizers. -/
private theorem runTape_withLog_congr {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f f' : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hagree : ∀ r ∈ logRands V.2, f r = f' r) :
    OracleComp.runTape (fun m r => (r, H k1 m + f' r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun ⊢
      exact hrun
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun ⊢
          have hmem : (m, (ρ 0, H k1 m + f (ρ 0))) ∈ V.2 :=
            pre_mem_log _ _ _ _ _ _ hrun _
              (List.mem_append.mpr (Or.inr (by simp)))
          have hρ : ρ 0 ∈ logRands V.2 :=
            List.mem_map.mpr ⟨(m, (ρ 0, H k1 m + f (ρ 0))), hmem, rfl⟩
          have hag : f (ρ 0) = f' (ρ 0) := hagree _ hρ
          rw [← hag]
          exact ih _ _ _ _ hrun

/-- Updating the function at an unlogged randomizer preserves the full run. -/
private theorem runFullOpt_update {KH M R T : Type*} [Add T]
    (H : KH → M → T) (c : OracleComp M (R × T) (M × (R × T))) (Q : ℕ)
    (k1 : KH) (f : R → T) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (hrun : runFullOpt H c Q k1 f ρ = some V)
    (f' : R → T) (hagree : ∀ r ∈ logRands V.2, f r = f' r) :
    runFullOpt H c Q k1 f' ρ = some V := by
  simp only [runFullOpt] at hrun ⊢
  exact runTape_withLog_congr H k1 f f' c [] Q ρ V hrun hagree

/-- Game 1 is the joint distribution mapped by the win event (eager sampling of the tapes). -/
private theorem macStrongGame_carterWegman_randomFunction_eq_map_winEv {KH M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R] [Fintype T]
    [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hA : A.QueryBounded Q) :
    macStrongGame (carterWegman H fun f : R → T => f) A =
      (jointPMF A.coins Q).map (winEv H A Q) := by
  have htape : ∀ (k : KH × (R → T)) (s : S),
      PMF.map (fun p : (M × (R × T)) × List (M × (R × T)) =>
          decide (p.1.2.2 = H k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2))
        (OracleComp.evalLog (fun m => PMF.map (fun r => (r, H k.1 m + k.2 r))
          (uniformOfFintype R)) (A.forge s)) =
      PMF.map (fun ρ : Fin Q → R => OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r))
          false
          (fun a _ _ => decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
          (OracleComp.withLog [] (A.forge s)) Q ρ)
        (uniformOfFintype (Fin Q → R)) :=
    fun k s => OracleComp.map_evalLog_eq_runTape _ _ false (hA s)
  have hrun : ∀ (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R),
      OracleComp.runTape (fun m r => (r, H k1 m + f r)) false
        (fun a _ _ => decide (a.1.2.2 = H k1 a.1.1 + f a.1.2.1) && decide (a.1 ∉ a.2))
        (OracleComp.withLog [] (A.forge s)) Q ρ = winEv H A Q (k1, f, s, ρ) := by
    intro k1 f s ρ
    have hcomp := OracleComp.comp_runTape (winPred H k1 f)
      (fun m r => (r, H k1 m + f r)) none (fun a _ _ => some a)
      (OracleComp.withLog [] (A.forge s)) Q ρ
    simp only [winPred, winEv, runFullOpt] at hcomp ⊢
    exact hcomp.symm
  simp only [macStrongGame, carterWegman, htape, map_jointPMF_eq_bind_branchPMF]
  rw [PMF.bind_comm _ A.coins _]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  have hswap : ∀ (s : S),
      ((uniformOfFintype (KH × (R → T))).bind fun k =>
        (uniformOfFintype (Fin Q → R)).bind fun ρ => PMF.pure
          (OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r)) false
            (fun a _ _ =>
              decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
            (OracleComp.withLog [] (A.forge s)) Q ρ)) =
      ((uniformOfFintype (Fin Q → R)).bind fun ρ =>
        (uniformOfFintype (KH × (R → T))).bind fun k => PMF.pure
          (OracleComp.runTape (fun m r => (r, H k.1 m + k.2 r)) false
            (fun a _ _ =>
              decide (a.1.2.2 = H k.1 a.1.1 + k.2 a.1.2.1) && decide (a.1 ∉ a.2))
            (OracleComp.withLog [] (A.forge s)) Q ρ)) :=
    fun s => PMF.bind_comm _ _ _
  simp only [hswap]
  have hconv : ∀ (g : (R → T) → Bool),
      (uniformOfFintype (R → T)).map g =
        (uniformOfFintype (R → T)).bind fun f => PMF.pure (g f) :=
    fun g => (PMF.bind_pure_comp g _).symm
  congr 1
  funext s
  congr 1
  funext ρ
  simp only [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, branchPMF, hconv]
  congr 1
  funext k1
  congr 1
  funext f
  exact congrArg PMF.pure (hrun k1 f s ρ)

/-- The win splits into fresh, reused and collision events. -/
private theorem split3 {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) :
    winProb ((jointPMF A.coins Q).map (winEv H A Q)) ≤
      winProb ((jointPMF A.coins Q).map (eFresh H A Q)) +
        winProb ((jointPMF A.coins Q).map (eReuse H A Q)) +
          winProb ((jointPMF (KH := KH) (R := R) (T := T) (S := S) A.coins Q).map
            (badEv Q)) := by
  have hcov : ∀ ω : KH × (R → T) × S × (Fin Q → R), winEv H A Q ω = true →
      ∃ j < 3, (if j = 0 then eFresh H A Q ω
        else if j = 1 then eReuse H A Q ω else badEv Q ω) = true := by
    intro ω hwin
    obtain ⟨k1, f, s, ρ⟩ := ω
    simp only [eFresh, eReuse] at hwin ⊢
    cases hb : badEv Q (k1, f, s, ρ) <;> cases hf : freshEv H A Q (k1, f, s, ρ)
    · exact ⟨1, by norm_num, by simp [hwin]⟩
    · exact ⟨0, by norm_num, by simp [hwin]⟩
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by simp⟩
  have hunion := Cslib.Crypto.EncryptThenMac.apply_true_map_le_sum
    (jointPMF A.coins Q) hcov
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hunion
  simp only [ite_true, (by decide : (1 : ℕ) ≠ 0), ite_false,
    (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ite_false] at hunion
  have hne : ∀ (G : PMF Bool), G true ≠ ⊤ := fun G => PMF.apply_ne_top _ _
  have hsum_ne : (((jointPMF A.coins Q).map (eFresh H A Q)) true +
      ((jointPMF A.coins Q).map (eReuse H A Q)) true +
      ((jointPMF (KH := KH) (R := R) (T := T) (S := S) A.coins Q).map
        (badEv Q)) true) ≠ ⊤ := by
    rw [ENNReal.add_ne_top, ENNReal.add_ne_top]
    exact ⟨⟨hne _, hne _⟩, hne _⟩
  have h12 : (((jointPMF A.coins Q).map (eFresh H A Q)) true +
      ((jointPMF A.coins Q).map (eReuse H A Q)) true) ≠ ⊤ := by
    rw [ENNReal.add_ne_top]
    exact ⟨hne _, hne _⟩
  have hle := ENNReal.toReal_mono hsum_ne hunion
  rw [ENNReal.toReal_add h12 (hne _), ENNReal.toReal_add (hne _) (hne _)] at hle
  simp only [winProb]
  exact hle

/-- Mapping a constant function gives a point mass. -/
private theorem map_const_bool {α : Type*} (p : PMF α) (b : Bool) :
    p.map (fun _ => b) = PMF.pure b := by
  have heq : (fun _ : α => b) = Function.const α b := rfl
  rw [heq, PMF.map_const]

/-- The collision event has at most the birthday probability. -/
private theorem winProb_map_badEv_le {KH R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] (coins : PMF S)
    (Q : ℕ) :
    winProb ((jointPMF (KH := KH) (R := R) (T := T) (S := S) coins Q).map
        (badEv Q)) ≤ (Q : ℝ) ^ 2 / (2 * Fintype.card R) := by
  have hconv : ∀ (g : (Fin Q → R) → Bool),
      (uniformOfFintype (Fin Q → R)).bind (fun ρ => PMF.pure (g ρ)) =
        (uniformOfFintype (Fin Q → R)).map g :=
    fun g => PMF.bind_pure_comp g _
  have hcollapse : (jointPMF (KH := KH) (R := R) (T := T) (S := S) coins Q).map
      (badEv Q) = Cslib.Crypto.Birthday.collisionGame R Q := by
    simp only [jointPMF, badEv, PMF.map_bind, PMF.map_comp, Function.comp_def,
      map_const_bool, PMF.bind_const, hconv,
      Cslib.Crypto.Birthday.collisionGame]
    congr 1
    funext ρ
    by_cases h : Function.Injective ρ <;> simp [h]
  rw [hcollapse]
  have hle := Cslib.Crypto.Birthday.collisionProb_le R Q
  have hcard : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hQQ : (Q : ℝ) * ((Q : ℝ) - 1) ≤ (Q : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (0 : ℝ) < 2 * Fintype.card R := by linarith
  calc winProb (Cslib.Crypto.Birthday.collisionGame R Q)
      = Cslib.Crypto.Birthday.collisionProb R Q := rfl
    _ ≤ (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R) := hle
    _ ≤ (Q : ℝ) ^ 2 / (2 * Fintype.card R) := (div_le_div_iff_of_pos_right h2).mpr hQQ

/-- A fresh win gives a verifying fresh pair at an unlogged randomizer. -/
private theorem eFresh_true {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (h : eFresh H A Q (k1, f, s, ρ) = true) :
    ∃ V, runFullOpt H (A.forge s) Q k1 f ρ = some V ∧
      V.1.2.2 = H k1 V.1.1 + f V.1.2.1 ∧ V.1 ∉ V.2 ∧ V.1.2.1 ∉ logRands V.2 := by
  cases hrun : runFullOpt H (A.forge s) Q k1 f ρ with
  | none =>
      simp only [eFresh, winEv, hrun, winPred, Bool.and_eq_true] at h
      cases h.1.1
  | some V =>
      simp only [eFresh, winEv, hrun, winPred, freshEv, freshOf, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨hwinbad, hfresh⟩ := h
      obtain ⟨⟨hver, hpair⟩, -⟩ := hwinbad
      exact ⟨V, rfl, hver, hpair, hfresh⟩

/-- Retagging the function at the forgery randomizer of a run (the identity off wins). -/
private def retag {KH M R T S : Type*} [Add T] [DecidableEq R] (H : KH → M → T)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) (k : KH × (R → T))
    (t : T) : R → T :=
  match runFullOpt H (A.forge s) Q k.1 k.2 ρ with
  | none => k.2
  | some V => Function.update k.2 V.1.2.1 t

/-- Retagging at a fresh forgery randomizer preserves the run. -/
private theorem runFullOpt_update_fresh {KH M R T S : Type*} [Add T] [DecidableEq R]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (hrun : runFullOpt H (A.forge s) Q k1 f ρ = some V)
    (hfresh : V.1.2.1 ∉ logRands V.2) (t : T) :
    runFullOpt H (A.forge s) Q k1 (Function.update f V.1.2.1 t) ρ = some V := by
  have hagree : ∀ r' ∈ logRands V.2, f r' = Function.update f V.1.2.1 t r' := by
    intro r' hr'
    have hne : r' ≠ V.1.2.1 := by
      intro h
      rw [h] at hr'
      exact hfresh hr'
    exact (Function.update_of_ne hne t f).symm
  exact runFullOpt_update H (A.forge s) Q k1 f ρ V hrun _ hagree

/-- Counting fresh wins: retagging the fresh forgery randomizer is injective. -/
private theorem card_eFresh_mul_le {KH M R T S : Type*} [Fintype KH] [Fintype R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) :
    (Finset.univ.filter fun k : KH × (R → T) => eFresh H A Q (k.1, k.2, s, ρ)).card *
      Fintype.card T ≤ Fintype.card (KH × (R → T)) := by
  rw [← Finset.card_univ (α := T), ← Finset.card_product,
    ← Finset.card_univ (α := KH × (R → T))]
  refine Finset.card_le_card_of_injOn
    (fun p : (KH × (R → T)) × T => (p.1.1, retag H A Q s ρ p.1 p.2))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  have key : ∀ (k : KH × (R → T)), eFresh H A Q (k.1, k.2, s, ρ) = true → ∀ t : T,
      runFullOpt H (A.forge s) Q k.1 (retag H A Q s ρ k t) ρ =
        runFullOpt H (A.forge s) Q k.1 k.2 ρ := by
    intro k hk t
    obtain ⟨k1, f⟩ := k
    obtain ⟨V, hrun, -, -, hfresh⟩ := eFresh_true H A Q k1 f s ρ hk
    have hretag : retag H A Q s ρ (k1, f) t = Function.update f V.1.2.1 t := by
      simp only [retag, hrun]
    rw [hretag, runFullOpt_update_fresh H A Q k1 f s ρ V hrun hfresh t, hrun]
  rintro ⟨⟨k1, f⟩, t⟩ hf ⟨⟨k1', f'⟩, t'⟩ hf' heq
  simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
    Finset.coe_univ, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hf hf' heq
  obtain ⟨V, hrun, hver, -, hfresh⟩ := eFresh_true H A Q k1 f s ρ hf
  obtain ⟨V', hrun', hver', -, hfresh'⟩ := eFresh_true H A Q k1' f' s ρ hf'
  have hretag : retag H A Q s ρ (k1, f) t = Function.update f V.1.2.1 t := by
    simp only [retag, hrun]
  have hretag' : retag H A Q s ρ (k1', f') t' = Function.update f' V'.1.2.1 t' := by
    simp only [retag, hrun']
  have hk1 : k1 = k1' := congrArg Prod.fst heq
  have hret : retag H A Q s ρ (k1, f) t = retag H A Q s ρ (k1', f') t' :=
    congrArg Prod.snd heq
  have hV : V = V' := by
    have e1 := key (k1, f) hf t
    have e2 := key (k1', f') hf' t'
    rw [hrun] at e1
    rw [hrun'] at e2
    rw [hret, hk1] at e1
    exact Option.some_inj.mp (e1.symm.trans e2)
  have ht : t = t' := by
    rw [hretag, hretag', hV] at hret
    have h1 := congrFun hret V'.1.2.1
    rwa [Function.update_self, Function.update_self] at h1
  have hf_eq : f = f' := by
    have hfr : V.1.2.2 - H k1 V.1.1 = f V.1.2.1 := by rw [hver]; abel
    have hfr' : V'.1.2.2 - H k1' V'.1.1 = f' V'.1.2.1 := by rw [hver']; abel
    have e1 : f = Function.update (retag H A Q s ρ (k1, f) t) V.1.2.1
        (V.1.2.2 - H k1 V.1.1) := by
      rw [hretag, Function.update_idem, hfr, Function.update_eq_self]
    have e2 : f' = Function.update (retag H A Q s ρ (k1', f') t') V'.1.2.1
        (V'.1.2.2 - H k1' V'.1.1) := by
      rw [hretag', Function.update_idem, hfr', Function.update_eq_self]
    rw [e1, e2, hret, hV, hk1]
  rw [hk1, hf_eq, ht]

/-- The fresh-randomizer branch wins with probability at most `1 / |T|`. -/
private theorem winProb_branchPMF_eFresh_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S)
    (ρ : Fin Q → R) :
    winProb (branchPMF Q (eFresh H A Q) s ρ) ≤ 1 / Fintype.card T := by
  rw [branchPMF_eq_map_uniform, winProb_map_uniform]
  have hcard := card_eFresh_mul_le H A Q s ρ
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hK : (0 : ℝ) < Fintype.card (KH × (R → T)) := Nat.cast_pos.mpr
    Fintype.card_pos
  have hfilter : (Finset.univ.filter
      fun k : KH × (R → T) => (fun k => eFresh H A Q (k.1, k.2, s, ρ)) k = true) =
      Finset.univ.filter fun k : KH × (R → T) => eFresh H A Q (k.1, k.2, s, ρ) :=
    rfl
  have heq : (1 : ℝ) / Fintype.card T * Fintype.card (KH × (R → T)) =
      Fintype.card (KH × (R → T)) / Fintype.card T := by
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  rw [hfilter, div_le_iff₀ hK, heq, le_div_iff₀ hT]
  exact_mod_cast hcard

/-- A reused win gives a verifying fresh pair at a logged randomizer. -/
private theorem eReuse_true {KH M R T S : Type*} [Add T] [DecidableEq M] [DecidableEq R]
    [DecidableEq T] (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ)
    (k1 : KH) (f : R → T) (s : S) (ρ : Fin Q → R)
    (h : eReuse H A Q (k1, f, s, ρ) = true) :
    ∃ V, runFullOpt H (A.forge s) Q k1 f ρ = some V ∧
      V.1.2.2 = H k1 V.1.1 + f V.1.2.1 ∧ V.1 ∉ V.2 ∧ V.1.2.1 ∈ logRands V.2 := by
  cases hrun : runFullOpt H (A.forge s) Q k1 f ρ with
  | none =>
      simp only [eReuse, winEv, hrun, winPred, Bool.and_eq_true] at h
      cases h.1.1
  | some V =>
      simp only [eReuse, winEv, hrun, winPred, freshEv, freshOf, Bool.and_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨hwinbad, hfr⟩ := h
      obtain ⟨⟨hver, hpair⟩, -⟩ := hwinbad
      have hmem : V.1.2.1 ∈ logRands V.2 := by
        by_cases hmem : V.1.2.1 ∈ logRands V.2
        · exact hmem
        · simp [hmem] at hfr
      exact ⟨V, rfl, hver, hpair, hmem⟩

/-- On an injective tape, the logged randomizers of a run are distinct. -/
private theorem nodup_logRands {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hinj : Function.Injective ρ) (hnodup : List.Nodup (logRands pre))
    (hdisj : ∀ r ∈ logRands pre, ∀ i : Fin n, ρ i ≠ r) :
    List.Nodup (logRands V.2) := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun
      cases hrun
      exact hnodup
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          have htail_inj : Function.Injective (Fin.tail ρ) := by
            intro i j hij
            exact Fin.succ_inj.mp (hinj hij)
          have hpre' : logRands (pre ++ [(m, (ρ 0, H k1 m + f (ρ 0)))]) =
              logRands pre ++ [ρ 0] := by
            simp [logRands]
          have hnotmem : ρ 0 ∉ logRands pre := fun h => hdisj _ h 0 rfl
          have hnodup' : List.Nodup
              (logRands (pre ++ [(m, (ρ 0, H k1 m + f (ρ 0)))])) := by
            rw [hpre', List.nodup_append]
            refine ⟨hnodup, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
            intro r hr b hb
            simp only [List.mem_singleton] at hb
            rw [hb]
            intro h
            rw [h] at hr
            exact hnotmem hr
          have hdisj' : ∀ r ∈ logRands (pre ++ [(m, (ρ 0, H k1 m + f (ρ 0)))])
              , ∀ (i : Fin n), Fin.tail ρ i ≠ r := by
            intro r hr i
            rw [hpre'] at hr
            simp only [List.mem_append, List.mem_singleton] at hr
            cases hr with
            | inl hr =>
                exact hdisj r hr i.succ
            | inr hr =>
                rw [hr]
                intro hcon
                have : i.succ = 0 := hinj hcon
                exact Fin.succ_ne_zero i this
          exact ih _ _ _ _ hrun htail_inj hnodup' hdisj'

/-- Every logged answer satisfies the Carter–Wegman equation. -/
private theorem logged_answer {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (hrun : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hpre : ∀ x ∈ pre, x.2.2 = H k1 x.1 + f x.2.1) :
    ∀ x ∈ V.2, x.2.2 = H k1 x.1 + f x.2.1 := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at hrun
      cases hrun
      exact hpre
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          cases hrun
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at hrun
          have hpre' : ∀ x ∈ pre ++ [(m, (ρ 0, H k1 m + f (ρ 0)))],
              x.2.2 = H k1 x.1 + f x.2.1 := by
            intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            cases hx with
            | inl hx => exact hpre x hx
            | inr hx => rw [hx]
          exact ih _ _ _ _ hrun hpre'

/-- A function matching a run's answers reproduces the run. -/
private theorem runTape_withLog_matches {KH M R T α : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (f' : R → T)
    (c : OracleComp M (R × T) α) (pre : List (M × (R × T))) (n : ℕ)
    (ρ : Fin n → R) (V : α × List (M × (R × T)))
    (k1₀ : KH) (f₀ : R → T)
    (href : OracleComp.runTape (fun m r => (r, H k1₀ m + f₀ r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V)
    (hmatch : ∀ x ∈ V.2, H k1 x.1 + f' x.2.1 = x.2.2) :
    OracleComp.runTape (fun m r => (r, H k1 m + f' r)) none
      (fun a _ _ => some a) (OracleComp.withLog pre c) n ρ = some V := by
  induction c generalizing pre n ρ with
  | pure a =>
      simp only [OracleComp.withLog, OracleComp.runTape] at href ⊢
      exact href
  | liftBind m k ih =>
      cases n with
      | zero =>
          simp only [OracleComp.withLog, OracleComp.runTape] at href
          cases href
      | succ n =>
          simp only [OracleComp.withLog, OracleComp.runTape] at href ⊢
          have hmem : (m, (ρ 0, H k1₀ m + f₀ (ρ 0))) ∈ V.2 :=
            pre_mem_log _ _ _ _ _ _ href _
              (List.mem_append.mpr (Or.inr (by simp)))
          have hmatch' : H k1 m + f' (ρ 0) = H k1₀ m + f₀ (ρ 0) := hmatch _ hmem
          have hans : (ρ 0, H k1 m + f' (ρ 0)) = (ρ 0, H k1₀ m + f₀ (ρ 0)) := by
            rw [hmatch']
          rw [hans]
          exact ih _ _ _ _ href

/-- Folding updates over logged pairs preserves values off their randomizers. -/
private theorem fold_update_preserves {M R T : Type*} [DecidableEq R]
    (l : List (M × (R × T))) (c : (M × (R × T)) → T) :
    ∀ (g : R → T) (r : R) (_ : r ∉ List.map (fun x : M × (R × T) => x.2.1) l),
      (l.foldl (fun g x => Function.update g x.2.1 (c x)) g) r = g r := by
  induction l with
  | nil =>
      intro g r _
      rfl
  | cons y l ih =>
      intro g r hr
      simp only [List.map_cons, List.mem_cons] at hr
      have hne : r ≠ y.2.1 := fun h => hr (Or.inl h)
      have hr' : r ∉ List.map (fun x : M × (R × T) => x.2.1) l :=
        fun h => hr (Or.inr h)
      simp only [List.foldl_cons]
      rw [ih _ _ hr']
      exact Function.update_of_ne hne _ _

/-- Folding forced values over logged pairs sets each randomizer (needs distinctness). -/
private theorem fold_update_mem {M R T : Type*} [DecidableEq R]
    (l : List (M × (R × T))) (c : (M × (R × T)) → T) :
    ∀ (g : R → T) (_ : List.Nodup (List.map (fun x : M × (R × T) => x.2.1) l))
      (x : M × (R × T)) (_ : x ∈ l),
      (l.foldl (fun g x => Function.update g x.2.1 (c x)) g) x.2.1 = c x := by
  induction l with
  | nil =>
      intro g _ x hx
      cases hx
  | cons y l ih =>
      intro g hnd x hx
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnotin, hnd⟩ := hnd
      cases hx with
      | inl hxy =>
          rw [hxy]
          simp only [List.foldl_cons]
          have h1 := fold_update_preserves l c (Function.update g y.2.1 (c y)) y.2.1
            hnotin
          rw [h1, Function.update_self]
      | inr hx =>
          simp only [List.foldl_cons]
          exact ih _ hnd x hx

/-- Functions matching a run's logged answers for a hash key. -/
private def matchesLog {KH M R T : Type*} [Add T] (H : KH → M → T) (k1 : KH)
    (V : (M × (R × T)) × List (M × (R × T))) (f : R → T) : Prop :=
  ∀ x ∈ V.2, H k1 x.1 + f x.2.1 = x.2.2

/-- Decidability of matching (classical). -/
private noncomputable instance decMatchesLog {KH M R T : Type*} [Add T]
    (H : KH → M → T) (k1 : KH) (V : (M × (R × T)) × List (M × (R × T))) :
    DecidablePred (matchesLog H k1 V) :=
  fun _ => Classical.propDecidable _

/-- Runs with a given output are exactly the functions matching its answers. -/
private theorem runFullOpt_eq_some_iff_matches {KH M R T S : Type*} [Add T]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (V : (M × (R × T)) × List (M × (R × T)))
    (k1₀ : KH) (f₀ : R → T)
    (href : runFullOpt H (A.forge s) Q k1₀ f₀ ρ = some V)
    (k1 : KH) (f' : R → T) :
    runFullOpt H (A.forge s) Q k1 f' ρ = some V ↔ matchesLog H k1 V f' := by
  constructor
  · intro hrun
    simp only [runFullOpt] at hrun
    have hpre : ∀ x ∈ ([] : List (M × (R × T))),
        x.2.2 = H k1 x.1 + f' x.2.1 := fun x hx => by simp at hx
    have hall := logged_answer H k1 f' (A.forge s) [] Q ρ V hrun hpre
    intro x hx
    exact (hall x hx).symm
  · intro hmatch
    simp only [runFullOpt] at href ⊢
    exact runTape_withLog_matches H k1 f' (A.forge s) [] Q ρ V k1₀ f₀ href hmatch

/-- Fibers over different hash keys have equal size (retargeting answers). -/
private theorem fiber_card_eq {KH M R T : Type*} [Fintype R] [DecidableEq R]
    [Fintype T] [AddCommGroup T]
    (H : KH → M → T) (V : (M × (R × T)) × List (M × (R × T)))
    (hnodup : List.Nodup (logRands V.2)) (k1 k1' : KH) :
    (Finset.univ.filter (matchesLog H k1 V)).card =
      (Finset.univ.filter (matchesLog H k1' V)).card := by
  classical
  have hψmem : ∀ (g : R → T) (x : M × (R × T)) (_ : x ∈ V.2),
      H k1' x.1 + (V.2.foldl
        (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g) x.2.1 = x.2.2 := by
    intro g x hx
    have hval : (V.2.foldl
        (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g) x.2.1 =
        x.2.2 - H k1' x.1 :=
      fold_update_mem V.2 (fun x => x.2.2 - H k1' x.1) g hnodup x hx
    rw [hval]
    abel
  have hinv : ∀ (g : R → T) (_ : matchesLog H k1 V g),
      V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1))
        (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g) = g := by
    intro g hg
    funext r
    by_cases hr : r ∈ logRands V.2
    · simp only [logRands, List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      have h1 : (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1))
          (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g)) x.2.1 =
          x.2.2 - H k1 x.1 :=
        fold_update_mem V.2 (fun x => x.2.2 - H k1 x.1) _ hnodup x hx
      have h2 : g x.2.1 = x.2.2 - H k1 x.1 := by
        have hgg := hg x hx
        rw [← hgg]
        abel
      rw [h1, h2]
    · have h1 := fold_update_preserves V.2 (fun x => x.2.2 - H k1 x.1)
        (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g) r hr
      have h2 := fold_update_preserves V.2 (fun x => x.2.2 - H k1' x.1) g r hr
      exact h1.trans h2
  have hinv' : ∀ (g : R → T) (_ : matchesLog H k1' V g),
      V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1))
        (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g) = g := by
    intro g hg
    funext r
    by_cases hr : r ∈ logRands V.2
    · simp only [logRands, List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      have h1 : (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1))
          (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g)) x.2.1 =
          x.2.2 - H k1' x.1 :=
        fold_update_mem V.2 (fun x => x.2.2 - H k1' x.1) _ hnodup x hx
      have h2 : g x.2.1 = x.2.2 - H k1' x.1 := by
        have hgg := hg x hx
        rw [← hgg]
        abel
      rw [h1, h2]
    · have h1 := fold_update_preserves V.2 (fun x => x.2.2 - H k1' x.1)
        (V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g) r hr
      have h2 := fold_update_preserves V.2 (fun x => x.2.2 - H k1 x.1) g r hr
      exact h1.trans h2
  refine Finset.card_bij
    (fun g _ => V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1' x.1)) g)
    (fun g _ => ?_) ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchesLog]
    intro x hx
    exact hψmem g x hx
  · intro g1 hg1 g2 hg2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
    have e1 := hinv g1 hg1
    have e2 := hinv g2 hg2
    rw [← e1, ← e2, heq]
  · intro g' hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
    refine ⟨V.2.foldl (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g',
      ?_, hinv' g' hg'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchesLog]
    intro x hx
    have hval : (V.2.foldl
        (fun g x => Function.update g x.2.1 (x.2.2 - H k1 x.1)) g') x.2.1 =
        x.2.2 - H k1 x.1 :=
      fold_update_mem V.2 (fun x => x.2.2 - H k1 x.1) g' hnodup x hx
    rw [hval]
    abel

/-- On a good run, reuse-winning is the hash-difference equation. -/
private theorem eReuse_iff_hdiff {KH M R T S : Type*} [DecidableEq R] [AddCommGroup T]
    [DecidableEq T] [DecidableEq M]
    (H : KH → M → T) (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (hinj : Function.Injective ρ)
    (V' : (M × (R × T)) × List (M × (R × T)))
    (hreuse : V'.1.2.1 ∈ logRands V'.2) (hfreshpair : V'.1 ∉ V'.2)
    (xj : M × (R × T)) (hxjmem : xj ∈ V'.2) (hxjrand : xj.2.1 = V'.1.2.1)
    (k1 : KH) (f : R → T)
    (hrunV : runFullOpt H (A.forge s) Q k1 f ρ = some V') :
    eReuse H A Q (k1, f, s, ρ) = true ↔
      H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2 := by
  have hbad : badEv Q (k1, f, s, ρ) = false := by simp [badEv, hinj]
  have hfr : freshOf V' = false := by simp [freshOf, hreuse]
  have hlog : xj.2.2 = H k1 xj.1 + f V'.1.2.1 := by
    have hrunTape : OracleComp.runTape (fun m r => (r, H k1 m + f r)) none
        (fun a _ _ => some a)
        (OracleComp.withLog ([] : List (M × (R × T))) (A.forge s)) Q ρ = some V' :=
      hrunV
    have hpre : ∀ x ∈ ([] : List (M × (R × T))),
        x.2.2 = H k1 x.1 + f x.2.1 := fun x hx => by simp at hx
    have hall := logged_answer H k1 f (A.forge s) [] Q ρ V' hrunTape hpre xj hxjmem
    rw [hxjrand] at hall
    exact hall
  simp only [eReuse, winEv, hrunV, winPred, freshEv, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [hbad, hfr]
  simp only [Bool.not_false, and_true]
  rw [and_iff_left hfreshpair]
  constructor
  · intro hver
    calc H k1 V'.1.1 - H k1 xj.1
        = (H k1 V'.1.1 + f V'.1.2.1) - (H k1 xj.1 + f V'.1.2.1) := by abel
      _ = V'.1.2.2 - xj.2.2 := by rw [hver, hlog]
  · intro hdiff
    calc V'.1.2.2 = (H k1 V'.1.1 - H k1 xj.1) + xj.2.2 := by rw [hdiff]; abel
      _ = H k1 V'.1.1 + f V'.1.2.1 := by rw [hlog]; abel

/-- Reused wins with a given run are at most an `ε`-fraction of that run's fiber. -/
private theorem card_reuseFiber_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R)
    (hinj : Function.Injective ρ)
    (V : Option ((M × (R × T)) × List (M × (R × T))))
    (href : ∃ k : KH × (R → T),
      runFullOpt H (A.forge s) Q k.1 k.2 ρ = V) :
    ((Finset.univ.filter fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = V ∧
          eReuse H A Q (k.1, k.2, s, ρ)).card : ℝ)
      ≤ ε * (Finset.univ.filter fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ = V).card := by
  obtain ⟨k₀, hrefV⟩ := href
  obtain ⟨k1₀, f₀⟩ := k₀
  cases V with
  | none =>
      have hempty : Finset.univ.filter (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ = none ∧
            eReuse H A Q (k.1, k.2, s, ρ)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro k _ hcon
        obtain ⟨hrunV, heReuse⟩ := hcon
        obtain ⟨V'', hrun'', -, -, -⟩ := eReuse_true H A Q k.1 k.2 s ρ heReuse
        rw [hrunV] at hrun''
        cases hrun''
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg h.2.1 (Nat.cast_nonneg _)
  | some V' =>
      have hnodup : List.Nodup (logRands V'.2) := by
        have hrun0 : OracleComp.runTape (fun m r => (r, H k1₀ m + f₀ r)) none
            (fun a _ _ => some a)
            (OracleComp.withLog ([] : List (M × (R × T))) (A.forge s)) Q ρ =
            some V' := hrefV
        exact nodup_logRands H k1₀ f₀ (A.forge s) [] Q ρ V' hrun0 hinj
          (by simp [logRands]) (by simp [logRands])
      by_cases hgood : V'.1.2.1 ∈ logRands V'.2 ∧ V'.1 ∉ V'.2
      · obtain ⟨hreuse, hfreshpair⟩ := hgood
        have hmem : ∃ xj ∈ V'.2, xj.2.1 = V'.1.2.1 := by
          have hmem := hreuse
          simp only [logRands, List.mem_map] at hmem
          exact hmem
        obtain ⟨xj, hxjmem, hxjrand⟩ := hmem
        by_cases hmeq : V'.1.1 = xj.1
        · -- Same message: the difference is nonzero, so no win.
          have hδne : V'.1.2.2 - xj.2.2 ≠ 0 := by
            intro hδ
            have hveq : V'.1.2.2 = xj.2.2 := sub_eq_zero.mp hδ
            have hpair : V'.1 = xj :=
              Prod.ext_iff.mpr ⟨hmeq, Prod.ext_iff.mpr ⟨hxjrand.symm, hveq⟩⟩
            rw [← hpair] at hxjmem
            exact hfreshpair hxjmem
          have hempty : Finset.univ.filter (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                eReuse H A Q (k.1, k.2, s, ρ)) = ∅ := by
            apply Finset.filter_false_of_mem
            intro k _ hcon
            obtain ⟨hrunV, heReuse⟩ := hcon
            obtain ⟨k1, f⟩ := k
            have hiff := eReuse_iff_hdiff H A Q s ρ hinj V' hreuse hfreshpair xj
              hxjmem hxjrand k1 f hrunV
            have hHdiff := hiff.mp heReuse
            rw [hmeq, sub_self] at hHdiff
            exact hδne hHdiff.symm
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg h.2.1 (Nat.cast_nonneg _)
        · -- Distinct messages: count via the DUF bound and fiber sizes.
          have hne : xj.1 ≠ V'.1.1 := fun h => hmeq h.symm
          have hDUF := h.2.2 xj.1 V'.1.1 hne (V'.1.2.2 - xj.2.2)
          have hDeq : differenceProbability H xj.1 V'.1.1 (V'.1.2.2 - xj.2.2) =
              (((Finset.univ.filter (fun k1 : KH =>
                H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card : ℝ) /
                Fintype.card KH) := by
            simp only [differenceProbability]
            congr 3
            ext k1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hDeq] at hDUF
          have hfib : ∀ k1 : KH, (Finset.univ.filter fun f : R → T =>
              runFullOpt H (A.forge s) Q k1 f ρ = some V').card =
              (Finset.univ.filter (matchesLog H k1₀ V')).card := by
            intro k1
            have hcongr : Finset.univ.filter (fun f : R → T =>
                runFullOpt H (A.forge s) Q k1 f ρ = some V') =
                Finset.univ.filter (matchesLog H k1 V') := by
              ext f
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact runFullOpt_eq_some_iff_matches H A Q s ρ V' k1₀ f₀ hrefV k1 f
            rw [hcongr]
            exact fiber_card_eq H V' hnodup k1 k1₀
          have hWfilterEq : Finset.univ.filter (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                eReuse H A Q (k.1, k.2, s, ρ)) =
              Finset.univ.filter (fun k : KH × (R → T) =>
                runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                  H k.1 V'.1.1 - H k.1 xj.1 = V'.1.2.2 - xj.2.2) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            obtain ⟨k1, f⟩ := k
            by_cases hrunV : runFullOpt H (A.forge s) Q k1 f ρ = some V'
            · simp only [iff_true_intro hrunV, true_and]
              exact eReuse_iff_hdiff H A Q s ρ hinj V' hreuse hfreshpair xj
                hxjmem hxjrand k1 f hrunV
            · simp only [iff_false_intro hrunV, false_and]
          have : DecidableEq KH := fun a b => Classical.propDecidable _
          have : DecidableEq (R → T) := fun a b => Classical.propDecidable _
          have hWsum : (Finset.univ.filter (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                H k.1 V'.1.1 - H k.1 xj.1 = V'.1.2.2 - xj.2.2)).card =
              (Finset.univ.filter (fun k1 : KH =>
                H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card *
              (Finset.univ.filter (matchesLog H k1₀ V')).card := by
            have hsplit := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
              (s := Finset.univ.filter (fun k : KH × (R → T) =>
                runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                  H k.1 V'.1.1 - H k.1 xj.1 = V'.1.2.2 - xj.2.2))
              (t := Finset.univ)
              (fun k _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            rw [hsplit]
            have hfiber : ∀ k1 ∈ Finset.univ,
                ({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
                  runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                    H k.1 V'.1.1 - H k.1 xj.1 = V'.1.2.2 - xj.2.2) |
                  a.1 = k1}).card =
                (if H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2 then
                  (Finset.univ.filter (matchesLog H k1₀ V')).card else 0) := by
              intro k1 _
              have himg : {a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
                  runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
                    H k.1 V'.1.1 - H k.1 xj.1 = V'.1.2.2 - xj.2.2) | a.1 = k1} =
                  (Finset.univ.filter (fun f : R → T =>
                    runFullOpt H (A.forge s) Q k1 f ρ = some V' ∧
                      H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).image
                    (fun f => (k1, f)) := by
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_image]
                constructor
                · rintro ⟨⟨hrun, hdiff⟩, hfst⟩
                  refine ⟨a.2, ?_, Prod.ext_iff.mpr ⟨hfst.symm, rfl⟩⟩
                  rw [← hfst]
                  exact ⟨hrun, hdiff⟩
                · rintro ⟨f, hf, heq⟩
                  obtain ⟨hrun_f, hdiff_f⟩ := hf
                  have e1 : a.1 = k1 := (congrArg Prod.fst heq).symm
                  have e2 : f = a.2 := congrArg Prod.snd heq
                  rw [e2] at hrun_f
                  refine ⟨⟨?_, ?_⟩, e1⟩
                  · rw [e1]
                    exact hrun_f
                  · rw [e1]
                    exact hdiff_f
              rw [himg]
              rw [Finset.card_image_of_injOn
                (fun f _ g _ h => congrArg Prod.snd h)]
              by_cases hH : H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2
              · rw [ite_eq_left hH]
                have hcongr : Finset.univ.filter (fun f : R → T =>
                    runFullOpt H (A.forge s) Q k1 f ρ = some V' ∧
                      H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2) =
                    Finset.univ.filter (fun f : R → T =>
                      runFullOpt H (A.forge s) Q k1 f ρ = some V') := by
                  ext f
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [iff_true_intro hH, and_true]
                rw [hcongr]
                exact hfib k1
              · rw [ite_eq_right hH]
                have hempty : Finset.univ.filter (fun f : R → T =>
                    runFullOpt H (A.forge s) Q k1 f ρ = some V' ∧
                      H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2) = ∅ := by
                  apply Finset.filter_false_of_mem
                  intro f _ hcon
                  exact hH hcon.2
                rw [hempty, Finset.card_empty]
            rw [Finset.sum_congr rfl (fun k1 _ => hfiber k1 (Finset.mem_univ k1))]
            rw [← Finset.sum_filter, Finset.sum_const]
            simp
          have hTsum : (Finset.univ.filter (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V')).card =
              Fintype.card KH *
              (Finset.univ.filter (matchesLog H k1₀ V')).card := by
            have hsplitT := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
              (s := Finset.univ.filter (fun k : KH × (R → T) =>
                runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V'))
              (t := Finset.univ)
              (fun k _ => Finset.mem_coe.mpr (Finset.mem_univ _))
            rw [hsplitT]
            have hfiberT : ∀ k1 ∈ Finset.univ,
                ({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
                  runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V') |
                  a.1 = k1}).card =
                (Finset.univ.filter (matchesLog H k1₀ V')).card := by
              intro k1 _
              have himgT : {a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
                  runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V') | a.1 = k1} =
                  (Finset.univ.filter (fun f : R → T =>
                    runFullOpt H (A.forge s) Q k1 f ρ = some V')).image
                    (fun f => (k1, f)) := by
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_image]
                constructor
                · rintro ⟨hrun, hfst⟩
                  refine ⟨a.2, ?_, Prod.ext_iff.mpr ⟨hfst.symm, rfl⟩⟩
                  rw [← hfst]
                  exact hrun
                · rintro ⟨f, hf, heq⟩
                  have e1 : a.1 = k1 := (congrArg Prod.fst heq).symm
                  have e2 : f = a.2 := congrArg Prod.snd heq
                  rw [e2] at hf
                  refine ⟨?_, e1⟩
                  rw [e1]
                  exact hf
              rw [himgT, Finset.card_image_of_injOn
                (fun f _ g _ h => congrArg Prod.snd h)]
              exact hfib k1
            rw [Finset.sum_congr rfl (fun k1 _ => hfiberT k1 (Finset.mem_univ k1))]
            simp [Finset.sum_const]
          have hKpos : (0 : ℝ) < Fintype.card KH :=
            Nat.cast_pos.mpr Fintype.card_pos
          have hDle : ((Finset.univ.filter (fun k1 : KH =>
              H k1 V'.1.1 - H k1 xj.1 = V'.1.2.2 - xj.2.2)).card : ℝ) ≤
              ε * Fintype.card KH :=
            (div_le_iff₀ hKpos).mp hDUF
          rw [hWfilterEq, hWsum, hTsum]
          push_cast
          refine le_trans
            (mul_le_mul_of_nonneg_right hDle (Nat.cast_nonneg _)) (le_of_eq ?_)
          ring
      · have hempty : Finset.univ.filter (fun k : KH × (R → T) =>
            runFullOpt H (A.forge s) Q k.1 k.2 ρ = some V' ∧
              eReuse H A Q (k.1, k.2, s, ρ)) = ∅ := by
          apply Finset.filter_false_of_mem
          intro k _ hcon
          obtain ⟨hrunV, heReuse⟩ := hcon
          obtain ⟨V'', hrun'', -, hpair'', hmem''⟩ :=
            eReuse_true H A Q k.1 k.2 s ρ heReuse
          have hVV : V' = V'' := Option.some_inj.mp (hrunV.symm.trans hrun'')
          rw [← hVV] at hpair'' hmem''
          exact hgood ⟨hmem'', hpair''⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg h.2.1 (Nat.cast_nonneg _)

/-- The reused-randomizer branch wins with probability at most `ε`. -/
private theorem winProb_branchPMF_eReuse_le {KH M R T S : Type*} [Fintype KH] [Nonempty KH]
    [Fintype R]
    [Nonempty R] [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T]
    [DecidableEq M] (H : KH → M → T) {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (A : MACForger M (R × T) S) (Q : ℕ) (s : S) (ρ : Fin Q → R) :
    winProb (branchPMF Q (eReuse H A Q) s ρ) ≤ ε := by
  rw [branchPMF_eq_map_uniform, winProb_map_uniform]
  have hfilter : (Finset.univ.filter
      fun k : KH × (R → T) => (fun k => eReuse H A Q (k.1, k.2, s, ρ)) k = true) =
      Finset.univ.filter fun k : KH × (R → T) => eReuse H A Q (k.1, k.2, s, ρ) :=
    rfl
  rw [hfilter]
  by_cases hinj : Function.Injective ρ
  · -- Injective: partition wins by run.
    have hWnat : (Finset.univ.filter (fun k : KH × (R → T) =>
        eReuse H A Q (k.1, k.2, s, ρ))).card =
        ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        ({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
          eReuse H A Q (k.1, k.2, s, ρ)) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ)
        (s := Finset.univ.filter (fun k : KH × (R → T) =>
          eReuse H A Q (k.1, k.2, s, ρ)))
        (t := Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ))
        (fun k _ => Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    have hTnat : Fintype.card (KH × (R → T)) =
        ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        ({a ∈ (Finset.univ : Finset (KH × (R → T))) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ) (s := Finset.univ)
        (t := Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ))
        (fun k _ => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
      rw [← Finset.card_univ]
      exact h
    have hperV : ∀ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
        runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        ((({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
          eReuse H A Q (k.1, k.2, s, ρ)) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) ≤
        ε * ((({a ∈ (Finset.univ : Finset (KH × (R → T))) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) := by
      intro V hV
      obtain ⟨k, _, hrunV⟩ := Finset.mem_image.mp hV
      have hWeqV : {a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
          eReuse H A Q (k.1, k.2, s, ρ)) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V} =
          Finset.univ.filter (fun k : KH × (R → T) =>
            runFullOpt H (A.forge s) Q k.1 k.2 ρ = V ∧
              eReuse H A Q (k.1, k.2, s, ρ)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hTeqV : {a ∈ (Finset.univ : Finset (KH × (R → T))) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V} =
          Finset.univ.filter (fun k : KH × (R → T) =>
            runFullOpt H (A.forge s) Q k.1 k.2 ρ = V) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hWeqV, hTeqV]
      exact card_reuseFiber_le H h A Q s ρ hinj V ⟨k, hrunV⟩
    have hWreal : ((Finset.univ.filter (fun k : KH × (R → T) =>
        eReuse H A Q (k.1, k.2, s, ρ))).card : ℝ) =
        ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        ((({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
          eReuse H A Q (k.1, k.2, s, ρ)) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) := by
      exact_mod_cast hWnat
    have hTreal : ((Fintype.card (KH × (R → T)) : ℝ)) =
        ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
          runFullOpt H (A.forge s) Q k.1 k.2 ρ),
        ((({a ∈ (Finset.univ : Finset (KH × (R → T))) |
          runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) := by
      exact_mod_cast hTnat
    have hWle : ((Finset.univ.filter (fun k : KH × (R → T) =>
        eReuse H A Q (k.1, k.2, s, ρ))).card : ℝ) ≤
        ε * (Fintype.card (KH × (R → T)) : ℝ) := by
      rw [hWreal]
      calc ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
            runFullOpt H (A.forge s) Q k.1 k.2 ρ),
            ((({a ∈ Finset.univ.filter (fun k : KH × (R → T) =>
              eReuse H A Q (k.1, k.2, s, ρ)) |
              runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ))
          ≤ ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ),
              ε * ((({a ∈ (Finset.univ : Finset (KH × (R → T))) |
                runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) :=
            Finset.sum_le_sum (fun V hV => hperV V hV)
        _ = ε * ∑ V ∈ Finset.univ.image (fun k : KH × (R → T) =>
              runFullOpt H (A.forge s) Q k.1 k.2 ρ),
              ((({a ∈ (Finset.univ : Finset (KH × (R → T))) |
                runFullOpt H (A.forge s) Q a.1 a.2 ρ = V}).card : ℝ)) :=
            (Finset.mul_sum ..).symm
        _ = ε * (Fintype.card (KH × (R → T)) : ℝ) := by rw [← hTreal]
    have hTpos : (0 : ℝ) < Fintype.card (KH × (R → T)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hTpos).mpr hWle
  · have hempty : Finset.univ.filter (fun k : KH × (R → T) =>
        eReuse H A Q (k.1, k.2, s, ρ)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k _ hcon
      have hbad : badEv Q (k.1, k.2, s, ρ) = true := by simp [badEv, hinj]
      simp [eReuse, hbad] at hcon
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact h.2.1

/-- **Games 1 and 2 of the proof of Theorem 7.9** (Boneh and Shoup, Section 7.4, equations
(7.27)–(7.30), for an `ε`-DUF). Let `H` be an `ε`-DUF with digests in a finite abelian group `T`
and let `R` be a finite nonempty randomizer type. Against the Carter–Wegman MAC built from a
truly random function `f : R → T`, which is uniform and serves as its own key, every forger that
makes at most `Q` tagging queries, with any coins, outputs a strong forgery (Attack Game 6.1)
with probability at most `ε + Q² / (2 |R|) + 1 / |T|`. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le
    {KH M R T S : Type*} [Fintype KH] [Nonempty KH] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] {H : KH → M → T} {ε : ℝ}
    (h : IsDifferenceUnpredictable H ε) (Q : ℕ) (A : MACForger M (R × T) S)
    (hA : A.QueryBounded Q) :
    winProb (macStrongGame (carterWegman H fun f : R → T => f) A) ≤
      ε + (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  rw [macStrongGame_carterWegman_randomFunction_eq_map_winEv H Q A hA]
  have hsplit := split3 H A Q
  obtain ⟨sf, ρf, hfresh⟩ := exists_winProb_le_branchPMF A.coins Q (eFresh H A Q)
  obtain ⟨sr, ρr, hreuse⟩ := exists_winProb_le_branchPMF A.coins Q (eReuse H A Q)
  linarith [hsplit, hfresh.trans (winProb_branchPMF_eFresh_le H A Q sf ρf),
    hreuse.trans (winProb_branchPMF_eReuse_le H h A Q sr ρr),
    winProb_map_badEv_le (KH := KH) (R := R) (T := T) A.coins Q]

/-- **Security of the Carter–Wegman MAC** (Boneh and Shoup, Theorem 7.9, bound (7.24), with `ε`
in place of `DUFadv[B_H, H]`). Let `H` be an `ε`-DUF with digests in a finite abelian group `T`,
let `F` be a keyed function with a finite nonempty key type, from a finite nonempty
randomizer type `R` to `T`, and let `A` be a forger with uniform coins on a finite nonempty
type that makes at most `Q` tagging queries. Then
`A` outputs a strong forgery against the Carter–Wegman MAC built from `H` and `F` (Attack
Game 6.1) with probability at most `PRFadv[B_F, F] + ε + Q² / (2 |R|) + 1 / |T|`, where
`B_F = prfReduction H Q A.forge` is the PRF adversary of the proof. -/
theorem IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_le {KH KF M R T S : Type*}
    [Fintype KH] [Nonempty KH] [Fintype KF] [Nonempty KF] [Fintype R] [Nonempty R]
    [DecidableEq R] [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq M] [Fintype S]
    [Nonempty S] {H : KH → M → T} {ε : ℝ} (h : IsDifferenceUnpredictable H ε)
    (F : KF → R → T) (Q : ℕ) (A : MACForger M (R × T) S)
    (hcoins : A.coins = uniformOfFintype S) (hA : A.QueryBounded Q) :
    winProb (macStrongGame (carterWegman H F) A) ≤
      Cslib.Crypto.PRF.prfAdvantage F (prfReduction H Q A.forge) + ε +
        (Q : ℝ) ^ 2 / (2 * Fintype.card R) + 1 / Fintype.card T := by
  have hAdv := advantage_macStrongGame_carterWegman_eq_prfAdvantage H F Q A hcoins hA
  have h1 := IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le h Q A hA
  simp only [advantage] at hAdv
  linarith [(abs_le.mp (le_of_eq hAdv)).2]

end Cslib.Crypto.CarterWegman
