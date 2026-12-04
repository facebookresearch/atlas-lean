/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.CarterWegmanSecurity
public import Mathlib.Data.ZMod.Defs

/-!
# Tests for the security of the Carter–Wegman MAC with a difference-unpredictable hash

* **A difference-unpredictable hash.** The linear hash `H(k, m) = k m` over `ZMod 5` is a
  `1 / 5`-DUF. With randomizers in `Bool`, every forger with one tagging query wins against a
  truly random function with probability at most `1 / 5 + 1 / 4 + 1 / 5 = 13 / 20`; with uniform
  coins, it wins against any keyed function with probability at most its PRF adversary's
  advantage plus `13 / 20`.
* **The difference term is needed (Remark 7.5).** The one-block polynomial hash `k + m` over
  `ZMod 3` is not a `1 / 2`-DUF, and the forger that asks for the tag `(r, v)` of `0` and outputs
  `(1, (r, v + 1))` wins with probability `1` against a truly random function, more than the bound
  with `ε = 0`.
* **The collision term is needed (Remark 7.6).** The forger that asks for the tags of `0` and `1`
  learns the key of the linear hash when the two randomizers coincide. It wins with probability
  `3 / 5` against a truly random function, more than `ε + 1 / |T| = 2 / 5`, the bound without the
  collision term; equivalently, the bound with the query budget `0` fails for this two-query
  forger.
* **The coin hypothesis of (7.24) is needed.** A forger whose point-mass coins select a strong
  forgery against the identically zero keyed function wins with probability `1`, while the PRF
  adversary, which draws uniform coins, has advantage `3 / 10`, and
  `3 / 10 + 1 / 5 + 1 / 4 + 1 / 5 < 1`.
* With a truly random function as the keyed function, the PRF term of (7.24) vanishes, so the
  first two examples also show that the difference hypothesis and the query bound of (7.24) are
  needed.
-/

@[expose] public section

namespace Cslib.Crypto.CarterWegman.SecurityTests

open Cslib.Crypto.Framework Cslib.Crypto.CarterWegman
open Cslib.Crypto.PRF (prfAdvantage)
open Cslib.Probability.PMF (uniformOfFintype)

/-- The linear hash `H(k, m) = k m` over `ZMod 5`. For distinct messages the difference
`k (m₁ - m₀)` takes each value for exactly one key. -/
def linHash (k m : ZMod 5) : ZMod 5 := k * m

/-- The polynomial hash on one-block messages over `ZMod 3`, `H(k, (m)) = k + m`. Its difference
`H(k, 1) - H(k, 0) = 1` does not depend on the key (Boneh and Shoup, Remark 7.5). -/
def shiftHash (k m : ZMod 3) : ZMod 3 := k + m

/-- **Remark 7.5's forger.** It asks for the tag `(r, v)` of `0` and outputs `(1, (r, v + 1))`. -/
noncomputable def shiftForger : MACForger (ZMod 3) (Bool × ZMod 3) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind 0 fun t => .pure (1, (t.1, t.2 + 1))

/-- **Remark 7.6's collision forger.** It asks for the tags `(r₀, v₀)` of `0` and `(r₁, v₁)` of
`1` and outputs `(2, (r₀, v₀ + 2 (v₁ - v₀)))`. When `r₀ = r₁`, `v₁ - v₀` is the key of `linHash`
and the forgery is valid. -/
noncomputable def collForger : MACForger (ZMod 5) (Bool × ZMod 5) Unit where
  coins := uniformOfFintype Unit
  forge _ := .liftBind 0 fun t₀ => .liftBind 1 fun t₁ =>
    .pure (2, (t₀.1, t₀.2 + 2 * (t₁.2 - t₀.2)))

/-- The keyed function on `Bool` that is identically zero. -/
def zeroF (_ : Unit) (_ : Bool) : ZMod 5 := 0

/-- On coins `true`, ask for the tag `(r, v)` of `0` and output `(0, (!r, v))`, the same value with
the other randomizer; on coins `false`, output `(0, (true, 1))` without a query. -/
def mixedForge (b : Bool) : OracleComp (ZMod 5) (Bool × ZMod 5) (ZMod 5 × (Bool × ZMod 5)) :=
  if b then .liftBind 0 fun t => .pure (0, (!t.1, t.2)) else .pure (0, (true, 1))

/-- `mixedForge` with uniform coins. -/
noncomputable def mixedForger : MACForger (ZMod 5) (Bool × ZMod 5) Bool where
  coins := uniformOfFintype Bool
  forge := mixedForge

/-- `mixedForge` with the point-mass coins `true`. -/
noncomputable def biasedForger : MACForger (ZMod 5) (Bool × ZMod 5) Bool where
  coins := PMF.pure true
  forge := mixedForge

/-- Difference probability `1` when every key gives the difference `δ`. -/
private theorem diffProb_eq_one {Key Msg Digest : Type*} [Fintype Key]
    [AddCommGroup Digest] (hash : Key → Msg → Digest) (m₀ m₁ : Msg) (δ : Digest)
    (hK : Nonempty Key) (h : ∀ k : Key, hash k m₁ - hash k m₀ = δ) :
    differenceProbability hash m₀ m₁ δ = 1 := by
  unfold differenceProbability
  let p := fun k : Key => hash k m₁ - hash k m₀ = δ
  change ((@Finset.filter Key p (fun k => Classical.propDecidable (p k))
    Finset.univ).card : ℝ) / Fintype.card Key = 1
  have hfil : @Finset.filter Key p (fun k => Classical.propDecidable (p k))
      Finset.univ = Finset.univ :=
    @Finset.filter_true_of_mem Key p (fun k => Classical.propDecidable (p k))
      Finset.univ (fun k _ => h k)
  rw [hfil, Finset.card_univ]
  have hpos : 0 < Fintype.card Key := Fintype.card_pos_iff.mpr hK
  exact div_self (by exact_mod_cast ne_of_gt hpos)

/-- Remark 7.5's forgery wins per sample: it verifies and is fresh. -/
private theorem shiftWin (k : ZMod 3 × (Bool → ZMod 3)) (a : Bool) :
    (decide (shiftHash k.1 0 + k.2 a + 1 = shiftHash k.1 1 + k.2 a) &&
      decide (((1 : ZMod 3), (a, shiftHash k.1 0 + k.2 a + 1)) ∉
        [((0 : ZMod 3), (a, shiftHash k.1 0 + k.2 a))])) = true := by
  have hve : shiftHash k.1 0 + k.2 a + 1 = shiftHash k.1 1 + k.2 a := by
    simp only [shiftHash]
    ring
  have hfr : ((1 : ZMod 3), (a, shiftHash k.1 0 + k.2 a + 1)) ∉
      [((0 : ZMod 3), (a, shiftHash k.1 0 + k.2 a))] := by
    intro hmem
    have hfst := congrArg Prod.fst (List.mem_singleton.mp hmem)
    simp at hfst
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hve, hfr⟩

/-- The strong forgery experiment for Remark 7.5's forger is constantly `true`. -/
private theorem game_shift :
    macStrongGame (carterWegman shiftHash fun f : Bool → ZMod 3 => f) shiftForger =
      PMF.pure true := by
  simp only [macStrongGame, carterWegman, shiftForger,
    OracleComp.evalLog_liftBind, OracleComp.evalLog_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def, shiftWin, PMF.bind_const]

/-- Resubmitting under the other randomizer wins against `zeroF` per sample. -/
private theorem biasedWinZero (k : ZMod 5 × Unit) (r : Bool) :
    (decide (linHash k.1 0 + zeroF k.2 r = linHash k.1 0 + zeroF k.2 (!r)) &&
      decide (((0 : ZMod 5), ((!r, linHash k.1 0 + zeroF k.2 r))) ∉
        [((0 : ZMod 5), (r, linHash k.1 0 + zeroF k.2 r))])) = true := by
  have hve : linHash k.1 0 + zeroF k.2 r = linHash k.1 0 + zeroF k.2 (!r) := by
    simp only [zeroF]
  have hfr : ((0 : ZMod 5), ((!r, linHash k.1 0 + zeroF k.2 r))) ∉
      [((0 : ZMod 5), (r, linHash k.1 0 + zeroF k.2 r))] :=
    fun h => Bool.not_ne_self _ (congrArg (fun p => p.2.1) (List.mem_singleton.mp h))
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hve, hfr⟩

/-- The biased forger against `zeroF` always wins. -/
private theorem game_biased_zero :
    macStrongGame (carterWegman linHash zeroF) biasedForger = PMF.pure true := by
  simp only [macStrongGame, carterWegman, biasedForger, mixedForge, PMF.pure_bind,
    ite_true, OracleComp.evalLog_liftBind, OracleComp.evalLog_pure, PMF.map_bind,
    PMF.pure_map, PMF.bind_map, Function.comp_def, biasedWinZero, PMF.bind_const]

/-- Nested uniform binds collapse to a uniform map over the product. -/
private theorem bind_uniform_map {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (g : α → β → γ) :
    ((uniformOfFintype α).bind fun a => (uniformOfFintype β).map fun b => g a b) =
      (uniformOfFintype (α × β)).map fun p => g p.1 p.2 := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- A uniform bind of point masses is a uniform map. -/
private theorem bind_pure_eq_map {α β : Type*} [Fintype α] [Nonempty α]
    (f : α → β) :
    (uniformOfFintype α).bind (fun a => PMF.pure (f a)) =
      (uniformOfFintype α).map f :=
  PMF.bind_pure_comp f _

/-- A uniform key bind whose body ignores the first half samples only the second. -/
private theorem collapseKbind {K₁ F : Type*} [Fintype K₁] [Nonempty K₁]
    [Fintype F] [Nonempty F] (G : F → PMF Bool) :
    ((uniformOfFintype (K₁ × F)).bind fun k => G k.2) =
      (uniformOfFintype F).bind fun f => G f := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  change (uniformOfFintype K₁).bind (fun _ => (uniformOfFintype F).bind fun f => G f) =
    (uniformOfFintype F).bind fun f => G f
  exact PMF.bind_const _ _

/-- The collision forgery wins exactly when the random function agrees on both coins. -/
private theorem collWin_eq (k : ZMod 5 × (Bool → ZMod 5)) (a a_1 : Bool) :
    (decide (linHash k.1 0 + k.2 a + 2 * (linHash k.1 1 + k.2 a_1 -
        (linHash k.1 0 + k.2 a)) = linHash k.1 2 + k.2 a) &&
      decide (((2 : ZMod 5), (a, linHash k.1 0 + k.2 a + 2 * (linHash k.1 1 +
        k.2 a_1 - (linHash k.1 0 + k.2 a)))) ∉
        [((0 : ZMod 5), (a, linHash k.1 0 + k.2 a)),
          ((1 : ZMod 5), (a_1, linHash k.1 1 + k.2 a_1))])) =
      decide (k.2 a_1 = k.2 a) := by
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have h21 : (2 : ZMod 5) ≠ 1 := by decide
  have hfr : ((2 : ZMod 5), (a, linHash k.1 0 + k.2 a + 2 * (linHash k.1 1 +
      k.2 a_1 - (linHash k.1 0 + k.2 a)))) ∉
      [((0 : ZMod 5), (a, linHash k.1 0 + k.2 a)),
        ((1 : ZMod 5), (a_1, linHash k.1 1 + k.2 a_1))] := by
    intro hmem
    rw [List.mem_cons, List.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h20 (congrArg Prod.fst h)
    · exact h21 (congrArg Prod.fst h)
  have h2 : ∀ z : ZMod 5, 2 * z = 0 → z = 0 := by decide
  have hiff : (linHash k.1 0 + k.2 a + 2 * (linHash k.1 1 + k.2 a_1 -
      (linHash k.1 0 + k.2 a)) = linHash k.1 2 + k.2 a) ↔
      k.2 a_1 = k.2 a := by
    simp only [linHash]
    constructor
    · intro h
      have hdiff : (k.1 * 0 + k.2 a + 2 * (k.1 * 1 + k.2 a_1 -
          (k.1 * 0 + k.2 a))) - (k.1 * 2 + k.2 a) =
          2 * (k.2 a_1 - k.2 a) := by ring
      rw [h, sub_self] at hdiff
      have hz : k.2 a_1 - k.2 a = 0 := h2 _ hdiff.symm
      exact sub_eq_zero.mp hz
    · intro h
      rw [h]
      ring
  simp only [hiff, hfr, not_false_eq_true, decide_true, Bool.and_true]

/-- The collision forger's experiment tests agreement of the random function. -/
private theorem game_coll2 :
    macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) collForger =
      (uniformOfFintype ((Bool → ZMod 5) × Bool × Bool)).map fun p =>
        decide (p.1 p.2.2 = p.1 p.2.1) := by
  simp only [macStrongGame, carterWegman, collForger,
    OracleComp.evalLog_liftBind, OracleComp.evalLog_pure, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, Function.comp_def]
  simp only [collWin_eq]
  simp only [Cslib.Probability.PMF.uniformOfFintype_unique, PMF.pure_bind]
  have hK : ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (uniformOfFintype Bool).bind fun a => (uniformOfFintype Bool).bind fun a_1 =>
        PMF.pure (decide (k.2 a_1 = k.2 a))) =
      (uniformOfFintype (Bool → ZMod 5)).bind fun f =>
        (uniformOfFintype Bool).bind fun a => (uniformOfFintype Bool).bind fun a_1 =>
          PMF.pure (decide (f a_1 = f a)) :=
    collapseKbind (K₁ := ZMod 5) (F := Bool → ZMod 5)
      (fun f : Bool → ZMod 5 => (uniformOfFintype Bool).bind fun a =>
        (uniformOfFintype Bool).bind fun a_1 => PMF.pure (decide (f a_1 = f a)))
  rw [hK]
  simp only [bind_pure_eq_map, bind_uniform_map]

/-- `mixedForge` on coins `false` outputs without a query. -/
private theorem mf_false : mixedForge false =
    (.pure (0, (true, 1)) : OracleComp (ZMod 5) (Bool × ZMod 5) (ZMod 5 × (Bool × ZMod 5))) :=
  rfl

/-- `mixedForge` on coins `true` resubmits the tag value with the other coin. -/
private theorem mf_true : mixedForge true =
    (.liftBind 0 fun t => .pure (0, (!t.1, t.2)) :
      OracleComp (ZMod 5) (Bool × ZMod 5) (ZMod 5 × (Bool × ZMod 5))) :=
  rfl

/-- Success under uniform coins is the average of the two branches. -/
private theorem winProb_bool_bind (F : Bool → PMF Bool) :
    winProb ((uniformOfFintype Bool).bind F) =
      (winProb (F true) + winProb (F false)) / 2 := by
  rw [winProb, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun b _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, winProb,
    Fintype.sum_bool]
  ring

/-- The query-free guess `(0, (true, 1))` never verifies against `zeroF`. -/
private theorem mixedFalseZero (k : ZMod 5 × Unit) :
    (decide ((1 : ZMod 5) = linHash k.1 0 + zeroF k.2 true) &&
      decide (((0 : ZMod 5), (true, (1 : ZMod 5))) ∉
        ([] : List (ZMod 5 × (Bool × ZMod 5))))) = false := by
  have heq : linHash k.1 0 + zeroF k.2 true = 0 := by simp [linHash, zeroF]
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  simp [heq, h1]

/-- Against `zeroF`, the `true` branch of `mixedForge` always wins. -/
private theorem game0_true :
    ((uniformOfFintype (ZMod 5 × Unit)).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + zeroF k.2 r)) (mixedForge true)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + zeroF k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      PMF.pure true := by
  simp only [mf_true, OracleComp.evalLog_liftBind, OracleComp.evalLog_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, biasedWinZero,
    PMF.bind_const]

/-- Against `zeroF`, the `false` branch of `mixedForge` always loses. -/
private theorem game0_false :
    ((uniformOfFintype (ZMod 5 × Unit)).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + zeroF k.2 r)) (mixedForge false)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + zeroF k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      PMF.pure false := by
  simp only [mf_false, OracleComp.evalLog_pure, PMF.pure_map, mixedFalseZero,
    PMF.bind_const]

/-- The `zeroF` experiment with coins outermost. -/
private theorem hswap0 :
    macStrongGame (carterWegman linHash zeroF) mixedForger =
      (uniformOfFintype Bool).bind fun b => (uniformOfFintype (ZMod 5 × Unit)).bind fun k =>
        (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
          (r, linHash k.1 m + zeroF k.2 r)) (mixedForge b)).map fun p =>
          decide (p.1.2.2 = linHash k.1 p.1.1 + zeroF k.2 p.1.2.1) && decide (p.1 ∉ p.2) := by
  simp only [macStrongGame, carterWegman, mixedForger]
  exact PMF.bind_comm _ _ _

/-- Against `zeroF`, `mixedForge` with uniform coins wins with probability `1 / 2`. -/
private theorem win_game0 :
    winProb (macStrongGame (carterWegman linHash zeroF) mixedForger) = 1 / 2 := by
  rw [hswap0, winProb_bool_bind, game0_true, game0_false]
  simp

/-- Resubmitting wins against a random function iff it agrees on both coins. -/
private theorem mixedTrueRand (k : ZMod 5 × (Bool → ZMod 5)) (r : Bool) :
    (decide (linHash k.1 0 + k.2 r = linHash k.1 0 + k.2 (!r)) &&
      decide (((0 : ZMod 5), ((!r, linHash k.1 0 + k.2 r))) ∉
        [((0 : ZMod 5), (r, linHash k.1 0 + k.2 r))])) =
      decide (k.2 r = k.2 (!r)) := by
  have hfr : ((0 : ZMod 5), ((!r, linHash k.1 0 + k.2 r))) ∉
      [((0 : ZMod 5), (r, linHash k.1 0 + k.2 r))] :=
    fun h => Bool.not_ne_self _ (congrArg (fun p => p.2.1) (List.mem_singleton.mp h))
  have hiff : (linHash k.1 0 + k.2 r = linHash k.1 0 + k.2 (!r)) ↔
      k.2 r = k.2 (!r) :=
    add_left_cancel_iff
  simp only [hiff, hfr, not_false_eq_true, decide_true, Bool.and_true]

/-- The query-free guess wins against a random function iff it outputs `1` at `true`. -/
private theorem mixedFalseRand (k : ZMod 5 × (Bool → ZMod 5)) :
    (decide ((1 : ZMod 5) = linHash k.1 0 + k.2 true) &&
      decide (((0 : ZMod 5), (true, (1 : ZMod 5))) ∉
        ([] : List (ZMod 5 × (Bool × ZMod 5))))) = decide (k.2 true = 1) := by
  have hfr : ((0 : ZMod 5), (true, (1 : ZMod 5))) ∉
      ([] : List (ZMod 5 × (Bool × ZMod 5))) :=
    List.not_mem_nil
  have heq : linHash k.1 0 = 0 := by simp [linHash]
  have hiff : ((1 : ZMod 5) = linHash k.1 0 + k.2 true) ↔ k.2 true = 1 := by
    rw [heq, zero_add]
    exact eq_comm
  simp only [hiff, hfr, not_false_eq_true, decide_true, Bool.and_true]

/-- Against a random function, the `true` branch tests agreement on both coins. -/
private theorem game1_true :
    ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + k.2 r)) (mixedForge true)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      (uniformOfFintype ((Bool → ZMod 5) × Bool)).map fun p =>
        decide (p.1 p.2 = p.1 (!p.2)) := by
  simp only [mf_true, OracleComp.evalLog_liftBind, OracleComp.evalLog_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, mixedTrueRand]
  have hK : ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (uniformOfFintype Bool).bind fun r => PMF.pure (decide (k.2 r = k.2 (!r)))) =
      (uniformOfFintype (Bool → ZMod 5)).bind fun f =>
        (uniformOfFintype Bool).bind fun r => PMF.pure (decide (f r = f (!r))) :=
    collapseKbind (K₁ := ZMod 5) (F := Bool → ZMod 5)
      (fun f : Bool → ZMod 5 => (uniformOfFintype Bool).bind fun r =>
        PMF.pure (decide (f r = f (!r))))
  rw [hK]
  simp only [bind_pure_eq_map, bind_uniform_map]

/-- Against a random function, the `false` branch tests the value at `true`. -/
private theorem game1_false :
    ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + k.2 r)) (mixedForge false)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      (uniformOfFintype (Bool → ZMod 5)).map fun f => decide (f true = 1) := by
  simp only [mf_false, OracleComp.evalLog_pure, PMF.pure_map, mixedFalseRand]
  have hK : ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      PMF.pure (decide (k.2 true = 1))) =
      (uniformOfFintype (Bool → ZMod 5)).bind fun f =>
        PMF.pure (decide (f true = 1)) :=
    collapseKbind (K₁ := ZMod 5) (F := Bool → ZMod 5)
      (fun f : Bool → ZMod 5 => PMF.pure (decide (f true = 1)))
  rw [hK]
  simp only [bind_pure_eq_map]

/-- Agreement on both coins holds for `10` of `50` function-coin pairs. -/
private theorem win_game1_true :
    winProb ((uniformOfFintype ((Bool → ZMod 5) × Bool)).map fun p =>
      decide (p.1 p.2 = p.1 (!p.2))) = 1 / 5 := by
  rw [winProb_map_uniform]
  have hfilter : (Finset.univ.filter fun p : (Bool → ZMod 5) × Bool =>
      decide (p.1 p.2 = p.1 (!p.2)) = true).card = 10 := by decide
  have hcard : Fintype.card ((Bool → ZMod 5) × Bool) = 50 := by decide
  rw [hfilter, hcard]
  norm_num

/-- Output `1` at `true` holds for `5` of `25` random functions. -/
private theorem win_game1_false :
    winProb ((uniformOfFintype (Bool → ZMod 5)).map fun f =>
      decide (f true = 1)) = 1 / 5 := by
  rw [winProb_map_uniform]
  have hfilter : (Finset.univ.filter fun f : Bool → ZMod 5 =>
      decide (f true = 1) = true).card = 5 := by decide
  have hcard : Fintype.card (Bool → ZMod 5) = 25 := by decide
  rw [hfilter, hcard]
  norm_num

/-- The random-function experiment with coins outermost. -/
private theorem hswap1 :
    macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) mixedForger =
      (uniformOfFintype Bool).bind fun b =>
        (uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
          (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
            (r, linHash k.1 m + k.2 r)) (mixedForge b)).map fun p =>
            decide (p.1.2.2 = linHash k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2) := by
  simp only [macStrongGame, carterWegman, mixedForger]
  exact PMF.bind_comm _ _ _

/-- Against a random function, `mixedForge` wins with probability `1 / 5`. -/
private theorem win_game1 :
    winProb (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f)
      mixedForger) = 1 / 5 := by
  have e1 : winProb ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + k.2 r)) (mixedForge true)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      1 / 5 := by
    rw [game1_true]
    exact win_game1_true
  have e0 : winProb ((uniformOfFintype (ZMod 5 × (Bool → ZMod 5))).bind fun k =>
      (OracleComp.evalLog (fun m => (uniformOfFintype Bool).map fun r =>
        (r, linHash k.1 m + k.2 r)) (mixedForge false)).map fun p =>
        decide (p.1.2.2 = linHash k.1 p.1.1 + k.2 p.1.2.1) && decide (p.1 ∉ p.2)) =
      1 / 5 := by
    rw [game1_false]
    exact win_game1_false
  rw [hswap1, winProb_bool_bind, e1, e0]
  norm_num

/-- `mixedForge` with uniform coins makes at most one tagging query. -/
private theorem qb_mixed : mixedForger.QueryBounded 1 := by
  intro b
  cases b
  · change FreeM.IsQueryBounded 1 (mixedForge false)
    rw [mf_false]
    exact FreeM.isQueryBounded_pure 1 _
  · change FreeM.IsQueryBounded 1 (mixedForge true)
    rw [mf_true]
    exact FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- The linear hash over `ZMod 5` is a `1 / 5`-DUF. -/
theorem isDifferenceUnpredictable_linHash : IsDifferenceUnpredictable linHash (1 / 5) := by
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hnodup : ∀ a b : ZMod 5, a * b = 0 → a = 0 ∨ b = 0 := by decide
  refine ⟨⟨0⟩, by norm_num, fun m₀ m₁ hne δ => ?_⟩
  have hdiff : m₁ - m₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  unfold differenceProbability linHash
  let p := fun k : ZMod 5 => k * m₁ - k * m₀ = δ
  change ((@Finset.filter (ZMod 5) p (fun k => Classical.propDecidable (p k))
    Finset.univ).card : ℝ) / Fintype.card (ZMod 5) ≤ 1 / 5
  have hle : (@Finset.filter (ZMod 5) p (fun k => Classical.propDecidable (p k))
      Finset.univ).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    have e : k₁ * (m₁ - m₀) = k₂ * (m₁ - m₀) := by
      have h1' : k₁ * m₁ - k₁ * m₀ = δ := hk₁
      have h2' : k₂ * m₁ - k₂ * m₀ = δ := hk₂
      have heq : k₁ * m₁ - k₁ * m₀ = k₂ * m₁ - k₂ * m₀ := by rw [h1', h2']
      rwa [← mul_sub, ← mul_sub] at heq
    have hzero : (k₁ - k₂) * (m₁ - m₀) = 0 := by rw [sub_mul, e, sub_self]
    rcases hnodup _ _ hzero with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hdiff
  have h1 : ((@Finset.filter (ZMod 5) p (fun k => Classical.propDecidable (p k))
      Finset.univ).card : ℝ) ≤ 1 := by exact_mod_cast hle
  rw [hcard]
  linarith

/-- **Games 1 and 2 for one query.** With the linear hash and randomizers in `Bool`, every forger
with at most one tagging query wins against a truly random function with probability at most
`13 / 20`. -/
theorem winProb_macStrongGame_randomFunction_le_of_queryBounded_one {S : Type*}
    (A : MACForger (ZMod 5) (Bool × ZMod 5) S) (hA : A.QueryBounded 1) :
    winProb (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) A) ≤ 13 / 20 := by
  have h := IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_randomFunction_le
    isDifferenceUnpredictable_linHash 1 A hA
  rw [Fintype.card_bool, ZMod.card 5] at h
  norm_num at h
  exact h

/-- **(7.24) for one query.** With the linear hash and randomizers in `Bool`, every forger with
uniform coins and at most one tagging query wins against the Carter–Wegman MAC built from any
keyed function `F` with probability at most its PRF adversary's advantage plus `13 / 20`. -/
theorem winProb_macStrongGame_le_of_queryBounded_one {KF S : Type*} [Fintype KF] [Nonempty KF]
    [Fintype S] [Nonempty S] (F : KF → Bool → ZMod 5)
    (A : MACForger (ZMod 5) (Bool × ZMod 5) S) (hcoins : A.coins = uniformOfFintype S)
    (hA : A.QueryBounded 1) :
    winProb (macStrongGame (carterWegman linHash F) A) ≤
      prfAdvantage F (prfReduction linHash 1 A.forge) + 13 / 20 := by
  have h := IsDifferenceUnpredictable.winProb_macStrongGame_carterWegman_le
    isDifferenceUnpredictable_linHash F 1 A hcoins hA
  rw [Fintype.card_bool, ZMod.card 5] at h
  norm_num at h
  linarith

/-- With a truly random function as the keyed function, every PRF adversary has advantage `0`. -/
theorem prfAdvantage_randomFunction {X Y S : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty Y] [Fintype S] [Nonempty S] (D : S → OracleComp X Y Bool) :
    prfAdvantage (fun f : X → Y => f) D = 0 := by
  have heq : Cslib.Crypto.PRF.prfReal (fun f : X → Y => f) D =
      Cslib.Crypto.PRF.prfRand D := rfl
  simp [prfAdvantage, heq]

/-- The one-block polynomial hash over `ZMod 3` is not a `1 / 2`-DUF. -/
theorem not_isDifferenceUnpredictable_shiftHash :
    ¬ IsDifferenceUnpredictable shiftHash (1 / 2) := by
  intro h
  obtain ⟨hne, -, hbound⟩ := h
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have hle := hbound 0 1 h01 1
  have heq := diffProb_eq_one shiftHash 0 1 1 hne fun k => by
    change shiftHash k 1 - shiftHash k 0 = 1
    simp only [shiftHash]
    ring
  rw [heq] at hle
  norm_num at hle

/-- Remark 7.5's forger makes one tagging query. -/
theorem queryBounded_shiftForger : shiftForger.QueryBounded 1 := by
  intro r
  exact FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- **Remark 7.5 against a truly random function.** Remark 7.5's forger wins with probability
`1`. -/
theorem winProb_macStrongGame_randomFunction_shiftForger :
    winProb (macStrongGame (carterWegman shiftHash fun f : Bool → ZMod 3 => f) shiftForger) =
      1 := by
  simp [game_shift]

/-- **The difference hypothesis of Games 1 and 2 is needed.** For the one-block polynomial hash,
Remark 7.5's forger exceeds the bound with `ε = 0`. -/
theorem not_winProb_macStrongGame_randomFunction_shiftForger_le :
    ¬ winProb (macStrongGame (carterWegman shiftHash fun f : Bool → ZMod 3 => f) shiftForger) ≤
      0 + ((1 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 3) := by
  rw [winProb_macStrongGame_randomFunction_shiftForger, Fintype.card_bool, ZMod.card 3]
  norm_num

/-- **The difference hypothesis of (7.24) is needed.** For the one-block polynomial hash with a
truly random function as the keyed function, Remark 7.5's forger exceeds the bound with
`ε = 0`. -/
theorem not_winProb_macStrongGame_shiftForger_le :
    ¬ winProb (macStrongGame (carterWegman shiftHash fun f : Bool → ZMod 3 => f) shiftForger) ≤
      prfAdvantage (fun f : Bool → ZMod 3 => f) (prfReduction shiftHash 1 shiftForger.forge) +
        0 + ((1 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 3) := by
  rw [winProb_macStrongGame_randomFunction_shiftForger, prfAdvantage_randomFunction,
    Fintype.card_bool, ZMod.card 3]
  norm_num

/-- The collision forger makes two tagging queries. -/
theorem queryBounded_collForger : collForger.QueryBounded 2 := by
  intro r
  exact FreeM.isQueryBounded_liftBind fun _ =>
    FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- The collision forger does not meet the query budget `0`. -/
theorem not_queryBounded_collForger_zero : ¬ collForger.QueryBounded 0 := by
  intro h
  obtain ⟨x, hx, -⟩ := FreeM.eq_pure_of_isQueryBoundedWith_zero (h ())
  simp only [collForger] at hx
  injection hx

/-- **Remark 7.6 against a truly random function.** The collision forger wins with probability
`3 / 5`: always when its two randomizers coincide, which happens with probability `1 / 2`, and
otherwise exactly when the random function takes the same value at both randomizers. -/
theorem winProb_macStrongGame_randomFunction_collForger :
    winProb (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) collForger) =
      3 / 5 := by
  rw [game_coll2, winProb_map_uniform]
  have hfilter : (Finset.univ.filter fun p : (Bool → ZMod 5) × Bool × Bool =>
      decide (p.1 p.2.2 = p.1 p.2.1) = true).card = 60 := by decide
  have hcard : Fintype.card ((Bool → ZMod 5) × Bool × Bool) = 100 := by decide
  rw [hfilter, hcard]
  norm_num

/-- **The collision term and the query bound of Games 1 and 2 are needed.** The collision forger
exceeds `ε + 1 / |T|`, which is the bound with the query budget `0`. -/
theorem not_winProb_macStrongGame_randomFunction_collForger_le :
    ¬ winProb (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) collForger) ≤
      1 / 5 + ((0 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  rw [winProb_macStrongGame_randomFunction_collForger, Fintype.card_bool, ZMod.card 5]
  norm_num

/-- **The query bound of (7.24) is needed.** With a truly random function as the keyed function
and the query budget `0`, the collision forger exceeds the bound. -/
theorem not_winProb_macStrongGame_collForger_le :
    ¬ winProb (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) collForger) ≤
      prfAdvantage (fun f : Bool → ZMod 5 => f) (prfReduction linHash 0 collForger.forge) +
        1 / 5 + ((0 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  rw [winProb_macStrongGame_randomFunction_collForger, prfAdvantage_randomFunction,
    Fintype.card_bool, ZMod.card 5]
  norm_num

/-- The forgers built from `mixedForge` make at most one tagging query. -/
theorem queryBounded_biasedForger : biasedForger.QueryBounded 1 := by
  intro b
  cases b
  · change FreeM.IsQueryBounded 1 (mixedForge false)
    simp only [mixedForge]
    exact FreeM.isQueryBounded_pure 1 _
  · change FreeM.IsQueryBounded 1 (mixedForge true)
    simp only [mixedForge]
    exact FreeM.isQueryBounded_liftBind fun _ => FreeM.isQueryBounded_pure 0 _

/-- With point-mass coins `true`, the biased forger wins against the identically zero keyed
function with probability `1`. -/
theorem winProb_macStrongGame_zeroF_biasedForger :
    winProb (macStrongGame (carterWegman linHash zeroF) biasedForger) = 1 := by
  simp [game_biased_zero]

/-- The PRF adversary of `mixedForge`, which draws uniform coins, has advantage `3 / 10` against
the identically zero keyed function: the forger wins with probability `1 / 2` against it and
with probability `1 / 5` against a truly random function. -/
theorem prfAdvantage_zeroF_prfReduction_mixedForge :
    prfAdvantage zeroF (prfReduction linHash 1 mixedForge) = 3 / 10 := by
  have h := advantage_macStrongGame_carterWegman_eq_prfAdvantage linHash zeroF 1
    mixedForger rfl qb_mixed
  have h' : prfAdvantage zeroF (prfReduction linHash 1 mixedForge) =
      advantage (macStrongGame (carterWegman linHash zeroF) mixedForger)
        (macStrongGame (carterWegman linHash fun f : Bool → ZMod 5 => f) mixedForger) :=
    h.symm
  rw [h']
  unfold advantage
  rw [win_game0, win_game1]
  norm_num

/-- **The coin hypothesis of (7.24) is needed.** For the biased forger, whose coins are not
uniform, the bound fails: `3 / 10 + 1 / 5 + 1 / 4 + 1 / 5 < 1`. -/
theorem not_winProb_macStrongGame_zeroF_biasedForger_le :
    ¬ winProb (macStrongGame (carterWegman linHash zeroF) biasedForger) ≤
      prfAdvantage zeroF (prfReduction linHash 1 biasedForger.forge) + 1 / 5 +
        ((1 : ℕ) : ℝ) ^ 2 / (2 * Fintype.card Bool) + 1 / Fintype.card (ZMod 5) := by
  have hAdv : prfAdvantage zeroF (prfReduction linHash 1 biasedForger.forge) = 3 / 10 :=
    prfAdvantage_zeroF_prfReduction_mixedForge
  rw [winProb_macStrongGame_zeroF_biasedForger, hAdv, Fintype.card_bool, ZMod.card 5]
  norm_num

end Cslib.Crypto.CarterWegman.SecurityTests
