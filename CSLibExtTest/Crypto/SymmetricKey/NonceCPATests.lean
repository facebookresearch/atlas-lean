/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.NonceCPA

/-! # Regression tests for nonce-based encryption and nonce CPA security -/

namespace Cslib.Crypto.ModesTests

open Cslib.Crypto.Framework Cslib.Crypto.Modes

private abbrev Query := NonceCPAQuery (List.length : List Bool → ℕ) ℕ
private abbrev Ciphertext := ℕ × Bool × List Bool
private abbrev Adversary := NonceCPAAdversary (List.length : List Bool → ℕ) ℕ Ciphertext Bool

/- The toy ciphertext includes the nonce, key, and message, all in the clear. -/
private def toyWithKey (keys : PMF Bool) : NonceEncScheme (List Bool) Bool ℕ Ciphertext where
  gen := keys
  enc k m n := (n, k, m)
  dec k c n := if c.1 = n ∧ c.2.1 = k then some c.2.2 else none

private noncomputable def toy := toyWithKey (PMF.pure true)

example : toy.Correct := by
  apply (NonceEncScheme.correct_iff toy).2
  intro k _ m n
  simp [toy, toyWithKey]

example : toy.dec true (toy.enc true [false, true] 7) 8 = none := by decide

/- The length test is per query, not a fixed length built into the message type. -/
example : ¬ ∃ q : Query, q.left = [] ∧ q.right = [true] := by
  rintro ⟨q, hleft, hright⟩
  simpa [hleft, hright] using q.length_eq

private def firstQuery : Query := ⟨[false], [true], rfl, 0⟩
private def secondQuery (n : ℕ) : Query := ⟨[true, true], [false, false], rfl, n⟩

/- The second nonce depends on the first ciphertext. Its guess checks both ciphertexts. -/
private noncomputable def adaptive : Adversary where
  coins := PMF.pure true
  run _ := .liftBind firstQuery fun c₁ =>
    .liftBind (secondQuery (if c₁.2.2 = [false] then 1 else 2)) fun c₂ =>
      .pure (decide (c₁ = (0, true, [true]) ∧ c₂ = (2, true, [false, false])))

/- The left replies are (0, true, [false]) and (1, true, [true, true]). -/
private theorem adaptive_left : nonceCpaTranscript toy adaptive false = PMF.pure (false, [0, 1]) := by
  rw [nonceCpaTranscript_eq_bind]
  simp [toy, toyWithKey, adaptive, firstQuery, secondQuery, -PFunctor.FreeM.liftBind_eq,
    OracleComp.evalLog_liftBind, PMF.pure_map]

/- The right replies are (0, true, [true]) and (2, true, [false, false]). -/
private theorem adaptive_right : nonceCpaTranscript toy adaptive true = PMF.pure (true, [0, 2]) := by
  rw [nonceCpaTranscript_eq_bind]
  simp [toy, toyWithKey, adaptive, firstQuery, secondQuery, -PFunctor.FreeM.liftBind_eq,
    OracleComp.evalLog_liftBind, PMF.pure_map]

private theorem adaptive_respects : adaptive.NonceRespecting toy := by
  rw [NonceCPAAdversary.nonceRespecting_iff]
  intro b t ht
  cases b
  · rw [adaptive_left, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst t
    decide
  · rw [adaptive_right, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst t
    decide

private theorem adaptive_advantage : nonceCpaAdvantage toy adaptive = 1 := by
  rw [nonceCpaAdvantage_eq, nonceCpaExp_eq_map, nonceCpaExp_eq_map, adaptive_left, adaptive_right,
    PMF.pure_map, PMF.pure_map]
  norm_num [winProb_pure]

/- A random key is shared by both queries; independent fresh keys would disagree half the time. -/
private noncomputable def compareKeys : Adversary where
  coins := PMF.pure true
  run _ := .liftBind firstQuery fun c₁ =>
    .liftBind (secondQuery 1) fun c₂ => .pure (c₁.2.1 == c₂.2.1)

example (b : Bool) : nonceCpaTranscript (toyWithKey fairCoin) compareKeys b =
    PMF.pure (true, [0, 1]) := by
  rw [nonceCpaTranscript_eq_bind]
  have h (k : Bool) :
      (OracleComp.evalLog
        (fun q : Query => PMF.pure ((q.nonce, k, pick (q.left, q.right) b) : Ciphertext))
        (compareKeys.run true)).map (fun t => (t.1, t.2.map fun entry => entry.1.nonce)) =
        PMF.pure (true, [0, 1]) := by
    simp [compareKeys, firstQuery, secondQuery, -PFunctor.FreeM.liftBind_eq,
      OracleComp.evalLog_liftBind, PMF.pure_map]
  have hc : compareKeys.coins = PMF.pure true := rfl
  simp only [toyWithKey, hc, PMF.pure_bind, h, PMF.bind_const]

/- On right responses only, repeat the first nonce after an intervening fresh query. -/
private noncomputable def repeatOnRight : Adversary where
  coins := PMF.pure true
  run _ := .liftBind firstQuery fun c =>
    .liftBind (secondQuery 1) fun _ =>
      .liftBind (secondQuery (if c.2.2 = [true] then 0 else 2)) fun _ =>
        .pure (c.2.2 == [true])

private theorem repeatOnRight_right :
    nonceCpaTranscript toy repeatOnRight true = PMF.pure (true, [0, 1, 0]) := by
  rw [nonceCpaTranscript_eq_bind]
  simp [toy, toyWithKey, repeatOnRight, firstQuery, secondQuery, -PFunctor.FreeM.liftBind_eq,
    OracleComp.evalLog_liftBind, PMF.pure_map]

example : nonceCpaTranscript toy repeatOnRight false = PMF.pure (false, [0, 1, 2]) := by
  rw [nonceCpaTranscript_eq_bind]
  simp [toy, toyWithKey, repeatOnRight, firstQuery, secondQuery, -PFunctor.FreeM.liftBind_eq,
    OracleComp.evalLog_liftBind, PMF.pure_map]

private theorem repeatOnRight_not_respects : ¬ repeatOnRight.NonceRespecting toy := by
  rw [NonceCPAAdversary.nonceRespecting_iff]
  intro h
  have hfresh := h true (true, [0, 1, 0]) (by simp [repeatOnRight_right])
  exact (by decide : ¬ ([0, 1, 0] : List ℕ).Nodup) hfresh

/- Unsupported coins and impossible answers can enter the branch that repeats a nonce. -/
private noncomputable def unreachableRepeat : Adversary where
  coins := PMF.pure true
  run r := .liftBind firstQuery fun c =>
    .liftBind (secondQuery (if r && c.2.1 then 1 else 0)) fun _ => .pure false

example : unreachableRepeat.NonceRespecting toy := by
  rw [NonceCPAAdversary.nonceRespecting_iff]
  intro b t ht
  have hlog : nonceCpaTranscript toy unreachableRepeat b = PMF.pure (false, [0, 1]) := by
    rw [nonceCpaTranscript_eq_bind]
    cases b <;> simp [toy, toyWithKey, unreachableRepeat, firstQuery, secondQuery,
      -PFunctor.FreeM.liftBind_eq, OracleComp.evalLog_liftBind, PMF.pure_map]
  rw [hlog, PMF.support_pure, Set.mem_singleton_iff] at ht
  subst t
  decide

/- An empty run has no nonce and sends the same guess in both worlds. -/
private noncomputable def noQueries : Adversary where
  coins := PMF.pure true
  run _ := .pure true

private theorem noQueries_log (b : Bool) : nonceCpaTranscript toy noQueries b = PMF.pure (true, []) := by
  rw [nonceCpaTranscript_eq_bind]
  simp [toy, toyWithKey, noQueries, PMF.pure_map]

example : noQueries.NonceRespecting toy := by
  simp [NonceCPAAdversary.nonceRespecting_iff, noQueries_log]

example : nonceCpaAdvantage toy noQueries = 0 := by
  simp [nonceCpaAdvantage_eq, nonceCpaExp_eq_map, noQueries_log]

/- Client: the same admissible, nonce-respecting adversary wins at every security parameter. -/
example : ¬ NonceCPASecure (fun _ => toy) (fun _ : ℕ → Adversary => True) := by
  intro h
  have hneg := (nonceCPASecure_iff _ _).1 h (fun _ => adaptive) trivial (fun _ => adaptive_respects)
  rw [show (fun n : ℕ => nonceCpaAdvantage toy ((fun _ : ℕ => adaptive) n)) = fun _ => 1 by
    funext n; exact adaptive_advantage] at hneg
  exact not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1) hneg

/- If the only admissible family repeats a nonce, it is excluded from the security quantifier. -/
example : NonceCPASecure (fun _ => toy) (fun A : ℕ → Adversary => A = fun _ => repeatOnRight) := by
  apply (nonceCPASecure_iff _ _).2
  intro A hA hfresh
  subst A
  exact (repeatOnRight_not_respects (hfresh 0)).elim

end Cslib.Crypto.ModesTests
