/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.HonestHypocriticalStability
import Mathlib.Tactic.NormNum

/-!
# Tests for honest and hypocritical stability

Concrete instances of `honest_hypocritical_stability` at `p = q = 1 / 2` (so `q̄ = 3 / 4`):
unconditional defection is strictly stable and, at `b / c = 6 / 5`, the only strict ESS;
at `b / c = 4` the hypocritical, honest, `CCCD` and `CDCC` rules are strictly stable under
suitable norms, the honest rule under Simple Standing but not under Scoring; plus the
threshold identity and the counts of rules, norms, and honest norms. Further instances at
`p = 1 / 4`, `q = 1 / 2` (so `q̄ = 5 / 8`) separate the thresholds: at `b / c = 2`, between
`q̄ / q = 5 / 4` and `q̄ / p = 5 / 2` and between `q̄ / ((1 - p) * q) = 5 / 3` and
`q̄ / (p * q) = 5`, the honest rule and `CCCD` are strictly stable but only one of each
pair of hypotheses holds; at `b / c = 6 / 5 ≤ q̄ / q` the honest rule under Simple Standing
is not strictly stable; and `CDDD` at `b / c = 3` and `CDCC` at `b / c = 6` are strictly
stable under suitable norms.
-/

namespace DomainsTest.Biology.HonestHypocriticalStability

open Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
open WantedExt.Biology.HonestHypocriticalStabilityWanted

-- `DDDD` is strictly stable at `b = 4`, `c = 1`, `p = q = 1 / 2`, under every norm.
example (n : SocialNorm) :
    IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) n (rule .D .D .D .D) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨hdddd, _, _, _, _, _, _, _, _⟩ := h
  exact hdddd n

-- Below both thresholds (`b / c = 6 / 5 < 3 / 2`), `DDDD` is the only strict ESS.
example (n : SocialNorm) (a : ActionRule)
    (ha : IsStrictESSUnderRareErrors (6 / 5) 1 (1 / 2) (1 / 2) n a) :
    a = rule .D .D .D .D := by
  have h := honest_hypocritical_stability (6 / 5) 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, honly, _, _, _, _, _, _, _⟩ := h
  refine honly ?_ n a ha
  constructor <;> unfold meanObs <;> norm_num

-- Above `q̄ / p`, the hypocritical rule is strictly stable under some norm.
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) n (rule .C .D .D .D) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hcddd, _, _, _, _, _, _⟩ := h
  refine hcddd ?_
  unfold meanObs
  norm_num

-- The honest rule is strictly stable under Simple Standing in both situations.
example : IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) (fun _ => simpleStanding)
    (rule .C .D .C .D) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, hcdcd, _, _, _, _, _⟩ := h
  refine (hcdcd _).mpr ⟨?_, ?_⟩
  · unfold meanObs
    norm_num
  · intro s
    exact Or.inl rfl

-- The honest rule is not strictly stable under Scoring.
example : ¬ IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) (fun _ => scoring)
    (rule .C .D .C .D) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, hcdcd, _, _, _, _, _⟩ := h
  rw [hcdcd]
  rintro ⟨-, hn⟩
  rcases hn .inPublic with h | h | h <;> exact absurd h (by decide)

-- Above `q̄ / ((1 - p) * q)`, the rule `CCCD` is strictly stable under some norm.
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) n (rule .C .C .C .D) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, _, hcccd, _, _, _⟩ := h
  refine hcccd ?_
  unfold meanObs
  norm_num

-- Above `q̄ / (p * q)`, the rule `CDCC` is strictly stable under some norm.
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 4 1 (1 / 2) (1 / 2) n (rule .C .D .C .C) := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, _, _, hcdcc, _, _⟩ := h
  refine hcdcc ?_
  unfold meanObs
  norm_num

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 2` above `5 / 3` but below `5`, `CCCD`
-- is strictly stable under some norm (only its hypothesis holds).
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 2 1 (1 / 4) (1 / 2) n (rule .C .C .C .D) := by
  have h := honest_hypocritical_stability 2 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, _, hcccd, _, _, _⟩ := h
  refine hcccd ?_
  unfold meanObs
  norm_num

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 6` above `5`, `CDCC` is strictly stable.
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 6 1 (1 / 4) (1 / 2) n (rule .C .D .C .C) := by
  have h := honest_hypocritical_stability 6 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, _, _, hcdcc, _, _⟩ := h
  refine hcdcc ?_
  unfold meanObs
  norm_num

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 2` above `q̄ / q = 5 / 4` but below
-- `q̄ / p = 5 / 2`, the honest rule is strictly stable under Simple Standing.
example : IsStrictESSUnderRareErrors 2 1 (1 / 4) (1 / 2) (fun _ => simpleStanding)
    (rule .C .D .C .D) := by
  have h := honest_hypocritical_stability 2 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, hcdcd, _, _, _, _, _⟩ := h
  refine (hcdcd _).mpr ⟨?_, ?_⟩
  · unfold meanObs
    norm_num
  · intro s
    exact Or.inl rfl

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 3` above `q̄ / p = 5 / 2`, the hypocritical
-- rule is strictly stable under some norm.
example : ∃ n : SocialNorm,
    IsStrictESSUnderRareErrors 3 1 (1 / 4) (1 / 2) n (rule .C .D .D .D) := by
  have h := honest_hypocritical_stability 3 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hcddd, _, _, _, _, _, _⟩ := h
  refine hcddd ?_
  unfold meanObs
  norm_num

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 6 / 5 ≤ q̄ / q = 5 / 4`, the honest rule
-- under Simple Standing is not strictly stable (threshold side of the iff).
example : ¬ IsStrictESSUnderRareErrors (6 / 5) 1 (1 / 4) (1 / 2)
    (fun _ => simpleStanding) (rule .C .D .C .D) := by
  have h := honest_hypocritical_stability (6 / 5) 1 (1 / 4) (1 / 2) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, hcdcd, _, _, _, _, _⟩ := h
  rw [hcdcd]
  rintro ⟨hlt, -⟩
  unfold meanObs at hlt
  norm_num at hlt

-- At `p = 1 / 4`, `q = 1 / 2`, with `b / c = 6 / 5` below both `5 / 4` and `5 / 2`,
-- `DDDD` is the only strict ESS.
example (n : SocialNorm) (a : ActionRule)
    (ha : IsStrictESSUnderRareErrors (6 / 5) 1 (1 / 4) (1 / 2) n a) :
    a = rule .D .D .D .D := by
  have h := honest_hypocritical_stability (6 / 5) 1 (1 / 4) (1 / 2) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, honly, _, _, _, _, _, _, _⟩ := h
  refine honly ?_ n a ha
  constructor <;> unfold meanObs <;> norm_num

-- The threshold identity and the counts of rules, norms, and honest norms.
example : meanObs (1 / 2 : ℝ) (1 / 2) / (1 / 2) = 1 + (1 / 2) * (1 - 1 / 2) / (1 / 2) ∧
    meanObs (1 / 2 : ℝ) (1 / 2) / (1 / 2) < 1 / (1 / 2) ∧
    Fintype.card ActionRule = 16 ∧ Fintype.card SocialNorm = 256 ∧
    Fintype.card {n : SocialNorm //
      ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning} = 9 := by
  have h := honest_hypocritical_stability 4 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, _, _, hnine, _, _, hid, hcards⟩ := h
  exact ⟨hid.1, hid.2, hcards.1, hcards.2, hnine⟩

end DomainsTest.Biology.HonestHypocriticalStability
