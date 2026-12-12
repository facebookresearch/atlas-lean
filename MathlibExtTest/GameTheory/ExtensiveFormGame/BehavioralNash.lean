/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.BehavioralNash

/-!
**Testing behavioral deviations.** Two players choose bits $a,b$. The second does not see the
first choice. The first wants the bits to match and the second wants them to differ. The tests,
proved here, show that this game has a behavioral Nash equilibrium but no deterministic one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.2, Corollary 6.2.9, p. 122, states the general existence
result. The two-bit test instance, its behavioral equilibrium and the exclusion of deterministic
equilibria are checked here.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.BehavioralNash

open MathlibExt.GameTheory ExtensiveFormGame

private abbrev Act := fun (_ : Bool) (_ : Unit) => Bool

private def hiddenBit : ExtensiveFormGame Bool (fun _ => Unit) Act :=
  .decision false () fun a => .decision true () fun b =>
    .terminal fun i => if (a != b) = i then 1 else 0

private theorem hiddenBit_perfectRecall (i : Bool) : hiddenBit.PerfectRecall i := by
  have hlen (l : hiddenBit.Leaf) : (hiddenBit.trace i l).length = 1 := by
    obtain ⟨a, b, u⟩ := l
    cases i <;> simp [hiddenBit, trace, ownMove]
  intro l l' p q p' q' h a a' he he'
  have h₁ := hlen l
  have h₂ := hlen l'
  rw [he] at h₁
  rw [he'] at h₂
  simp only [List.length_append, List.length_cons] at h₁ h₂
  rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0),
    List.eq_nil_of_length_eq_zero (by omega : p'.length = 0)]

-- Neither the deviator nor the fixed opponent has to play a pure plan.
example : ∃ β : ∀ i, BehaviorStrategy Act i, ∀ (i : Bool) (d : PMF Bool),
    hiddenBit.expectedPayoff (hiddenBit.behaviorDistribution (Function.update β i (fun _ => d))) i ≤
      hiddenBit.expectedPayoff (hiddenBit.behaviorDistribution β) i := by
  obtain ⟨β, hβ⟩ := exists_isBehavioralNash hiddenBit hiddenBit_perfectRecall
  exact ⟨β, fun i d => hβ i (fun _ => d)⟩

private theorem payoff_of_deterministic (β : ∀ i, BehaviorStrategy Act i) (a b i : Bool)
    (ha : β false () = PMF.pure a) (hb : β true () = PMF.pure b) :
    hiddenBit.expectedPayoff (hiddenBit.behaviorDistribution β) i =
      (if (a != b) = i then 1 else 0) := by
  let l : hiddenBit.Leaf := ⟨a, b, PUnit.unit⟩
  have law : hiddenBit.behaviorDistribution β = PMF.pure l := by
    simp only [hiddenBit, behaviorDistribution, ha, hb, PMF.pure_bind]
    erw [PMF.pure_map, PMF.pure_map]
  rw [law, expectedPayoff, Finset.sum_eq_single l]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    rfl
  · intro k _ hk
    simp [PMF.pure_apply_of_ne _ _ hk]
  · simp

-- The equilibrium just obtained cannot be a deterministic profile: when the bits agree the
-- second player can switch; when they differ the first can match the second.
example (s : ∀ i, PureStrategy Act i) : ¬ hiddenBit.IsBehavioralNash (pureBehavior s) := by
  intro hn
  have hbase (i : Bool) := payoff_of_deterministic (pureBehavior s) (s false ()) (s true ()) i
    rfl rfl
  by_cases he : s false () = s true ()
  · have h := hn true (fun _ => PMF.pure (!(s false ())))
    rw [payoff_of_deterministic _ (s false ()) (!(s false ())) true (by simp [pureBehavior])
      (by simp), hbase] at h
    norm_num [← he] at h
  · have h := hn false (fun _ => PMF.pure (s true ()))
    rw [payoff_of_deterministic _ (s true ()) (s true ()) false (by simp)
      (by simp [pureBehavior]), hbase] at h
    norm_num [he] at h

end MathlibExtTest.GameTheory.ExtensiveFormGame.BehavioralNash
