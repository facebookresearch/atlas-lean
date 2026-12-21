/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Registering several required signers of a service -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GateRegistrationCost
open Finset

/-- **Owner's net proceeds from registering required signers.** Take as input the
unit-service credit schedule for all $k$ owner signers and any one of $n$ outside
suppliers: one minus the reciprocal of the number of ways to place the signers in
$n+k$ positions. A nonnegative integer number of names may be registered, including
none. Subtract a fixed fee per name from aggregate owner credit. The ordering that
gives the gross schedule is not a choice available to the owner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, concerns required
coalition members. The credit schedule is an input to the registration choice here. -/
def proceeds (n k : ℕ) (fee : ℝ) : ℝ := 1 - 1 / ((n + k).choose n : ℝ) - (k : ℝ) * fee

/-- **One registration is uniquely optimal between two explicit fees.** For a positive
outside supplier count $n$ and strictly positive fee $f$, maximize net owner credit
over all nonnegative whole counts of signers. A maximizer exists and the complete
set is determined by the two adjacent marginal credits, retaining equality at either
boundary; zero has no previous increment. The marginal credit after $k$ names is
$n/[(n+k+1)\binom{n+k}{n}]$. Exactly one name is the sole optimum precisely for
$n/[(n+1)(n+2)]<f<n/(n+1)$. In particular any fixed fee strictly between zero and one
selects just one name once $1/(n+1)$ is smaller than both $f$ and $1-f$: additional
suppliers make the first registration worthwhile without justifying a second.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.1, p. 206, describes a coalition
with required members. The fee interval and optimal name counts are derived here. -/
theorem names (n : ℕ) (outside : 0 < n) (f : ℝ) (fee : 0 < f) :
    let C := fun k : ℕ => ((n + k).choose n : ℝ)
    let inc := fun k : ℕ => (n : ℝ) / (((n : ℝ) + k + 1) * C k)
    let net := fun k => proceeds n k f
    (∃ k,∀ j, net j≤net k) ∧
      (∀ k, (∀ j, net j≤net k) ↔ inc k≤f ∧ ∀ j, k=j + 1 → f ≤ inc j) ∧
      ((∀ k, (∀ j, net j≤net k) ↔ k=1) ↔ (n : ℝ) / (((n : ℝ) + 1) * (n + 2))<f ∧
        f<n / (n + 1 : ℝ)) ∧
      (1 / ((n : ℝ) + 1)<min f (1 - f) → ∀ k, (∀ j, net j≤net k) ↔ k=1) := by
  classical
  intro C inc net
  have cp k : 0<C k := by dsimp [C]; exact_mod_cast Nat.choose_pos (show n≤n + k by omega)
  have recurrence k : C k * ((n : ℝ) + k + 1)=C (k + 1) * ((k : ℝ) + 1) := by
    have z := Nat.choose_mul_succ_eq (n + k) n
    rw [show n + k + 1 - n=k + 1 by omega] at z; dsimp [C]; exact_mod_cast z
  have gap k : net (k + 1) - net k=inc k - f := by
    dsimp [net, inc, proceeds]; change (1 - 1 / C (k + 1) - _ * f) - (1 - 1 / C k - _ * f)=_
    rw [Nat.cast_add_one]; field_simp [(cp k).ne', (cp (k + 1)).ne']
    nlinarith only [recurrence k, congrArg (fun z : ℝ => C k * z) (recurrence k)]
  have down {i j : ℕ} (h : i≤j) : inc j ≤ inc i := by
    have e : C i≤C j := by
      dsimp [C]; exact_mod_cast Nat.choose_le_choose n (Nat.add_le_add_left h n)
    dsimp [inc]; apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) (cp i))
    have cmp : (n : ℝ) + i + 1≤n + j + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left h n) 1
    exact mul_le_mul cmp e (cp i).le (by positivity)
  have opt k : (∀ j, net j≤net k) ↔ inc k≤f ∧ ∀ j, k=j + 1 → f ≤ inc j := by
    constructor
    · intro h; refine ⟨by linarith only [h (k + 1), gap k], ?_⟩
      rintro j rfl; linarith only [h j, gap j]
    · rintro ⟨after, before⟩ j; rcases le_total k j with le|le
      · induction j, le using Nat.le_induction with
        | base => rfl
        | succ j h ih => linarith only [gap j, (down h).trans after, ih]
      · cases k with
        | zero =>
          have z : j=0 := by omega
          exact z ▸ le_rfl
        | succ k =>
          have grow s (hs : s≤k) : net s≤net (s + 1) := by
            linarith only [gap s, (before k rfl).trans (down hs)]
          have path s (js : j≤s) (lim : s≤k + 1) : net j≤net s := by
            induction s, js using Nat.le_induction with
            | base => rfl
            | succ s lo ih => exact (ih (by omega)).trans (grow s (by omega))
          exact path _ le le_rfl
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / f)
  have one k : 1≤C k := by dsimp [C]; exact_mod_cast Nat.choose_pos (show n≤n + k by omega)
  have hit : ∃ k, inc k≤f := by
    refine ⟨N, (div_le_iff₀ (mul_pos (by positivity) (cp N))).2 ?_⟩
    have z := (div_lt_iff₀ fee).1 hN
    have v := mul_le_mul_of_nonneg_left (one N) (show 0≤f * ((n : ℝ) + N + 1) by positivity)
    nlinarith only [z, v, mul_nonneg fee.le (show 0≤(n : ℝ) + 1 by positivity)]
  have existsBest : ∃ k,∀ j, net j≤net k := by
    let k := Nat.find hit; refine ⟨k, (opt k).2 ⟨Nat.find_spec hit, ?_⟩⟩
    intro j eq
    exact (lt_of_not_ge (Nat.find_min hit (show j<Nat.find hit by change j<k; omega))).le
  have z0 : inc 0=(n : ℝ) / (n + 1) := by simp [inc, C]
  have z1 : inc 1=(n : ℝ) / (((n : ℝ) + 1) * (n + 2)) := by
    dsimp [inc, C]; rw [Nat.choose_succ_self_right]; push_cast; ring_nf
  have exactOne : (∀ k, (∀ j, net j≤net k) ↔ k=1) ↔ inc 1<f ∧ f < inc 0 := by
    constructor
    · intro unique; have best := (unique 1).2 rfl; have lo := (opt 1).1 best
      have v := lo.2 0 rfl; have lt1 : inc 1≠f := by
        intro e; have z : net 2=net 1 := by linarith only [gap 1, e]
        have bad := (unique 2).1 (fun j => (best j).trans z.ge); omega
      have lt0 : f≠inc 0 := by
        intro e; have z : net 1=net 0 := by linarith only [gap 0, e]
        have bad := (unique 0).1 (fun j => (best j).trans z.le); omega
      exact ⟨lt_of_le_of_ne lo.1 lt1, lt_of_le_of_ne v lt0⟩
    · rintro ⟨lo, hi⟩ k; constructor
      · intro best; have cond := (opt k).1 best
        rcases k with _|k
        · exact (hi.not_ge cond.1).elim
        · cases k with
          | zero => rfl
          | succ j =>
            have big := cond.2 (j + 1) rfl; have small := down (show 1≤j + 1 by omega)
            exact (lo.not_ge (big.trans small)).elim
      · rintro rfl; refine (opt 1).2 ⟨lo.le, ?_⟩; intro j e; have zj : j=0 := by omega
        simpa only [zj] using hi.le
  refine ⟨existsBest, opt, by simpa only [z0, z1] using exactOne, ?_⟩
  intro bound; apply exactOne.2; rw [z0, z1]
  have h := lt_min_iff.mp bound; have den : (0 : ℝ)<n + 1 := by positivity
  have nk : (0 : ℝ)<n := by exact_mod_cast outside
  constructor
  · apply lt_trans _ h.1; apply (div_lt_div_iff₀ (mul_pos den (by positivity)) den).2
    nlinarith only [den]
  · apply (lt_div_iff₀ den).2; have v := (div_lt_iff₀ den).1 h.2; nlinarith only [v]

end MathlibExt.GameTheory.GateRegistrationCost
