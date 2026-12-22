/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Orientation of discordant pairs under bias drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. Vadhan describes extracting from an
unknown iid coin. In this nonidentically distributed setting, unequal within-pair biases can
introduce error; the finite stopping and orientation bounds are derived here. The probability
reading of the formulas assumes that all bits are independent, both within and across pairs,
with one-probabilities in $[0,1]$.
-/

@[expose] public section
namespace MathlibExt.Probability.DriftingDiscordantPairBalance

/-- **Probability of continuing past a pair.** With independent bits having one
probabilities $p,q$, the pair is discarded when the two bits agree. Pair parameters may
vary across the independent pairs in the block. Empty input produces no output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. The book motivates iid biased-coin
extraction. This discard probability does not assume equal biases within a pair. -/
noncomputable def skipMass (p q : ℝ) := p*q+(1-p)*(1-q)

/-- **Output masses before conditioning on success.** A bit attached to each pair says
whether its two discordant outcomes are relabeled in reverse order. Stop at the first
disagreement, and return nothing if every pair is discarded. When all bits are independent,
both within and across pairs, with one-probabilities in $[0,1]$, the components are the two raw
output masses; when their sum (the return mass) is positive, their difference divided by their
sum is the conditional signed bias. The empty list gives `(0,0)`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. Vadhan discusses extraction from
biased bits. This stopping experiment tracks both censoring and within-pair bias drift. -/
noncomputable def law : List (ℝ × ℝ × Bool) → ℝ × ℝ
  | [] => (0,0)
  | (p,q,b)::xs => let u := law xs; let c := skipMass p q
    ((if b then q*(1-p) else p*(1-q))+c*u.1,(if b then p*(1-q) else q*(1-p))+c*u.2)

/-- **Survival-weighted oriented drifts.** Store the signed local drift of each pair,
scaled by the probability of having reached it before returning a bit (for bits independent
both within and across pairs, with one-probabilities in $[0,1]$). Each earlier discarded
pair multiplies all later contributions by its agreement probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. Vadhan motivates extraction for iid
inputs. The weighted drift list permits different pair parameters. -/
noncomputable def terms : List (ℝ × ℝ × Bool) → List ℝ
  | [] => []
  | (p,q,b)::xs => (if b then -(p-q) else p-q)::(terms xs).map (skipMass p q*·)

/-- **Exact survival and imbalance.** For bits independent both within and across pairs,
with one-probabilities in the unit interval, the chance of no output is the product of the
agreement probabilities.
The signed imbalance is the sum of the local oriented drifts, each multiplied by agreement
probabilities at all earlier pairs. The algebraic identities remain valid for real parameters;
the restrictions to probabilities matter for interpreting the masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. The source's iid example has zero
local drift. The exact heterogeneous signed contributions and finite horizon are derived here. -/
theorem masses (xs : List (ℝ × ℝ × Bool)) :
    1-(law xs).1-(law xs).2=(xs.map (fun v ↦ skipMass v.1 v.2.1)).prod ∧
      (law xs).1-(law xs).2=(terms xs).sum := by
  induction xs with
  | nil => norm_num [law,terms]
  | cons v xs ih =>
    rcases v with ⟨p,q,b⟩; constructor
    · simp only [law,List.map_cons,List.prod_cons]; rw [← ih.1]
      cases b <;> dsimp [skipMass] <;> ring
    · have scale (L : List ℝ) (c : ℝ) : (L.map (c*·)).sum=c*L.sum := by
        induction L with
        | nil => simp
        | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
      simp only [law,terms,List.sum_cons,scale]; rw [← ih.2]; cases b <;> dsimp <;> ring

/-- **Orientations suppress drift without changing the chance of a return.** Take a list of
pairs of one-probabilities in $[0,1]$ (read as bits independent both within and across pairs)
and a nonnegative bound $M$ on the absolute local drift $|p-q|$ of every pair. Then there is a
fixed orientation per pair such that the absolute raw output imbalance is at most $M$. The
orientation does not inspect the outcomes. When the total return mass is positive, dividing by
it gives the conditional bias; this is not a claim of exact fairness under arbitrary unknown
drift.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, biased coin sources and Definition 6.1, pp. 167–168. Vadhan defines approximate
extraction. The known-drift sign choice here is an additional deterministic calibration, not an
extractor universal over unknown biases. -/
theorem orient (v : List (ℝ × ℝ)) (M : ℝ) (nonneg : 0 ≤ M)
    (par : ∀ x ∈ v, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 ∧ |x.1 - x.2| ≤ M) :
    ∃ xs : List (ℝ × ℝ × Bool),xs.map (fun a ↦ (a.1,a.2.1))=v ∧ |(law xs).1-(law xs).2| ≤ M := by
  induction v with
  | nil => exact ⟨[],rfl,by simpa [law] using nonneg⟩
  | cons a v ih =>
    obtain ⟨p,q⟩ := a; obtain ⟨pp,pu,qp,qu,drift⟩ := par (p,q) (by simp)
    obtain ⟨ys,eq,bound⟩ := ih (fun x hx ↦ par x (by simp [hx]))
    have cm : 0 ≤ skipMass p q := add_nonneg (mul_nonneg pp qp)
      (mul_nonneg (by linarith) (by linarith))
    have cu : skipMass p q ≤ 1 := by
      dsimp [skipMass]; nlinarith [mul_nonneg pp (sub_nonneg.mpr qu),
        mul_nonneg qp (sub_nonneg.mpr pu)]
    let z := skipMass p q*((law ys).1-(law ys).2)
    have bz : |z| ≤ M := by
      rw [abs_mul,abs_of_nonneg cm]; nlinarith [mul_le_mul_of_nonneg_left bound cm]
    have choose (u w : ℝ) (hu : |u| ≤ M) (hw : |w| ≤ M) :
        ∃ b : Bool,|(if b then -u else u)+w| ≤ M := by
      rcases le_total 0 u with h|h <;> rcases le_total 0 w with g|g
      · exact ⟨true,by simp only [ite_true]; rw [abs_le] at *; constructor <;> linarith⟩
      · exact ⟨false,by simp only [Bool.false_eq_true,ite_false]; rw [abs_le] at *
                        constructor <;> linarith⟩
      · exact ⟨false,by simp only [Bool.false_eq_true,ite_false]; rw [abs_le] at *
                        constructor <;> linarith⟩
      · exact ⟨true,by simp only [ite_true]; rw [abs_le] at *; constructor <;> linarith⟩
    obtain ⟨b,hb⟩ := choose (p-q) z drift bz
    refine ⟨(p,q,b)::ys,by simp [eq],?_⟩
    have formula : (law ((p,q,b)::ys)).1-(law ((p,q,b)::ys)).2=(if b then -(p-q) else p-q)+z := by
      cases b <;> dsimp [law,z] <;> ring
    rwa [formula]

end MathlibExt.Probability.DriftingDiscordantPairBalance
