/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Changing a continuing agreement inside participation bounds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ParticipationTransferAdjustment

/-- **Feasible transfer histories and their exact adjustment expense.** Start at
transfer $s$. At each renegotiation the two partners accept an interval of transfers:
the first coordinate is its lower endpoint, the second its upper endpoint. To choose
$z$ after $x$ costs $|z-x|$. The list records the most recent agreement first;
`history s dates z c` says that an actual sequence can end at $z$ at total cost $c$.
There is no discount and the interval endpoints may be negative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns alternatives
available to an agent. The participation intervals and adjustment costs are specified here. -/
inductive history (s : ℝ) : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | initial : history s [] s 0
  | settle {L x c l u z} : history s L x c → l≤z → z≤u → history s ((l, u)::L) z (c+|z - x|)

/-- **Projecting the old transfer gives the full terminal cost frontier without foresight.**
For any starting transfer and finite sequence of nonempty closed participation
intervals, choose the point of each new interval nearest the preceding selection.
Record the last such choice $v$ and its cumulative expense $C$. Every feasible
history ending at $z$ costs at least $C+|z-v|$. At each nonempty horizon that bound
is attained for every allowed terminal transfer, not just the online choice. Thus
$v$ is the unique least-cost endpoint, even against schemes that know all later
intervals in advance. The empty history leaves the starting position unchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The online transfer policy and the terminal cost frontier are proved here. -/
theorem frontier (s : ℝ) :
    let applyDate := fun (I v : ℝ × ℝ) =>
      let z := max I.1 (min v.1 I.2); (z, v.2+|z - v.1|)
    let state := fun L => List.foldr applyDate (s, 0) L
    (∀ L, (∀ I ∈ L, I.1≤I.2) → history s L (state L).1 (state L).2 ∧
      ∀ z c, history s L z c → (state L).2+|z - (state L).1|≤c) ∧
      ∀ L l u, (∀ I ∈ L, I.1≤I.2) → l≤u → ∀ z ∈ Set.Icc l u,
        let v := state ((l, u)::L)
        IsLeast {c | history s ((l, u)::L) z c} (v.2+|z - v.1|) := by
  intro applyDate state
  have proj (x l u z : ℝ) (lo : l≤z) (hi : z≤u) :
      let v := max l (min x u)
      l≤v ∧ v≤u ∧ |z - x|=|v - x|+|z - v| := by
    intro v; rcases le_total x l with a|a
    · have e : v=l := max_eq_left ((min_le_left ..).trans a); rw [e]
      rw [abs_of_nonneg (by linarith : 0≤z - x), abs_of_nonneg (by linarith : 0≤l - x),
        abs_of_nonneg (sub_nonneg.mpr lo)]; exact ⟨le_rfl, lo.trans hi, by ring⟩
    · rcases le_total x u with b|b
      · have e : v=x := by dsimp [v]; rw [min_eq_left b, max_eq_right a]
        rw [e]; simp [a, b]
      · have e : v=u := by dsimp [v]; rw [min_eq_right b, max_eq_right (lo.trans hi)]
        rw [e, abs_of_nonpos (by linarith : z - x≤0), abs_of_nonpos (by linarith : u - x≤0),
          abs_of_nonpos (sub_nonpos.mpr hi)]; exact ⟨lo.trans hi, le_rfl, by ring⟩
  have step L l u : state ((l, u)::L)=applyDate (l, u) (state L) := rfl
  have online L (ok : ∀ I ∈ L, I.1≤I.2) : history s L (state L).1 (state L).2 ∧
      ∀ z c, history s L z c → (state L).2+|z - (state L).1|≤c := by
    induction L with
    | nil => refine ⟨history.initial, ?_⟩; intro z c paid; cases paid; simp [state]
    | cons I L ih =>
      obtain ⟨l, u⟩ := I; have lu : l≤u := ok (l, u) (by simp)
      obtain ⟨greedy, lower⟩ := ih (fun I h => ok I (List.mem_cons_of_mem _ h))
      have due := proj (state L).1 l u l le_rfl lu
      refine ⟨history.settle greedy due.1 due.2.1, ?_⟩; intro z c bill
      cases bill with
      | @settle _ x c _ _ _ prev a b =>
        have lb := lower _ _ prev; have add := (proj (state L).1 l u z a b).2.2
        have triangle := abs_sub_le z x (state L).1
        rw [step]; dsimp [applyDate]; linarith only [lb, add, triangle]
  refine ⟨online, ?_⟩; intro L l u ok lu z hz v
  have earlier := (online L ok).1
  have valid : ∀ I ∈ (l, u)::L, I.1≤I.2 := by
    intro I mem; rcases List.mem_cons.mp mem with eq|old
    · exact eq ▸ lu
    · exact ok I old
  have add := (proj (state L).1 l u z hz.1 hz.2).2.2
  refine ⟨?_, fun c h => (online _ valid).2 z c h⟩
  have attainable := history.settle earlier hz.1 hz.2
  have cost : v.2+|z - v.1|=(state L).2+|z - (state L).1| := by
    change (state L).2+|max l (min (state L).1 u) - (state L).1|+|z - max l (min (state L).1 u)|=_
    rw [add]; ring
  change history s ((l, u)::L) z (v.2+|z - v.1|); rw [cost]; exact attainable

end MathlibExt.GameTheory.ParticipationTransferAdjustment
