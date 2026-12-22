/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VickreyWinner
public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic

/-!
# A continuous descending clock and a sealed first price

Until the first acceptance, the only public observation is the descending price path and that
no sale has occurred. A plan specifies its response to price histories, not a numeric bid.
We restrict the strategic comparison to plans with an attained first acceptance on the path
where nobody else stops. The shared opening cap bounds the sealed bids too. Fixed values need
no beliefs about any other bidder. Ties in both games go to the smallest bidder index.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, pp. 233–234 (first price and utility), and Exercise 14.4, p. 264 (descending clock and equilibrium correspondence question). The bounded continuous history model, attainment hypothesis, tie rule and equilibrium results in this setting are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.DescendingClock

open Set Function PotentialGame

/-- **Prices visited by a bounded descending clock.**
For opening price $H$ the clock visits the real interval $[0,H]$ from top to bottom. The same
interval is available as sealed bids, including a bid of zero; there is no pass action.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (continuous descending clock). The common finite cap and endpoint conventions used here are additional assumptions; the correspondence under them is proved here. -/
abbrev Price (H : ℝ) := Set.Icc (0 : ℝ) H

variable {H : ℝ} {n : ℕ}

/-- **No-sale histories on the linear clock.**
With nonnegative opening price $H$ and elapsed time $t$ between zero and $H$, the clock shows
$H-t$. The prices observed through that instant are exactly $[H-t,H]$; their order is fixed
by the strictly descending schedule. A live history contains no previous acceptance or signal.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (clock lowered continuously). The linear parametrization, continuity and history description are proved here. -/
theorem clock_history (H : ℝ) : Continuous (fun s : ℝ => H - s) ∧
    StrictAnti (fun s : ℝ => H - s) ∧ ∀ t : Price H,
      (fun s : ℝ => H - s) '' Icc 0 (t : ℝ) = Icc (H - t) H := by
  refine ⟨by fun_prop, fun _ _ h => by dsimp; linarith, fun t => ?_⟩
  ext x; constructor
  · rintro ⟨s, ⟨hs, ht⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨hx, hy⟩; exact ⟨H - x, ⟨by linarith, by linarith⟩, by ring⟩

/-- **Admissible clock plan with an attained first acceptance.**
A pure plan specifies a set of price histories on which its bidder calls. On a still-live
clock at $p$, the observed history is $[p,H]$. Require the prices where the plan calls to have
a greatest member. No downward closure is required: responses after the first call need not
follow a threshold pattern, and arbitrary responses off the live path do not affect play.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (first acceptance). The history strategy space with mandatory attained stopping is specified here and its reduction is proved here. -/
abbrev Plan (H : ℝ) :=
  {R : Set (Set ℝ) // ∃ p : Price H, IsGreatest {q : Price H | Icc (q : ℝ) H ∈ R} p}

/-- **Effective sealed bid of a clock plan.**
For an admissible plan on $[0,H]$, its effective bid is the highest price at which its bidder
would accept with no earlier sale. This depends on the bidder's own plan alone.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (clock/first-price comparison question). The reduction via an attained maximum of live calls is defined here and its correspondence with clock play is proved here. -/
noncomputable def bid (s : Plan H) : Price H := s.property.choose

private lemma greatest (s : Plan H) : IsGreatest {q : Price H | Icc (q : ℝ) H ∈ s.val} (bid s) :=
  s.property.choose_spec

/-- **Clock strategy implementing any sealed bid.**
For a bid $x$ in the price interval, call if the observed history includes $x$. This calls
first at $x$ and also specifies responses at all lower prices if such a history is queried.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (map first-price strategies to the clock). This history-based implementation and its exact effective bid are proved here. -/
def threshold (x : Price H) : Plan H :=
  ⟨{h | (x : ℝ) ∈ h}, x, ⟨le_rfl, x.property.2⟩, fun _ h => h.1⟩

private lemma section_bid (x : Price H) : bid (threshold x) = x :=
  le_antisymm (greatest (threshold x)).1.1 ((greatest (threshold x)).2 ⟨le_rfl, x.property.2⟩)

/-- **First live acceptance and deterministic simultaneous calls.**
For a finite population of labelled bidders with raw response rules on price histories, bidder
$i$ clears at price $p$ if it calls there, nobody calls at any higher visited price, and no
smaller index calls at $p$. This definition checks actual calls, not suprema or sealed bids.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (first caller gets the item at the displayed price). The least-index simultaneous-call rule and its consequences are proved here. -/
def Clears (R : Fin n → Set (Set ℝ)) (i : Fin n) (p : Price H) : Prop :=
  Icc (p : ℝ) H ∈ R i ∧ (∀ (j : Fin n) (q : Price H), p < q → Icc (q : ℝ) H ∉ R j) ∧
    ∀ j < i, Icc (p : ℝ) H ∉ R j

/-- **Execution of the descending clock.**
The outcome records the first accepting bidder and its charge (all other charges are zero).
When raw histories have no first event the result is absent; this includes both no calls and
unattained first contact. Only admissible plans are used in the equilibrium comparison.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (clock allocation and price). The partial outcome for unrestricted histories and the agreement for admissible plans are proved here. -/
noncomputable def run (H : ℝ) (R : Fin n → Set (Set ℝ)) : Option (Fin n × Price H) := by
  classical
  exact if h : ∃ z : Fin n × Price H, Clears R z.1 z.2 then some h.choose else none

/-- **The clock execution certificate determines both winner and charge.**
With a finite labelled population and arbitrary live-history responses, the clock returns
bidder $i$ at price $p$ exactly when that bidder accepts at $p$, nobody calls above $p$, and
no earlier-priority bidder accepts at $p$. This characterizes the result even if some
individual rules lack a greatest call price but a joint first event exists.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (first acceptance wins at the calling price). Uniqueness and this certificate for the explicit priority convention are proved here. -/
theorem run_eq_some (R : Fin n → Set (Set ℝ)) (i : Fin n) (p : Price H) :
    run H R = some (i, p) ↔ Clears R i p := by
  classical
  have unique {a b : Fin n × Price H} (ha : Clears R a.1 a.2) (hb : Clears R b.1 b.2) : a = b := by
    obtain ⟨i, p⟩ := a; obtain ⟨j, q⟩ := b
    have eq : p = q := le_antisymm (le_of_not_gt fun h => hb.2.1 i p h ha.1)
      (le_of_not_gt fun h => ha.2.1 j q h hb.1)
    subst q; have who : i = j := le_antisymm (le_of_not_gt fun h => ha.2.2 j h hb.1)
      (le_of_not_gt fun h => hb.2.2 i h ha.1)
    rw [who]
  unfold run; split_ifs with existsPair
  · rw [Option.some.injEq]; constructor
    · intro h; have cert := existsPair.choose_spec; rw [h] at cert; exact cert
    · intro h; exact unique existsPair.choose_spec h
  · constructor
    · simp
    · intro h; exact (existsPair ⟨(i, p), h⟩).elim

/-- **A first event exists exactly when the combined call prices have a greatest member.**
For finitely many raw history plans, the descending clock returns a sale iff the union of all
live call prices attains its maximum. No individual attainment assumption is needed in this
criterion. An empty union has no first call, and a nonempty union may fail to have one too.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (first acceptance). The existence criterion for unrestricted responses under a bounded continuously descending clock is proved here. -/
theorem first_event_iff (R : Fin n → Set (Set ℝ)) : run H R ≠ none ↔
    ∃ p : Price H, IsGreatest {q : Price H | ∃ i, Icc (q : ℝ) H ∈ R i} p := by
  classical
  have exists_event : (∃ z : Fin n × Price H, Clears R z.1 z.2) ↔
      ∃ p : Price H, IsGreatest {q : Price H | ∃ i, Icc (q : ℝ) H ∈ R i} p := by
    constructor
    · rintro ⟨⟨i, p⟩, call, first, _⟩
      exact ⟨p, ⟨i, call⟩, fun q ⟨j, h⟩ => le_of_not_gt (fun lt => first j q lt h)⟩
    · rintro ⟨p, ⟨j, call⟩, maxp⟩
      let S := Finset.univ.filter (fun i => Icc (p : ℝ) H ∈ R i)
      have hn : S.Nonempty := ⟨j, by simp [S, call]⟩
      have hmem := Finset.min'_mem S hn
      refine ⟨(S.min' hn, p), (Finset.mem_filter.mp hmem).2, ?_, ?_⟩
      · intro i q lt a; exact lt.not_ge (maxp ⟨i, a⟩)
      · intro i lt a; have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, a⟩
        exact lt.not_ge (Finset.min'_le S i hi)
  rw [← exists_event]; unfold run; split_ifs <;> simp_all

/-- **Calling strictly below the opening price has no first stopping time.**
For a positive cap, let one bidder accept exactly on histories containing a price strictly
below the cap. The live call prices are nonempty and their supremum is the opening price,
but that price is not accepted. There is no greatest call price, hence no clock sale. For
comparison, an empty response rule also has no sale, for a different reason.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (continuous clock). The nonattainment example and the contrast with abstaining are proved here; neither is an admissible compulsory bid. -/
theorem unattained (hH : 0 < H) : let R := {h : Set ℝ | ∃ z ∈ h, z < H}
    let calls := {p : Price H | Icc (p : ℝ) H ∈ R}
    calls.Nonempty ∧ IsLUB calls (⟨H, hH.le, le_rfl⟩ : Price H) ∧
      (¬ ∃ p, IsGreatest calls p) ∧ run H (fun _ : Fin 1 => R) = none ∧
      run H (fun _ : Fin 1 => ∅) = none := by
  intro R calls
  have mem (p : Price H) : p ∈ calls ↔ (p : ℝ) < H :=
    ⟨fun ⟨z, hz, lt⟩ => hz.1.trans_lt lt, fun lt => ⟨p, ⟨le_rfl, p.property.2⟩, lt⟩⟩
  have larger {p : Price H} (h : (p : ℝ) < H) : ∃ q ∈ calls, p < q := by
    let q : Price H := ⟨(p + H) / 2, by constructor <;> linarith [p.property.1]⟩
    refine ⟨q, (mem q).mpr ?_, ?_⟩
    · change ((p : ℝ) + H) / 2 < H; linarith
    · change (p : ℝ) < (p + H) / 2; linarith
  have no : ¬ ∃ p, IsGreatest calls p := by
    rintro ⟨p, hp, hi⟩; obtain ⟨q, hq, lt⟩ := larger ((mem p).mp hp); exact lt.not_ge (hi hq)
  refine ⟨⟨⟨0, le_rfl, hH.le⟩, (mem _).mpr hH⟩, ⟨fun p _ => p.property.2, ?_⟩, no, ?_, ?_⟩
  · intro p hp; by_contra! smaller
    obtain ⟨q, hq, lt⟩ := larger (show (p : ℝ) < H from smaller); exact lt.not_ge (hp hq)
  · by_contra h; obtain ⟨p, hp⟩ := (first_event_iff _).mp h
    exact no ⟨p, by simpa only [exists_const] using hp⟩
  · by_contra h; obtain ⟨p, ⟨j, hj⟩, _⟩ := (first_event_iff _).mp h; exact hj

/-- **Sealed first-price outcome.**
With at least one bidder, allocate to the least index among the greatest submitted bids and
charge that bidder its own bid; everyone else pays zero. Reports lie in the same closed price
interval traversed by the clock. No second-highest bid enters the price.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1, p. 233 (first-price rule), and Exercise 14.4, p. 264. The bounded bid space and common tie-breaking convention are chosen here and the resulting equality is proved here. -/
noncomputable def sealed [Nonempty (Fin n)] (b : Fin n → Price H) : Fin n × Price H :=
  let w := vickreyWinner (fun i => (b i : ℝ)); (w, b w)

private lemma event [Nonempty (Fin n)] (s : Fin n → Plan H) (i : Fin n) (p : Price H) :
    Clears (fun j => (s j).val) i p ↔ (i, p) = sealed (fun j => bid (s j)) := by
  let b := fun j => bid (s j)
  let w := vickreyWinner (fun j => (b j : ℝ))
  change _ ↔ (i, p) = (w, b w)
  constructor
  · rintro ⟨call, first, prior⟩
    have le (j) : b j ≤ p := le_of_not_gt fun h => first j _ h (greatest (s j)).1
    have eq : b i = p := le_antisymm (le i) ((greatest (s i)).2 call)
    have win : w = i := by
      apply (vickreyWinner_eq_iff _ _).mpr; constructor
      · intro j; exact eq ▸ le j
      · intro j hj; change b j < b i; rw [eq]; apply lt_of_le_of_ne (le j); intro e
        exact prior j hj (e ▸ (greatest (s j)).1)
    rw [win, eq]
  · rintro e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hw := (vickreyWinner_eq_iff (fun j => (b j : ℝ)) w).mp rfl
    refine ⟨(greatest (s w)).1, ?_, ?_⟩
    · intro j q h call; exact h.not_ge (((greatest (s j)).2 call).trans (hw.1 j))
    · intro j hj call; exact (hw.2 j hj).not_ge ((greatest (s j)).2 call)

/-- **Same winner and first-price payments, on the profile and after every deviation.**
On the bounded continuous clock with an attained first call for each bidder in a finite
nonempty population, replacing each plan by its effective bid preserves the winner and charge.
Changing one entire history plan has the same effect as changing that bid and leaving rivals
fixed. Conversely every sealed replacement is implemented by its threshold clock plan.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (allocation and payments in the equilibrium mapping). The all-profile and unilateral-deviation identities for attained history plans with common tie priority are proved here. -/
theorem outcome_equivalence [Nonempty (Fin n)] (s : Fin n → Plan H) :
    run H (fun j => (s j).val) = some (sealed (bid ∘ s)) ∧ (∀ (i : Fin n) (a : Plan H),
      run H (fun j => (update s i a j).val) = some (sealed (update (bid ∘ s) i (bid a)))) ∧
      ∀ x : Price H, bid (threshold x) = x := by
  have base (t : Fin n → Plan H) : run H (fun j => (t j).val) = some (sealed (bid ∘ t)) := by
    classical
    let z := sealed (bid ∘ t)
    have hz : ∃ y : Fin n × Price H, Clears (fun j => (t j).val) y.1 y.2 :=
      ⟨z, (event t z.1 z.2).mpr rfl⟩
    rw [run, dite_eq_left hz]; exact congrArg some ((event t _ _).mp hz.choose_spec)
  refine ⟨base s, fun i a => ?_, section_bid⟩
  rw [base]; congr 2; funext j; by_cases e : j = i <;> simp [Function.comp, e]

/-- **Fixed-value utility for the winning bidder and zero for every loser.**
When the sale specifies a bidder and price, the winner receives its fixed value less that
price. Every other bidder receives zero. The no-event convention returns zero, but is never
needed on a nonempty admissible profile.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §14.1.1, p. 234 (winner and loser utilities). The outcome-based evaluation and correspondence under deviations are proved here. -/
noncomputable def utility (v : Fin n → ℝ) (i : Fin n) (o : Option (Fin n × Price H)) : ℝ :=
  match o with
  | none => 0
  | some (j, p) => if i = j then v i - p else 0

private lemma nash_pullback {A B : Type*} (g : A → B) (onto : Surjective g)
    (u : Fin n → (Fin n → A) → ℝ) (v : Fin n → (Fin n → B) → ℝ)
    (eq : ∀ i a, u i a = v i (g ∘ a)) (a : Fin n → A) :
    IsPureNash (fun i t => -u i t) a ↔ IsPureNash (fun i t => -v i t) (g ∘ a) := by
  have rep (i : Fin n) (x : A) : g ∘ update a i x = update (g ∘ a) i (g x) := by
    funext j; by_cases e : j = i <;> simp [Function.comp, e]
  constructor
  · intro h i y; obtain ⟨x, rfl⟩ := onto y; simpa [eq, rep] using h i x
  · intro h i x; simpa [eq, rep] using h i (g x)

/-- **Pure Nash equilibria correspond for the clock and the first-price auction.**
For fixed values and at least one bidder, a profile of admissible history plans is Nash iff
its effective sealed bids are Nash on the common bounded price interval. In particular each
sealed equilibrium is implemented by threshold plans with exactly the same allocation and
payments. The reduction need not be one-to-one on plans.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (sealed equilibrium to clock equilibrium). The converse and the profilewise equivalence for fixed values and attained stopping plans are proved here. -/
theorem pure_equilibria [Nonempty (Fin n)] (v : Fin n → ℝ) (s : Fin n → Plan H) :
    IsPureNash (fun i t => -utility v i (run H (fun j => (t j).val))) s ↔
      IsPureNash (fun i t => -utility v i (some (sealed t))) (bid ∘ s) :=
  nash_pullback bid (fun x => ⟨threshold x, section_bid x⟩)
    (fun i t => utility v i (run H (fun j => (t j).val))) (fun i t => utility v i (some (sealed t)))
    (fun i t => congrArg (utility v i) (outcome_equivalence t).1) s

/-- **Lifting sealed equilibria, without identifying distinct clock plans.**
For fixed bidder values, the threshold lift of any bounded first-price bid profile has the
same outcome and is a pure clock equilibrium exactly when the sealed profile is an equilibrium.
For a positive opening cap, reduction to an effective bid is not injective: even on genuine
price histories, plans may prescribe different actions below their common first call.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (equilibrium lifting question). The explicit section, its converse for fixed values, and the failure of injectivity are proved here. -/
theorem sealed_lift [Nonempty (Fin n)] (v : Fin n → ℝ) (b : Fin n → Price H) :
    run H (fun i => (threshold (b i)).val) = some (sealed b) ∧
    (IsPureNash (fun i t => -utility v i (run H (fun j => (t j).val))) (threshold ∘ b) ↔
      IsPureNash (fun i t => -utility v i (some (sealed t))) b) ∧
    (0 < H → ¬Injective (bid (H := H))) := by
  have e : bid ∘ (threshold ∘ b) = b := funext (fun i => section_bid (b i))
  refine ⟨?_, ?_, ?_⟩
  · have runEq := (outcome_equivalence (threshold ∘ b)).1
    rw [e] at runEq; exact runEq
  · rw [pure_equilibria, e]
  · intro pos inj
    let cap : Price H := ⟨H, pos.le, le_rfl⟩
    let once : Plan H := ⟨{h | h = {H}}, cap, by simp [cap], fun p _ => p.property.2⟩
    have z : bid once = cap := (greatest once).unique ⟨by simp [once, cap], fun p _ => p.property.2⟩
    have same := inj (z.trans (section_bid cap).symm)
    have calls : Icc 0 H ∈ (threshold cap).val := ⟨pos.le, le_rfl⟩
    rw [← same] at calls; change Icc 0 H = {H} at calls
    have origin : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, pos.le⟩
    rw [calls, mem_singleton_iff] at origin; exact pos.ne origin

open Convexity

/-- **Independent finite-lottery average on a profile of possibly infinite action sets.**
Each of finitely many players chooses a finitely supported probability law on pure actions.
Average a real statistic by successive independent draws, weighting each draw by its mass.
Empty populations evaluate the statistic at the empty profile. Distinct plans can have the
same effective bid, in which case their masses add when the lottery is mapped to bids.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264, asks for an equilibrium correspondence. This independent finite-support averaging formulation and its use in the clock correspondence are proved here. -/
noncomputable def lotteryMean {A : Type*} : {m : ℕ} → (Fin m → StdSimplex ℝ A) →
    ((Fin m → A) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | m + 1, μ, f => (μ 0).weights.sum (fun a w => w * lotteryMean (fun j : Fin m => μ j.succ)
      (fun t => f (Fin.cons a t)))

private lemma mean_map {A B : Type*} (g : A → B) (μ : Fin n → StdSimplex ℝ A)
    (f : (Fin n → A) → ℝ) (h : (Fin n → B) → ℝ) (eq : ∀ a, f a = h (g ∘ a)) :
    lotteryMean μ f = lotteryMean (StdSimplex.map g ∘ μ) h := by
  induction n with
  | zero =>
    rw [lotteryMean, lotteryMean, eq]; congr 1; exact funext (fun i => i.elim0)
  | succ n ih =>
    rw [lotteryMean, lotteryMean]; dsimp only [Function.comp_apply]
    rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
      (fun _ _ _ => add_mul ..)]
    apply Finsupp.sum_congr; intro a _; congr 1
    apply ih; intro t; rw [eq]; congr 1; funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp

/-- **Outcome laws and mixed equilibria for independently randomized stopping plans.**
There is at least one bidder, and all values are fixed. Each bidder may draw an admissible history
plan from any finite-support lottery, independently of its rivals. Mapping each lottery to
effective bids preserves the expectation of every real statistic of the winner and price (hence
the distribution of outcomes). A profile is Nash against all such unilateral lottery changes iff
the mapped bids are mixed Nash. Every sealed lottery is realizable by random threshold plans. No
assertion about atomless mixing or extra information during play is needed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 14.4, p. 264 (allocation, price and equilibrium mapping question). The finite-support independent mixed equivalence and outcome-law statement under the attained-stop convention are proved here. -/
theorem mixed_equilibria [Nonempty (Fin n)] (v : Fin n → ℝ) (μ : Fin n → StdSimplex ℝ (Plan H)) :
    (∀ F : Option (Fin n × Price H) → ℝ,
      lotteryMean μ (fun t => F (run H (fun j => (t j).val))) =
        lotteryMean (StdSimplex.map bid ∘ μ) (fun b => F (some (sealed b)))) ∧
    (IsPureNash (fun i ν => -lotteryMean ν (fun t => utility v i (run H (fun j => (t j).val)))) μ ↔
      IsPureNash (fun i ν => -lotteryMean ν (fun b => utility v i (some (sealed b))))
        (StdSimplex.map bid ∘ μ)) ∧
    ∀ μb : StdSimplex ℝ (Price H), StdSimplex.map bid (StdSimplex.map threshold μb) = μb := by
  have factor (ν : Fin n → StdSimplex ℝ (Plan H)) (F : Option (Fin n × Price H) → ℝ) :
      lotteryMean ν (fun t => F (run H (fun j => (t j).val))) =
        lotteryMean (StdSimplex.map bid ∘ ν) (fun b => F (some (sealed b))) :=
    mean_map bid ν _ _ (fun t => congrArg F (outcome_equivalence t).1)
  have sec (b : StdSimplex ℝ (Price H)) : StdSimplex.map bid (StdSimplex.map threshold b) = b := by
    have e : (fun x : Price H => bid (threshold x)) = id := funext section_bid
    rw [StdSimplex.map_map, e, StdSimplex.map_id]
  refine ⟨factor μ, ?_, sec⟩
  exact nash_pullback (StdSimplex.map bid) (fun b => ⟨StdSimplex.map threshold b, sec b⟩)
    (fun i ν => lotteryMean ν (fun t => utility v i (run H (fun j => (t j).val))))
    (fun i ν => lotteryMean ν (fun b => utility v i (some (sealed b))))
    (fun i ν => factor ν (utility v i)) μ

end MathlibExt.GameTheory.MechanismDesign.DescendingClock
