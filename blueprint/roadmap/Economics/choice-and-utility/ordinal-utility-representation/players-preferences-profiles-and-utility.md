# EconCS foundations: players, preferences, profiles and utility

Two people share two goods. Person 0 would rather keep the allocation in which each holds the good with their own index; person 1 would rather swap. Both rankings are rational. Ask which allocation is *better for society*, and a new ingredient appears: an exchange rate between the two people's utilities. This fourteen-week undergraduate course builds that conclusion from first principles. Weeks 1–4 treat one person's rankings, weeks 5–10 rankings of lotteries, and weeks 11–14 several people whose actions jointly determine one outcome. Every week states an objective and the Lean declarations it relies on, teaches the idea, poses graduated exercises with worked numerical solutions, and names claims that sound right but are false.

**Before starting.** You need sets and functions, finite sums, inequalities, and the definition of a concave function. No calculus is required. To follow the Lean side you should be able to read a statement, not necessarily prove it.

**Sources.** The sequence follows MIT 14.12 (Fall 2012), [Chapter 2, §§2.1–2.2, Theorem 2.1](https://ocw.mit.edu/courses/14-12-economic-applications-of-game-theory-fall-2025/mit14_12f12_chapter2_f12.pdf), followed by its Chapter 3 representation of games; that course gives the order of topics, not every proof. Choice theory follows J. Levin and P. Milgrom, [*Introduction to Choice Theory*](https://web.stanford.edu/~jdlevin/Econ%20202/Choice%20Theory.pdf) (September 2004), §2, Definitions 1–2 and Proposition 1, and §4, Definition 5 and Proposition 3. Choice under risk follows D. Oyama, “5. Choice under Uncertainty,” [*Microeconomics I*, 2025 course page](https://www.oyama.e.u-tokyo.ac.jp/advMicro25/) (lecture dated May 22, 2025), Definitions 5.1–5.3, Propositions 5.1–5.2 and slides 15–17. Strategic games follow M. J. Osborne and A. Rubinstein, [*A Course in Game Theory*](https://www.economics.utoronto.ca/osborne/cgt/TOC.HTM) (MIT Press, 1994), §1.4, §2.1 Definition 11.1, and the best-response formulation after Definition 14.1 in §2.2. Their extensive games with perfect information (§6.1), repeated games (§§8.1–8.3) and coalitional games with transferable payoff (§13.1) are **different models**, mentioned only for orientation.

**Reading the Lean references.** Each week links to a solution or proof. Numerical calculations explain why its hypotheses matter. To reproduce the checked examples from the repository, run `lake build` followed by the module name (use dots in place of slashes and omit `.lean`). Abbreviations: `P.` is `MathlibExt.Economics.Preference`, `E.` is `MathlibExt.Economics.ExpectedUtility`, `Rk.` is `MathlibExt.Economics.Risk`, and `G.` is `MathlibExt.GameTheory.StrategicGame`. A lottery is a point of `Convexity.StdSimplex ℝ X`; a profile is a dependent function `(i : ι) → S i`.

**Orientation of the order.** `P.R x y` reads "x is at least as good as y", and `u` represents `P` when `P.R x y ↔ u y ≤ u x`. The public [EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/7cf3a05abbad108bdda61e018444aa58995e47cc) library (Lean 4.30; [build of that commit](https://github.com/gametheoryinlean/EconCSLib/actions/runs/43709728051/job/132798459114)) is useful background, but it is a separate project on a separate toolchain and nothing here imports it. Its `RepresentsPreference` asks for `a ≤ b ↔ u a ≤ u b`, so the equivalence in that API preserves its ambient order. To encode Atlas’s preferred-to relation with ordinary increasing real utility, use `b ≤ a` for `P.R a b` rather than copying the argument order.

[Course map in Atlas](README.md) · [Existing preference and choice articles](../preference-relations-and-choice/README.md) · [Expected-utility articles](../von-neumann-morgenstern-expected-utility-theorem/README.md)

**The running example.** People and goods are both `Fin 2`. An allocation is a map from goods to owners, `Fin 2 → Fin 2`. Person 0 values goods 0 and 1 at 3 and 1; person 1 values them at 2 and 1. Each person's utility is the total value of the goods they own. The four allocations are:

| allocation | good 0 to | good 1 to | person 0 | person 1 |
|---|---|---|---|---|
| keep | 0 | 1 | 3 | 1 |
| swap | 1 | 0 | 1 | 2 |
| all to 0 | 0 | 0 | 4 | 0 |
| all to 1 | 1 | 1 | 0 | 3 |

In the **claim game**, each person names one good. If the claims differ, each receives the good they claimed; if both name the same good, both goods go to person 0. Weeks 1, 11, 12 and 13 use exactly these two preferences. The ties of weeks 2–4 come from a separate prize example.

## Week 1. Players, actions, outcomes, menus and preference profiles

**Objective.** Keep apart who decides (a player), what a player can do (an action), what happens (an outcome), what is available (a menu) and how each player ranks outcomes (a preference). A preference profile assigns one preference on the same outcome type to every player.

**Prerequisites.** None. Atlas: [`Preference`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/Basic.lean) with field `Preference.R` and axioms `complete` and `trans` (Levin–Milgrom Definitions 1–2), and `P.choice`. Atlas: `P.ofUtility`, the preference ranked by a utility, in [OutcomeChoice](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean).

**Checked solution.** [`OutcomeChoice.Example.choice_oneEach`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L170), [`OutcomeChoice.Example.claimOutcome`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L99).

**Lesson.** A preference is a complete and transitive relation; reflexivity follows from completeness applied to a pair x, x, and antisymmetry is not required. Both people rank the same four allocations, and they disagree. Osborne and Rubinstein's Definition 11.1 gives each player their own action set, which the dependent type `(i : ι) → S i` allows to differ. In the claim game an action is a *good named*; an outcome is an *allocation*, and which allocation occurs depends on both actions. Feasibility is a further, separate restriction: if every person must receive exactly one good, only keep and swap are feasible.

**Exercises.**

1. *(Compute.)* Compare keep with swap for each person.
2. *(Compute.)* Tabulate the claim game's outcome map.
3. *(General.)* Show every `Preference` is reflexive.
4. *(Boundary.)* Find each person's best allocation overall and their choice from the one-each menu.

**Worked solutions.** (1) Person 0 strictly prefers keep, since 3 > 1; person 1 strictly prefers swap, since 2 > 1. Two rational people rank the same two outcomes oppositely. (2) Claims (0, 1) give keep, (1, 0) give swap, and (0, 0) and (1, 1) both give all to 0. (3) `complete x x` gives `R x x ∨ R x x`. (4) Person 0's overall best is all to 0 (value 4) and person 1's is all to 1 (value 3); both are **infeasible** under one-each. From the menu consisting of keep and swap, person 0 chooses keep and person 1 chooses swap; Atlas records this as `OutcomeChoice.Example.choice_oneEach`. A best alternative off the menu says nothing about choice from the menu.

**False stronger claims.** *"Every player has the same action set."* Definition 11.1 does not require it. *"An action is an outcome."* Naming good 0 yields keep or all to 0 depending on the other person. *"Disagreement means someone is irrational."* Both rankings are complete and transitive.

## Week 2. Strict preference and indifference

**Objective.** Derive strict preference and indifference from weak preference and read both off a representation, without assuming distinct alternatives differ in value.

**Prerequisites.** Week 1. Atlas: `P.StrictPref`, `P.Indiff`, [`P.strictPref_iff_not_reverse`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/StrictPref.lean), and in [FiniteRepresentability](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/FiniteRepresentability.lean) the results `P.Represents.strictPref_iff_lt` and `P.Represents.indiff_iff_eq`.

**Checked solution.** [`Preference.Represents.indiff_iff_eq`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/FiniteRepresentability.lean#L52), [`cycle_strict`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/FiniteRepresentability.lean#L28).

**Lesson.** Strict preference is a weak comparison whose reverse fails; indifference is both weak comparisons. With completeness, the failure of the reverse is enough (`strictPref_iff_not_reverse`). Under a representation u, the two notions become arithmetic:

$$
x \succ y \iff u(y) < u(x), \qquad x \sim y \iff u(x) = u(y).
$$

Equal values do not mean equal alternatives. In the prize example of `DomainsTest.Economics.Preference.FiniteRepresentability`, three prizes have scores 2, 2 and 5: prizes 0 and 1 are distinct yet indifferent, and prize 2 is strictly preferred to both.

**Exercises.**

1. *(Compute.)* List person 0's strict comparisons among the four allocations, and the ties in the 2, 2, 5 prize example.
2. *(General.)* Prove the indifference equivalence from the definition of a representation.
3. *(Boundary.)* On prizes 0, 1, 2, let the relation hold on every pair (x, x) and on (0, 1), (1, 2) and (2, 0), and nowhere else. Check completeness and transitivity.

**Worked solutions.** (1) Person 0's values are 4, 3, 1, 0 for all to 0, keep, swap and all to 1, giving a strict chain with no ties. In the prize example, prizes 0 and 1 tie at 2 and prize 2 (score 5) beats both. (2) Indifference is the pair of inequalities u(y) ≤ u(x) and u(x) ≤ u(y), which together say u(x) = u(y). The antisymmetry used belongs to the real numbers, not to the preference. (3) Each unordered pair is related in at least one direction, so the relation is complete. It relates 0 to 1 and 1 to 2 but not 0 to 2, so it is not transitive. Atlas defines this relation as `cycle` and records completeness and the three strict comparisons as `cycle_complete` and `cycle_strict`.

**False stronger claims.** *"Indifferent alternatives are equal."* Prizes 0 and 1 above are a counterexample. *"A utility of 3 against 1 means three times as good."* Week 4 shows only the order of values matters for choice. *"Completeness implies transitivity."* The cycle is a counterexample.

## Week 3. Ranking a finite weak order by counting

**Objective.** On a finite set, a relation has a real-valued representation **if and only if** it is complete and transitive (Levin–Milgrom Proposition 3 with MIT 14.12 Theorem 2.1). Construct a representation by counting, and show that the cycle has none.

**Prerequisites.** Week 2. Atlas: [`P.exists_represents`, `P.lowerContourCount`, `P.represents_lowerContourCount`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/UtilityRepresentation.lean); `MathlibExt.Economics.PreferenceRelation.exists_utility_iff` in [FiniteRepresentability](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/FiniteRepresentability.lean); and `DomainsTest.Economics.Preference.FiniteRepresentability.cycle_not_representable`.

**Checked solution.** [`tiePref_counts`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/UtilityRepresentation.lean#L55), [`cycle_not_representable`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/FiniteRepresentability.lean#L34).

**Lesson.** The statement starts from a raw relation, so that a cycle is a legitimate input. Necessity holds on any set: comparing real numbers is complete and transitive. Sufficiency counts weak lower contours. The weak lower contour of x is the set of all y with x at least as good as y; it contains x and every alternative tied with x. Transitivity makes contours shrink as one moves down the order, and completeness makes the shrinking strict when a comparison fails, so the size of the contour represents the relation.

**Exercises.**

1. *(Compute.)* On three alternatives x, y, z with x ∼ y ≻ z, compute the lower-contour counts.
2. *(General.)* Derive the "if and only if" from `exists_represents`.
3. *(Boundary.)* Show by hand that no u represents the cycle of week 2.

**Worked solutions.** (1) The contours of x and y contain all three alternatives, and the contour of z contains only z, so the counts are 3, 3, 1. The existing Atlas tests in `DomainsTest.Economics.Preference.UtilityRepresentation` reproduce these counts. Only the order of the counts matters, not the gap from 1 to 3. (2) Necessity: compare values. Sufficiency: package the relation with its two proofs as a `Preference` and take counts, which is how `exists_utility_iff` is proved. (3) A representation would make each strict comparison a strict inequality:

$$
u(1) < u(0), \qquad u(2) < u(1), \qquad u(0) < u(2),
$$

which chain to u(0) < u(0). The Atlas proof of `cycle_not_representable` takes the other route: a representation would make the relation transitive, and the cycle does not relate 0 to 2.

**False stronger claims.** *"Every complete transitive relation on any set has a real representation."* The lexicographic order on the plane does not; that example is outside this course. *"The count is the utility."* Any strictly increasing relabeling also represents the order (week 4). *"Removing ties makes any complete relation representable."* The cycle has no ties.

## Week 4. Choosing from menus

**Objective.** Choice from a menu B is the set of x in B at least as good as every element of B. It is nonempty on finite nonempty menus (Levin–Milgrom Proposition 1(1)), it is utility maximization under any representation (§4), and it is unchanged by strictly increasing rescaling.

**Prerequisites.** Weeks 2–3. Atlas: [`P.choice_nonempty`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/Basic.lean); [`MathlibExt.Economics.utilityChoice`, `P.Represents.choice_eq_utilityChoice`, `P.Represents.comp_strictMono`, `MathlibExt.Economics.utilityChoice_comp_strictMono`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OrdinalInvariance.lean); [`P.Represents.exists_rangeOrderIso`, `P.Represents.comp_rangeFactorization`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/AttainedRange.lean); [`P.choice_inter_subset_choice`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/ContractionConsistency.lean); [`P.MenuDependentChoice.not_rationalizable`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/MenuDependentChoice.lean); and `DomainsTest.Economics.Preference.FiniteRepresentability.two_equal_feasible_maxima`.

**Checked solution.** [`two_equal_feasible_maxima`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/FiniteRepresentability.lean#L46), [`utilityChoice_const_tieUtility`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OrdinalInvariance.lean#L71).

**Lesson.** Existence uses only finiteness, nonemptiness, completeness and transitivity; no utility is needed. Under a representation, the choice set and the set of utility maximizers are the same set. A strictly increasing map of utilities preserves and reflects every comparison, so it preserves choice. Conversely, any two representations differ by an order isomorphism of their **attained values** (`exists_rangeOrderIso`), and a map strictly increasing on those values still gives a representation (`comp_rangeFactorization`). Maximizing a preference also passes a consistency test: an alternative best in a large menu is best in every smaller menu containing it. `menuChoice` fails that test, so no preference rationalizes it.

**Exercises.**

1. *(Compute.)* With scores 2, 2, 5 on prizes 0, 1, 2, find the choice from the menu of prizes 0 and 1, and from the empty menu.
2. *(General.)* Show that choice equals the maximizers of f ∘ u for every strictly increasing f.
3. *(Boundary.)* Replace the utility by a constant and recompute choice from the menu of all three prizes. Then find an infinite menu with no best element.

**Worked solutions.** (1) The best prize 2 is not on the menu; prizes 0 and 1 tie, so the choice is both of them (`two_equal_feasible_maxima`). The empty menu has an empty choice set, which is why `choice_nonempty` assumes a nonempty menu. (2) Combine `choice_eq_utilityChoice` with `utilityChoice_comp_strictMono`. (3) A constant utility makes all three prizes maximizers, though only prize 2 is chosen under the original preference: a constant map is weakly but not strictly increasing, and it represents total indifference instead. The existing tests in `DomainsTest.Economics.Preference.OrdinalInvariance` check positive affine and constant transformations. On the natural numbers ranked by size, the whole set has no greatest element, so finiteness is a real hypothesis.

**False stronger claims.** *"Choice is a single alternative."* Ties give larger sets. *"Any nondecreasing rescaling preserves choice."* For a fixed utility, preserving choice on every menu requires strict increase on its attained values. Flattening two distinct attained values creates a tie when those two alternatives are the whole menu. The map’s behavior outside the attained values is irrelevant. *"Every choice rule comes from a preference."* `menuChoice` is a counterexample.

## Week 5. Pure and mixed lotteries

**Objective.** Build lotteries over finitely many prizes, mix them, and compute expected utility.

**Prerequisites.** Weeks 3–4. Mathlib: `Convexity.StdSimplex.single`. Atlas: [`E.mix`, `E.mix_weights`, `E.mix_one`, `E.mix_zero`, `E.expectedUtility`, `E.expectedUtility_single`, `E.expectedUtility_mix`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/VonNeumannMorgenstern.lean).

**Checked solution.** [`quarterBest_weights`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L120), [`quarterBest_square_vs_square_mean`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L139), [`expectedUtility_mix`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/VonNeumannMorgenstern.lean#L136).

**Lesson.** A lottery is a vector of nonnegative weights summing to one; `StdSimplex.single x` is the sure prize x. `mix α _ _ p q` is the pointwise combination of weights, with proofs that α lies in the unit interval. It has the weights of a two-stage lottery but is not a compound object. Expected utility is linear in the mixture:

$$
E_{\alpha p + (1-\alpha) q}[u] = \alpha\, E_p[u] + (1-\alpha)\, E_q[u].
$$

**Exercises.**

1. *(Compute.)* With utilities 0, 1, 2 on prizes 0, 1, 2, let p mix the sure prize 2 with weight 1/4 and the sure prize 0 with weight 3/4. Give its weights and expected utility, and check the endpoints α = 1 and α = 0.
2. *(General.)* Derive `expectedUtility_single`.
3. *(Boundary.)* Let prizes be wealth levels 0, 1, 2 and let the utility of wealth be w² on the whole interval from 0 to 2. Compare the expected utility of p with the utility of its mean wealth.

**Worked solutions.** (1) The weights are 3/4, 0, 1/4 and the expected utility is 1/2; linearity gives (1/4)·2 + (3/4)·0 = 1/2. At α = 1 the mixture is the sure prize 2 (`mix_one`); at α = 0 it is the sure prize 0 (`mix_zero`). (2) Only the term at x is nonzero. (3) The mean wealth is 1/2 and its utility is 1/4, while the expected utility is (1/4)·4 = 1. Here the mean, 1/2, is not a prize, so we also need the utility at 1/2. Defining it at 0, 1/2, 1 and 2 suffices for this example. A convex wealth domain guarantees that the mean stays in the domain for every finite lottery on it.

**False stronger claims.** *"A lottery is worth the utility of its mean."* Exercise 3 is a counterexample. Affine utility on a convex wealth domain gives equality for every finite wealth lottery; for a general utility the two calculations need not agree. *"Mixture weights may be any real numbers."* `mix` needs proofs that 0 ≤ α ≤ 1.

## Week 6. Independence and mixture continuity are different axioms

**Objective.** State independence and mixture continuity (Oyama, Definitions 5.1–5.2), derive both from an expected-utility ranking, and separate them.

**Prerequisites.** Week 5. Atlas: `E.IsPreferenceRelation`, `E.StrictPref`, `E.SatisfiesIndependence` and `E.SatisfiesArchimedean` in [VonNeumannMorgenstern](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/VonNeumannMorgenstern.lean); [`E.Allais.not_satisfiesIndependence_of_allais`, `E.Allais.exists_isPreferenceRelation_allais`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/Allais.lean). Atlas, in [MixtureContinuity](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/MixtureContinuity.lean): the contour sets `E.upperMixtureContour` and `E.lowerMixtureContour` (the weights α for which αp + (1−α)q is at least as good as r, respectively for which r is at least as good), the axiom `E.SatisfiesMixtureContinuity` (both contours are closed for all p, q, r), and `E.satisfiesArchimedean_of_mixtureContinuity`. The tests in the `DomainsTest.Economics.ExpectedUtility.MixtureContinuity` module cover both contour cutoffs of exercise 1, the lexicographic order of exercise 4 and a quadratic ranking.

**Checked solution.** [`upperMixtureContour_cutoff`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/MixtureContinuity.lean#L103), [`lex_not_continuity`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/MixtureContinuity.lean#L327), [`quad_not_independence`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/MixtureContinuity.lean#L393), [`allaisV_values`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L189), [`zero_weight_loses_strict`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/MixtureContinuity.lean#L81).

**Lesson.** Independence says that mixing both sides with a common lottery r at weight α in (0, 1] preserves the comparison. At α = 1 the clause is an identity, because `mix_one` returns the original lotteries. At α = 0 both sides would become r, so the comparison would always hold and could not recover a strict preference; that weight is excluded. Continuity concerns limits along one mixing segment. For a complete ranking, closed contours already give the Archimedean property, without transitivity or independence (`satisfiesArchimedean_of_mixtureContinuity`): if p ≻ q ≻ r, the weights placing the mixture strictly above q form a relatively open subset of [0,1] containing 1, and those placing it strictly below q form a relatively open subset containing 0, so both contain interior weights. The converse, from the Archimedean property back to closed contours, assumes transitivity as well as completeness and independence. Under these hypotheses the two mixture axioms give an expected-utility representation (week 7), and a representation gives closed contours. An expected-utility ranking satisfies both axioms: the expected-utility difference scales by α, and each contour is the preimage of a closed half-line under a continuous map of α.

**Exercises.**

1. *(Compute.)* With utilities 0, 1, 2, let p be the sure prize 2, q the sure prize 0, and r the sure prize 1. Compute both contour sets.
2. *(General.)* Prove independence for an expected-utility ranking.
3. *(Boundary, the zero weight.)* Show the strict comparison between the sure prizes 2 and 0 disappears at α = 0.
4. *(Boundary.)* Rank lotteries lexicographically, first by the weight on prize 0 and then by the weight on prize 1. Show that independence holds and a contour is not closed.
5. *(Boundary.)* Verify the Allais witness numerically.

**Worked solutions.** (1) The mixture has expected utility 2α. The upper contour is the interval from 1/2 to 1 and the lower contour is the interval from 0 to 1/2. Both are closed, and they meet only at α = 1/2, the calibration of the middle prize. (2) The two mixtures differ in expected utility by α(E_p[u] − E_q[u]), which has the sign of E_p[u] − E_q[u] for α > 0. (3) Expected utilities 2 > 0, but both mixtures at α = 0 equal r. (4) Mixing with a common r multiplies the difference of the weight vectors by α > 0, which preserves its lexicographic sign, so independence holds. Mixing the sure prizes 0 and 2 with weight α > 0 on prize 0 beats the sure prize 1, but at α = 0 the sure prize 1 wins on the second criterion. The upper contour is the half-open interval (0, 1], which is not closed. (5) The witness ranks lotteries by V(p) = p₁ + (6/5)p₂ + (1/10)p₁², where p₁ and p₂ are the chances of the 1M and 5M prizes:

$$
V(L_1) = 1.1,\quad V(L_2) = 1.08921,\quad V(L_3) = 0.11121,\quad V(L_4) = 0.12.
$$

So L₁ ≻ L₂ and L₄ ≻ L₃, which `not_satisfiesIndependence_of_allais` rules out under independence. Because V is a polynomial in the weights, its contours are closed.

**False stronger claims.** *"Independence should also hold at weight zero."* Exercise 3. *"Independence implies continuity."* The lexicographic order. *"Continuity implies independence."* The Allais witness. *"Closed contours and the Archimedean property are the same condition."* Closed contours imply it for every complete ranking; the converse here uses a complete and transitive ranking and independence.

## Week 7. The finite-prize expected-utility theorem

**Objective.** For a complete and transitive ranking of **all** lotteries over finitely many prizes, closed-contour continuity and independence hold if and only if some utility on prizes represents the ranking by expected utility (Oyama, Proposition 5.1).

**Prerequisites.** Weeks 5–6. Atlas: `E.IsExpectedUtilityRepresentation` and [`E.exists_isExpectedUtilityRepresentation`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/VonNeumannMorgenstern.lean), which assumes a complete and transitive raw relation on lotteries with independence and the Archimedean property, and no nondegeneracy. Atlas, in [MixtureContinuity](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/MixtureContinuity.lean): `P.exists_isExpectedUtilityRepresentation_iff`, for a `Preference` on `StdSimplex ℝ X`: mixture continuity and independence hold if and only if an expected-utility representation exists. The worked exercises distinguish two calibrating lotteries for the flat ranking in exercise 3.

**Checked solution.** [`middle_calibration`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/MixtureContinuity.lean#L138), [`flat_two_calibrations`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L313), [`calibrations_separate`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L283).

**Lesson.** The representation compares every pair of lotteries, not merely sure prizes: p is at least as good as q exactly when E_p[u] ≥ E_q[u]. If there are no prizes, there are no lotteries and the statement holds vacuously. Otherwise there are a best prize and a worst prize. If they are indifferent, all lotteries are indifferent and a constant utility works. If not, continuity calibrates each lottery against a mixture of best and worst, independence makes the calibration linear in mixtures, and linearity forces the calibration to equal expected utility. The converse is week 6.

**Exercises.**

1. *(Compute.)* Find the calibration of the middle prize for utilities 0, 1, 2, and for utilities 0, 3, 4.
2. *(General.)* Show that the calibration is affine under mixing.
3. *(Boundary.)* Represent the flat ranking, in which every lottery is indifferent to every other, and show its calibration is not unique.

**Worked solutions.** (1) The normalized values are 0, 1/2, 1 and 0, 3/4, 1, so the middle prize is indifferent to the best prize with chance 1/2 in the first case and 3/4 in the second. (2) Normalized expected utility is linear in the mixture. (3) Any constant utility represents the flat ranking, so every weight in the unit interval solves the calibration equation. In particular, weights 0 and 1 give different three-prize lotteries, one sure to pay 0 and the other sure to pay 2, yet both tie with the sure middle prize.

**False stronger claims.** *"The theorem needs at least two prizes."* It needs a strict comparison only to fix the scale, not for existence. *"The representation only ranks sure prizes."* It ranks every lottery. *"A utility representing the sure prizes extends to lotteries."* Week 8's squared utility represents the sure prizes and misranks a lottery.

## Week 8. What is cardinal and what is ordinal

**Objective.** Expected-utility representations of the same ranking are positive affine transforms of each other. A strict comparison fixes the coefficients, and ordinal rescaling can change lottery rankings.

**Prerequisites.** Week 7. Atlas: [`E.IsExpectedUtilityRepresentation.exists_pos_affine`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/AffineUniqueness.lean) and [`E.expectedUtility_affine_invariance_and_cubic_counterexample`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/AffineTransformations.lean); `P.Represents.comp_rangeFactorization`; in [MixtureContinuity](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/MixtureContinuity.lean), `E.IsExpectedUtilityRepresentation.existsUnique_pos_affine` and `E.IsExpectedUtilityRepresentation.eq_of_strictPref`, with tests of the decreasing affine reversal of exercise 3; and in the capstone test [OrdinalCardinal](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean): `square_same_pure_order`, `original_tie`, `square_prefers_extremes` and `positive_affine_tie`.

**Checked solution.** [`original_tie`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean#L51), [`square_prefers_extremes`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean#L60), [`IsExpectedUtilityRepresentation.existsUnique_pos_affine`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/ExpectedUtility/MixtureContinuity.lean#L310), [`square_same_sure_order`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L79).

**Lesson.** `exists_pos_affine` does not assume rationality separately once both representations are given: if u and v both represent the ranking, then v = a·u + b with a > 0. This holds even when u is constant. Only **identifying** the coefficients needs a strict comparison. If u(x) ≠ u(y), then

$$
a = \frac{v(x) - v(y)}{u(x) - u(y)}, \qquad b = v(y) - a\,u(y),
$$

whereas a constant u leaves the slope free. Atlas states this identification as `existsUnique_pos_affine`, and `eq_of_strictPref` shows that two representations normalized to the same values on one strictly ranked pair of lotteries, not necessarily sure prizes, are equal. Squaring the utilities 0, 1, 2 is strictly increasing on those attained values, though not on all real numbers, so it preserves every comparison of sure prizes: `square_same_pure_order` compares values, and `expectedUtility_single` turns that into comparisons of sure-prize lotteries. It still changes a lottery ranking.

**Exercises.**

1. *(Compute.)* Find a and b when u = (0, 1, 2) and v = (5, 8, 11).
2. *(Compute.)* Let p be the fair lottery on prizes 0 and 2, and q the sure prize 1. Compare them under u, under a·u + b with a > 0, and under u² and u³.
3. *(Boundary.)* Use comparisons to show that −u is not a representation.
4. *(Boundary.)* Explain why u² is not an expected-utility representation of the ranking given by u.

**Worked solutions.** (1) a = (11 − 5)/(2 − 0) = 3 and b = 5; check 3·1 + 5 = 8. (2) Under u both expected utilities are 1, a genuine indifference (`original_tie`). Under a·u + b both equal a + b, so the tie survives (`positive_affine_tie`). Under u² the values are 2 and 1 and p is strictly preferred (`square_prefers_extremes`). Under u³ they are 4 and 1, the existing cubic counterexample. (3) The tie survives every affine map, including −u, so it cannot detect a decreasing map. A **strict** comparison can: the sure prize 2 beats the sure prize 0 under u, but −u ranks it lower. (4) By `exists_pos_affine`, u² would have to equal a·u + b on 0, 1, 2. The values at 0 and 2 force a = 2 and b = 0, which predicts 2 at prize 1 instead of 1.

**False stronger claims.** *"Strictly increasing rescaling preserves lottery rankings."* u² and u³ are counterexamples. *"u² is not a utility here."* It is a valid ordinal utility for sure prizes. *"The affine relation needs a strict comparison."* Only the uniqueness of a and b does.

## Week 9. Risk aversion for finite lotteries

**Objective.** On a convex set S of wealth levels, a utility is concave if and only if every finite lottery over wealth in S is weakly worse than its mean received for sure (Oyama, slides 15–17).

**Prerequisites.** Weeks 5–8. Mathlib: `ConcaveOn.le_map_sum`. Atlas: [`Rk.IsCertaintyEquivalent`, `Rk.IsCertaintyEquivalent.unique`, `Rk.existsUnique_isCertaintyEquivalent`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/CertaintyEquivalent.lean) and [`Rk.insuredWealth`, `Rk.insuredWealth_self`, `Rk.expectedUtility_insuredWealth_le_full`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/FairInsurance.lean). For context only: [`Rk.absoluteRiskAversion_caraUtility`, `Rk.relativeRiskAversion_crraUtility`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/ArrowPratt.lean). Atlas, in [FiniteLotteryCriteria](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/FiniteLotteryCriteria.lean): the criterion `Rk.IsRiskAverseOn` (on S, every finite lottery over wealth in S is weakly worse than its mean for sure), `Rk.isRiskAverseOn_iff_concaveOn` for convex S, and `Rk.concaveOn_of_forall_duple` (two-point lotteries suffice), with tests in `DomainsTest.Economics.Risk.FiniteLotteryCriteria`.

**Checked solution.** [`isRiskAverseOn_iff_concaveOn`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/FiniteLotteryCriteria.lean#L124), [`not_isRiskAverseOn_sq`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Risk/FiniteLotteryCriteria.lean#L69), [`fair04_certaintyEquivalent`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L431), [`insurance_sqrt`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L453).

**Lesson.** The utility is a function on the convex wealth domain, not only on a list of prizes, because the mean of a lottery is usually not one of its outcomes. Jensen's inequality gives the forward direction, and convexity of S keeps the mean inside S. The converse tests two-point lotteries: for wealth a and b in S and weight λ, the criterion is exactly the concavity inequality

$$
\lambda\,u(a) + (1-\lambda)\,u(b) \le u\big(\lambda a + (1-\lambda) b\big).
$$

Neither direction needs derivatives or continuity. Fair full insurance follows: every fairly priced indemnity has the same mean wealth, and full insurance makes that wealth sure.

**Exercises.**

1. *(Compute.)* For u(w) = √w on the interval from 0 to 4, take the fair lottery on wealth 0 and 4. Find its certainty equivalent and risk premium.
2. *(Compute.)* With wealth 4, a loss of 4 with probability 1/2, and fair premium 2, compare full insurance with no insurance.
3. *(General.)* Prove the two-point converse.
4. *(Boundary.)* Apply the criterion to u(w) = 3w + 1, to u(w) = w² for nonnegative wealth with the fair lottery on 0 and 2, and to a sure lottery.

**Worked solutions.** (1) The expected utility is 1, so the certainty equivalent is 1; it is unique by `existsUnique_isCertaintyEquivalent`. The risk premium is 2 − 1 = 1. (2) Uninsured wealth is 0 or 4, with expected utility 1. Fully insured wealth is 2 in both states (`insuredWealth_self`), with utility √2 ≈ 1.414. (3) As in the lesson. (4) The affine utility gives equality: the agent is weakly risk averse and indifferent to fair bets. The square gives a mean of 1 and utility of the mean 1 against expected utility 2, so it is risk-loving. A sure lottery gives equality for every utility, so it never witnesses strict aversion.

**False stronger claims.** *"Risk aversion requires u'' < 0."* The criterion uses no derivatives, and min(w, 1) is concave without being differentiable at 1. *"A risk-averse agent refuses every fair bet."* A weakly risk-averse agent may be indifferent, as the affine utility is; strict concavity refuses every nondegenerate fair bet. *"Any set of wealth levels will do."* Without convexity, the mean can leave the domain.

## Week 10. First-order stochastic dominance

**Objective.** On finitely many linearly ordered prizes, q first-order dominates p (q's cumulative distribution is never above p's) if and only if every nondecreasing utility weakly prefers q (Oyama, Definition 5.3 and Proposition 5.2, finite case).

**Prerequisites.** Weeks 5 and 9. Atlas: [`Rk.FirstOrderDominates`, `Rk.FirstOrderDominates.sum_le_of_isUpperSet`, `Rk.expectedUtility_le_of_monotoneCoupling`, `Rk.expectedUtility_le_of_firstOrderDominates`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/FirstOrderDominance.lean), which uses the finite Strassen theorem [`forall_isUpperSet_sum_le_iff_exists_coupling`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/MathlibExt/Probability/StrassenCoupling.lean). That theorem is proved, despite the word `Wanted` in its namespace, and the dominance result depends only on the standard axioms. Atlas, in [FiniteLotteryCriteria](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Risk/FiniteLotteryCriteria.lean): `Rk.firstOrderDominates_iff_forall_monotone`, both directions, and `Rk.expectedUtility_thresholdUtility`, the expected value of a threshold utility.

**Checked solution.** [`workedCDFs`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L512), [`workedDominance`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L520), [`higherMean_incomparable`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/DecisionExercises.lean#L537). For the equal-mean pair: [sure middle does not dominate the fair lottery](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Risk/FiniteLotteryCriteria.lean#L154); [fair lottery does not dominate the sure middle](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Risk/FiniteLotteryCriteria.lean#L161).

**Lesson.** Forward: dominance puts at least as much mass on every upper set, a monotone coupling moves mass only upward, and a nondecreasing utility cannot fall on such a move. Converse: for each threshold t, the utility that is 1 above t and 0 otherwise is nondecreasing, and its expected value under q is 1 − F_q(t). Preferring q for all these utilities gives F_q(t) ≤ F_p(t) at every t.

**Exercises.**

1. *(Compute.)* On prizes 0 < 1 < 2, let q = (0.2, 0.3, 0.5) and p = (0.3, 0.4, 0.3). Check dominance and compare expected utility under utilities 0, 1, 2.
2. *(General.)* Prove the converse with threshold utilities.
3. *(Boundary.)* Compare the fair lottery on 0 and 2 with the sure prize 1, then compare (0.5, 0, 0.5) with (0.1, 0.9, 0).

**Worked solutions.** (1) The cumulative distributions are 0.2, 0.5, 1 for q and 0.3, 0.7, 1 for p, so q dominates p strictly at thresholds 0 and 1. The expected utilities are 1.3 and 1.0. (2) As in the lesson. (3) The fair lottery has distribution 0.5, 0.5, 1 and the sure prize has 0, 1, 1. They cross, so neither dominates, although both have mean 1. The threshold-0 utility prefers the sure prize (1 against 0.5), and the threshold-1 utility prefers the lottery (0.5 against 0). In the second pair the means are 1 and 0.9, but the distributions 0.5, 0.5, 1 and 0.1, 1, 1 cross, so the higher mean does not dominate.

**False stronger claims.** *"A higher mean implies dominance."* Exercise 3. *"Dominance ranks every pair."* The fair lottery and the sure middle prize are incomparable.

## Week 11. Changing a profile one coordinate at a time

**Objective.** Model a unilateral deviation with `Function.update σ i t`. Separate three things: algebraic facts about updates, additive decomposition of a payoff, and invariance of other players' payoffs.

**Prerequisites.** Weeks 1 and 4. Mathlib: `Function.update`, `Function.update_self`, `Function.update_of_ne`, `Function.update_comm`. Atlas, in [OutcomeChoice](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean): the finite-sum update identities `P.sum_apply_update` and `P.sum_sub_sum_eq_sum_of_eqOn_compl`.

**Checked solution.** [`sum_apply_update`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean#L244), [`sum_sub_sum_eq_sum_of_eqOn_compl`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean#L255), [`OutcomeChoice.Example.separable_iff_cross_difference`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L276), [`OutcomeChoice.Example.claim_payoff_cross_differences`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L289).

**Lesson.** An update changes only its own coordinate. Updates at different coordinates commute, but at the same coordinate the later one wins. If a function is a sum of one term per coordinate, a single update changes it by that coordinate's term alone:

$$
\Phi(\sigma) = \sum_j \phi_j(\sigma_j) \implies \Phi(\mathrm{update}\ \sigma\ i\ t) - \Phi(\sigma) = \phi_i(t) - \phi_i(\sigma_i).
$$

This additivity is not the same as the absence of externalities. For person 0, a payoff of the form f(σ₀) + g(σ₁) is additive. If g is not constant, some deviation by person 1 changes this payoff. A switch between two actions with the same g-value does not. For another player's payoff to be unchanged by every deviation of mine at every profile, it must not depend on my action. It may still depend on a third player's action. For a two-player, two-action payoff U, additive separability holds exactly when the cross-difference vanishes:

$$
U(1,1) - U(1,0) - U(0,1) + U(0,0) = 0.
$$

**Exercises.**

1. *(Compute.)* From claims (0, 0), update person 0 to claim 1 and then person 1 to claim 1, and also in the other order. Then update person 0 twice, to 1 and back to 0, in both orders.
2. *(General.)* Prove the additive update identity for finitely many players.
3. *(Boundary.)* In the claim game, find a deviation by person 1 that changes person 0's payoff, and compute both players' cross-differences.

**Worked solutions.** (1) Both orders of the two different players' updates give (1, 1), as `update_comm` predicts. For the same player, "1 then 0" gives (0, 0), while "0 then 1" gives (1, 0). (2) Terms with j ≠ i are unchanged by `update_of_ne`, and term i changes from φ_i(σ_i) to φ_i(t). (3) At (0, 0) both goods go to person 0, whose payoff is 4. After person 1 switches to claim 1, the allocation is keep and person 0's payoff falls to 3, although person 0 did nothing. The claim game's full payoff tables give the cross-differences

$$
\text{person 0: } 4 - 1 - 3 + 4 = 4, \qquad \text{person 1: } 0 - 2 - 1 + 0 = -3.
$$

Neither is zero, so neither payoff splits into one term per player.

**False stronger claims.** *"Updates always commute."* Different coordinates guarantee commutation. Two writes to the same coordinate commute exactly when they write the same value. *"Additive payoffs have no externalities."* An additive payoff can still depend on the other player's action. *"A deviation affects only the deviator."* In the claim game, person 1 can change person 0's payoff. To rule this out for every deviation by a fixed player, the other players' payoffs must be independent of that player's action. To rule it out for every player at every profile in a finite-player game, each payoff must depend only on its owner's action.

## Week 12. Best responses as choice from a slice

**Objective.** Holding the others' actions fixed in σ, each of player i's actions leads to an outcome. A best response is an action whose outcome is best for player i among the outcomes their actions can reach (Osborne–Rubinstein §2.2, following Definition 14.1).

**Prerequisites.** Weeks 4 and 11. Atlas: [`MathlibExt.GameTheory.StrategicGame`, `G.IsBestResponse`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/MathlibExt/GameTheory/StrategicGame.lean) and [`MathlibExt.GameTheory.NormalForm`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/MathlibExt/GameTheory/NormalForm.lean). Atlas, in [OutcomeChoice](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean): the pulled-back preference on actions `P.comap` with `P.Represents.comap`; the best responses on a set of actions `P.bestResponsesOn`, with `P.bestResponsesOn_nonempty`, `P.exists_isOutcomeBestResponse` and `P.bestResponsesOn_eq_utilityChoice`; the game built from an outcome map and utilities, `P.ofOutcome`; and the equivalences `P.isBestResponse_iff_isOutcomeBestResponse` and `P.isBestResponse_iff_cost_le`. Example: `OutcomeChoice.Example.bestResponses_zero` and `bestResponses_one`.

**Checked solution.** [`isBestResponse_iff_mem_bestResponsesOn`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean#L198), [`OutcomeChoice.Example.bestResponses_zero`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L124), [`OutcomeChoice.Example.bestResponses_one`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L114).

**Lesson.** Pull player i's preference on outcomes back along the map from actions to outcomes, with the others held fixed. Best responses are the choice set of this pulled-back preference on player i's actions. In the real-payoff game built from the same utilities, they coincide with `G.IsBestResponse`. Finite nonempty action sets therefore have best responses, by week 4. The player still chooses a best feasible alternative. The action set is fixed; the outcomes those actions reach depend on the other players' actions.

**Exercises.**

1. *(Compute.)* Find person 0's best responses to each claim of person 1, and person 1's best responses to each claim of person 0.
2. *(General.)* Prove that best responses exist when the action set is finite and nonempty.
3. *(Boundary.)* Name a strictly worse action. Then exhibit ties with a game in which every payoff is constant.

**Worked solutions.** (1) Person 0 wants to **match**. Against a claim of 0, matching gives all to 0 (value 4) and not matching gives swap (value 1). Against a claim of 1, matching gives 4 and not matching gives keep (value 3). So person 0's unique best response is person 1's claim. Person 1 wants to **avoid**. Against a claim of 0, avoiding gives keep (value 1) and matching gives all to 0 (value 0). Against a claim of 1, avoiding gives swap (value 2) and matching gives 0. So person 1's unique best response is the other good. (2) Apply `choice_nonempty` to the pulled-back preference. (3) In every case above the non-best action is **strictly** worse; for example, person 1 matching person 0's claim of 0 gets 0 instead of 1. With constant payoffs, every action is a best response to every profile.

**False stronger claims.** *"Best responses depend only on one's own preference."* The others' actions determine what outcomes each action can reach, not which actions the player has. *"Best responses are always unique."* With constant payoffs, every action is a best response.

## Week 13. Expected welfare of allocations

**Objective.** Compare random allocations using the **same** two preferences. Expected welfare adds expected utilities, and its ranking depends on interpersonal scales that individual rankings do not determine.

**Prerequisites.** Weeks 5 and 11–12. Atlas: `E.expectedUtility_mix`, `E.expectedUtility_single`, and the first clause of `E.expectedUtility_affine_invariance_and_cubic_counterexample`. Atlas, in [OutcomeChoice](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean): `P.welfare`, `P.expectedUtility_sum`, `P.expectedUtility_welfare` and `P.Represents.const_mul`. Example: `OutcomeChoice.Example.welfare_ranking_reverses`.

**Checked solution.** [`expectedUtility_welfare`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/Domains/Economics/Preference/OutcomeChoice.lean#L284), [`OutcomeChoice.Example.welfare_ranking_reverses`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L207), [`OutcomeChoice.OneGood.welfare_ranking_reverses`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L464).

**Lesson.** A random allocation is a lottery over allocations, and each person ranks it by their own expected utility. Welfare adds the two persons' utilities. The expectation of the sum is the sum of the expectations:

$$
E_L\Big[\sum_i u_i\Big] = \sum_i E_L[u_i].
$$

Each person's utility is determined only up to their own positive scale and constant. Changing one person's constant shifts every welfare value equally. Changing one person's scale can reverse the welfare ranking without changing anyone's preferences. Osborne and Rubinstein's §13.1 avoids this question by assuming transferable payoff, which fixes a common scale as part of the model.

**Exercises.**

1. *(Compute.)* Let L give keep with probability 1/3 and swap with probability 2/3. Compute each person's expected utility and the welfare of keep, swap and L.
2. *(General.)* Prove that the expectation of the welfare sum equals the sum of expectations.
3. *(Boundary.)* Multiply person 1's utility by 3, then add 5 to person 1's utility instead.

**Worked solutions.** (1) Person 0: (1/3)·3 + (2/3)·1 = 5/3. Person 1: (1/3)·1 + (2/3)·2 = 5/3. Welfare:

$$
W(\text{swap}) = 3 < W(L) = \tfrac{10}{3} < W(\text{keep}) = 4.
$$

Individually, person 0 ranks keep (3) above L (5/3) above swap (1), and person 1 ranks swap (2) above L (5/3) above keep (1). (2) Expand both sides as finite double sums and exchange them. (3) With scales 1 and 3, person 1's preferences are unchanged (`Represents.const_mul`, and on lotteries the affine clause with a = 3), but

$$
W'(\text{keep}) = 6 < W'(L) = \tfrac{20}{3} < W'(\text{swap}) = 7,
$$

which reverses the ranking (`welfare_ranking_reverses`). Adding 5 instead raises every welfare value by 5 and changes no ranking.

**One-good boundary.** Give one good to one of two people, with values 2 and 1. Each prefers receiving the good. Equal weights rank giving it to person 0 above a fair allocation lottery (2 versus 3/2), but tripling person 1’s scale makes giving it to person 1 best (3 versus 5/2 for the lottery). No individual ranking changed.

**False stronger claims.** *"Choices reveal which allocation is better for society."* Exercise 3 is a counterexample. *"Randomizing raises welfare."* Welfare is linear in the lottery, so W(L) lies between its two components. *"Transferable payoff is automatic."* It is an assumption of the coalitional model.

## Week 14. Capstone: defend the representation choices

**Objective.** Reconstruct the course's central contrasts from the Atlas results and say exactly which transformation preserves which conclusion.

**Prerequisites.** Weeks 1–13. Atlas: the capstone test [OrdinalCardinal](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean) (`square_same_pure_order`, `original_tie`, `square_prefers_extremes`, `positive_affine_tie`), `DomainsTest.Economics.Preference.FiniteRepresentability.cycle_not_representable`, and the `OutcomeChoice.Example` results.

**Checked solution.** [`positive_affine_tie`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean#L75), [`square_same_pure_order`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/ExpectedUtility/OrdinalCardinal.lean#L46), [`cycle_not_representable`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/FiniteRepresentability.lean#L34), [`OutcomeChoice.Example.expectedUtility_util_lottery`](https://github.com/facebookresearch/atlas-lean/blob/05bc2dc59ec303f239f1b58cefd6c1a48668e4a1/DomainsTest/Economics/Preference/OutcomeChoice.lean#L162).

**Exercises and solutions.**

1. Contrast pure and lottery comparisons under u = (0, 1, 2) and u². Every pure comparison agrees. The fair lottery on prizes 0 and 2 ties with the sure prize 1 under u (1 and 1) and is strictly preferred under u² (2 and 1). So u² is still a rational ordinal utility on prizes but leads to different lottery choices.
2. Prove that every positive affine change preserves that tie (a + b on both sides). Explain why only a strict comparison can detect a decreasing change.
3. Money changes units from dollars to cents. Multiplying every utility by 100 preserves every expected-utility ranking and every welfare ranking. Rescaling one person alone, as in week 13, can reverse welfare.
4. Explain why the cycle has no utility, why the claim game's best responses are unique and strict, and why the one-each menu excludes both allocations that give every good to the same person.

## What lies beyond this course (as of December 4, 2026)

The course needs no open mathematical problem and states none. Two different kinds of material lie beyond it.

- **Outside the scope of this course:** existence and characterization of equilibria; Arrow's theorem; auctions and financial markets; representation on infinite outcome sets, where, for example, the lexicographic order on the real unit square does not admit a real-valued ordinal representation; and extensive, repeated and coalitional games, which are distinct models.
- **Related libraries:** [EconCSLib’s expected-utility knowledge page](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/docs/knowledge/staged/utility/expected_utility_representation.md) lists declarations for expected value and its linearity. Those declarations alone do not prove the general representation theorem the page states; Atlas proves its own finite-prize version in week 7.
