# Fair division: from owner maps to rental harmony

This is a fourteen-week course in two parts. Part I (weeks 1–8) divides finitely many indivisible goods: who owns what, how agents value bundles, and which fairness guarantees always exist. Part II (weeks 9–13) divides a cake, the interval `[0, 1]` valued by probability measures, and ends with Su's rental harmony theorem. Week 14 joins the halves in a capstone that a classmate can rerun.

Each week states a goal and its prerequisites, explains its main theorems and why they are true, and gives exercises of increasing difficulty: a warm-up, an application and a challenge, sometimes followed by further exercises. Worked solutions follow the exercises. Every theorem and every answer says how it is checked:

| Mark | Meaning |
|---|---|
| **Lean theorem** | A general statement proved in Lean in this repository. The link goes to the module; the declaration name is in code font. |
| **Lean example** | One concrete instance computed and checked in Lean, usually in a test module. It proves that instance, nothing more. |
| **Checked by hand** | Exact rational arithmetic or a pen-and-paper proof in the solution. No Lean declaration certifies it. |
| **Literature** | A published or preprint result, stated as its authors state it. No Atlas proof is claimed. |

## Entry requirements

Students should be comfortable with finite sets and functions, summation over a finite set, proof by induction and by contradiction, and the real numbers as an ordered field. Part II also needs the intermediate value theorem, closed and compact subsets of `ℝⁿ`, and the idea of a measure (length of an interval is enough to start; week 9 introduces the rest). Reading Lean statements helps but is not required until week 14; each week translates its theorems into ordinary notation.

A student who has not seen measures should read the first chapter of any measure theory text up to countable additivity before week 9. Before week 7, review weak linear programming duality: if `x` is primal feasible and `y` is dual feasible, the primal objective at `x` is at most the dual objective at `y`.

## Weekly plan

| Week | Topic | Main result | Lean modules |
|---|---|---|---|
| [1](week-01-ownership.md) | Ownership and feasibility | An owner map partitions the goods | [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean) |
| [2](week-02-valuations.md) | Additive and monotone valuations | Nonnegative weights give monotone values, not conversely | [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean) |
| [3](week-03-envy-efficiency-shares.md) | Envy-freeness, efficiency, proportional shares | Envy-free complete allocations are proportional | [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean), [`SingleGoodEnvy`](../../../MathlibExt/GameTheory/FairDivision/SingleGoodEnvy.lean) |
| [4](week-04-which-good-is-removed.md) | EF1, EFX and the zero-valued good | EF ⇒ EFX ⇒ EF1 under nonnegativity | [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean) |
| [5](week-05-round-robin.md) | The round-robin draft | Every legal draft is EF1 | [`RoundRobin`](../../../MathlibExt/GameTheory/FairDivision/RoundRobin.lean), [`EnvyCycleElimination`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean) |
| [6](week-06-max-nash-welfare.md) | Maximum Nash welfare | Every maximizer is EF1 and Pareto optimal | [`MaxNashWelfare`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfare.lean), [`MaxNashWelfareEF1`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareEF1.lean), [`MaxNashWelfareSource`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareSource.lean) |
| [7](week-07-prices.md) | Efficiency with prices | Integral welfare optimality; fractional optimality if each empty-bundle value is nonnegative | [`CombinatorialAuctionLP`](../../../MathlibExt/GameTheory/MechanismDesign/CombinatorialAuctionLP.lean), [`WalrasianWelfare`](../../../MathlibExt/GameTheory/MechanismDesign/WalrasianWelfare.lean) |
| [8](week-08-efx-frontier.md) | The EFX frontier on 4 December 2026 | Few goods, or two additive agents with any finite set of goods | [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean), [`TwoAgentEFX`](../../../MathlibExt/GameTheory/FairDivision/TwoAgentEFX.lean) |
| [9](week-09-cake-and-queries.md) | The cake model and Robertson–Webb queries | A least cut point always exists | [`RobertsonWebb`](../../../MathlibExt/GameTheory/FairDivision/RobertsonWebb.lean) |
| [10](week-10-cut-and-choose.md) | Cut and choose | Envy-free and proportional for two agents | [`CutAndChoose`](../../../MathlibExt/GameTheory/FairDivision/CutAndChoose.lean) |
| [11](week-11-trimming.md) | Three equal pieces and trimming | Trimming creates a tie for the trimmer | [`SelfridgeConway`](../../../MathlibExt/GameTheory/FairDivision/SelfridgeConway.lean) |
| [12](week-12-selfridge-conway.md) | Selfridge–Conway | Every legal run is envy-free and proportional | [`SelfridgeConway`](../../../MathlibExt/GameTheory/FairDivision/SelfridgeConway.lean) |
| [13](week-13-rental-harmony.md) | Rental harmony | Some prices let every tenant take a favorite room | [`RentalHarmony`](../../../MathlibExt/GameTheory/FairDivision/RentalHarmony.lean) |
| [14](week-14-capstone.md) | Capstone and reproducibility | Rerun both halves as an importing client | [`FairDivision.lean`](../examples/FairDivision.lean) |

Weeks 1–4 share one running example so that each new definition is tested on numbers students already know: three goods `0, 1, 2`, two agents, agent `0` owns good `1` and agent `1` owns goods `0` and `2`. This is the **split** (`split` in the [`PositiveGoods` tests](../../../MathlibExtTest/GameTheory/FairDivision/PositiveGoods.lean)). Three profiles appear on it, the same for both agents: **heavy** `(3, 1, 1)`, **unit** `(1, 1, 1)` and **with-zero** `(3, 1, 0)` (`heavy`, `unitWeight`, `withZero`).

## Two models, kept apart

- **Indivisible goods.** A finite type of agents and a finite type of goods. An allocation is a function from goods to agents, so every good has exactly one owner and bundles may be empty ([`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean)). A partial allocation, used by envy-cycle elimination, maps goods to `Option` agents ([`EnvyCycleElimination.lean`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean)).
- **Cake.** A valuation is a probability measure supported on `[0, 1]` in which every single point has measure zero; an allocation gives each agent a subset of the line ([`RobertsonWebb.lean`](../../../MathlibExt/GameTheory/FairDivision/RobertsonWebb.lean), [`CutAndChoose.lean`](../../../MathlibExt/GameTheory/FairDivision/CutAndChoose.lean)).
- **Rooms and rent** (week 13) are neither: an outcome is a price vector in the simplex together with a permutation assigning rooms to tenants ([`RentalHarmony.lean`](../../../MathlibExt/GameTheory/FairDivision/RentalHarmony.lean)).

All weak comparisons allow ties. Fairness notions in Part I are stated for additive valuations unless a week says otherwise. Several notions have the same name in both models (`IsProportional`, `IsEnvyFree`); they live in different namespaces and are different definitions.

## Assessment

- 40%: weekly exercises. Full credit needs the exact answer and the reason it is the answer; a correct number with no argument earns half.
- 20%: two proof write-ups, one from Part I (week 5 or 6) and one from Part II (week 12 or 13). The write-up must name every hypothesis it uses and give an instance that fails when one of them is removed.
- 10%: frontier report (week 8). State each result with its quantifiers, its valuation class and the version you read.
- 30%: capstone (week 14).

## What carries proof credit

The Lean theorems linked from each week are kernel-checked statements in this repository; the Lean examples certify single instances. Solutions marked "checked by hand" are mathematics the student must be able to reproduce, not Lean results. Week 8 distinguishes the literature results from the Lean proofs of two cases: no more goods than agents, and two nonnegative additive agents with arbitrarily many finite goods. Neither establishes unrestricted existence.

## References

[references.md](references.md) lists every source with the section or theorem used. Week 8 records the literature as of 4 December 2026.
