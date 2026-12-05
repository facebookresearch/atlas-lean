# Proof matrix: Multi-parameter revenue-optimal auctions

Start with the [course and exercises](multi-parameter-revenue-optimal-auctions.md). The A, B and C links on each row are the
calculation, derivation and counterexample clients. Every such theorem in the teaching files
has a `#print axioms` receipt. Examples consume the production API rather than test modules.
Statements and conjectures mentioned only as reading, including the BGN frontier, count for
no proof credit. The new exercises, in particular the two-buyer separation, are not attributed
to the papers that motivate them. All listed Atlas declarations are prefixed with
`MathlibExt.GameTheory.MechanismDesign.`; the suffixes below are exact, including intervening namespaces.

## Replay the Lean clients

From the repository root with the pinned toolchain and normal Atlas dependencies installed,
use the [contribution guide](../../CONTRIBUTING.md) for caches. Build just the production
imports of the examples and elaborate each file. No other projects or test imports are needed. The [independent labeled-menu
check](examples/AuctionExactLabeledMenu.lean) verifies the two ordered item probabilities, payments,
and all utility rows from literals rather than from the library's own table.

```sh
set -eu
for f in docs/teaching/examples/AuctionExactLabeledMenu.lean \
  docs/teaching/examples/RevenueAuctionApproximation.lean \
  docs/teaching/examples/RevenueAuctionCapstone.lean \
  docs/teaching/examples/RevenueAuctionDependencyAudit.lean \
  docs/teaching/examples/RevenueAuctionFoundations.lean \
  docs/teaching/examples/RevenueAuctionImplementation.lean; do
  awk '/^import MathlibExt\./ { print "+" $2 }' "$f" | xargs lake build
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
```

The teaching and dependency audits should only report `propext`, `Classical.choice`, and
`Quot.sound` (or no axioms). In particular, there is no dependency on `sorryAx` or a
code-evaluation axiom. Arithmetic is checked as propositions, not trusted runtime results.

| Weeks | What to validate before moving on |
|---|---|
| 1–4 | Joint priors, feasible lotteries, inclusive tails, and ordered menu choice. |
| 5–8 | All cycles versus pairs, the scalar threshold mixture, genuine LP optima and certificates. |
| 9–10 | Menu-size bound under correlation; a distinct guarantee under product laws. |
| 11–12 | Scalar benchmark information and the two-buyer labeled implementation. |
| 13–14 | Finite-support partial result, research boundary, and exact reproduction. |

## Week 1

**Source and hypotheses.** HN-I §2; CDW §2 (modeling context). Independent buyers do not imply independent goods.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L33), [B](examples/RevenueAuctionFoundations.lean#L37), [C](examples/RevenueAuctionFoundations.lean#L42).

- [`ThreeTypeRevenue.jointMass`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L69)
- [`ThreeTypeRevenue.jointMass_sum`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L91)
- [`ThreeTypeRevenue.jointAverage_flip`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L85)

## Week 2

**Source and hypotheses.** HN-I §2; ABHM §2. Arbitrary normalized monotone bundle values for a joint lottery; marginal formula only for additive values.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L51), [B](examples/RevenueAuctionFoundations.lean#L62), [C](examples/RevenueAuctionFoundations.lean#L69).

- [`BundleValuation.ofAdditive`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L75)
- [`disjoint_allocationBundle`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L52)
- [`AllocationLottery.expectedValue_single`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L107)
- [`AllocationLottery.expectedValue_ofAdditive`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L120)
- [`AllocationLottery.expectedValue_iConvexComb`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L133)
- [`AllocationLottery.sum_marginal_le_one`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L155)
- [`AllocationLottery.exists_same_marginals_different_expectedValue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/AllocationLottery.lean#L195)

## Week 3

**Source and hypotheses.** HN-I §§1–2 and §1 n. 3. Finite support, inclusive tails, actual posted-price families; additive payment decomposition does not require a product law.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L86), [B](examples/RevenueAuctionFoundations.lean#L113), [C](examples/RevenueAuctionFoundations.lean#L121).

- [`FiniteMonopolyRevenue.expectedPayment_postedPayment`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L70)
- [`FiniteMonopolyRevenue.exists_optimal_postedPrice`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L153)
- [`TwoGoodPrices.separate_eq_marginal_sum`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/TwoGoodPrices.lean#L50)
- [`TwoGoodPrices.exists_greatest_separate`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/TwoGoodPrices.lean#L95)
- [`TwoGoodPrices.exists_greatest_bundle`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/TwoGoodPrices.lean#L108)
- [`FiniteBundleRevenue.srev_ofAdditive`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteBundleRevenue.lean#L306)
- [`FiniteBundleRevenue.srev_le_opt`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteBundleRevenue.lean#L287)
- [`FiniteBundleRevenue.brev_le_opt`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteBundleRevenue.lean#L296)

## Week 4

**Source and hypotheses.** HN-C §§3.1–3.3; Nisan §9.5.1, Prop. 9.27. Quasilinear, finite nonempty menu with ordered labels; IR uses the outside option.

**Checked solutions:** [A](examples/RevenueAuctionFoundations.lean#L142), [B](examples/RevenueAuctionFoundations.lean#L148), [C](examples/RevenueAuctionFoundations.lean#L159).

- [`Taxation.taxationPrinciple_iff`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L100)
- [`Taxation.payment_eq_of_outcome_eq`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L87)
- [`FiniteMenu.select_eq_iff`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMenuChoice.lean#L66)
- [`FiniteMenu.payment_le_select_of_utility_eq`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMenuChoice.lean#L59)
- [`FiniteMenu.direct_isDominantStrategyIncentiveCompatible`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMenuChoice.lean#L87)
- [`FiniteMenu.direct_utility_nonneg`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMenuChoice.lean#L109)
- [`FiniteMenu.direct_hasTaxationMenus`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMenuChoice.lean#L99)

## Week 5

**Source and hypotheses.** ABHM §2, (2)–(3), Thm. 1. Value functions on the alternatives, quasilinear payments, arbitrary admissible report domain; bounded-cycle test uses finite **reports**.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L33), [B](examples/RevenueAuctionImplementation.lean#L38), [C](examples/RevenueAuctionImplementation.lean#L46).

- [`SocialChoiceMonotonicity.IsCyclicallyMonotone`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/SocialChoiceMonotonicity.lean#L50)
- [`SocialChoiceMonotonicity.IsCyclicallyMonotone.isWeaklyMonotone`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/SocialChoiceMonotonicity.lean#L58)
- [`SocialChoiceMonotonicity.IsCyclicallyMonotone.exists_dsic`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/CyclicImplementability.lean#L127)
- [`SocialChoiceMonotonicity.isCyclicallyMonotone_of_dsic`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/CyclicImplementability.lean#L149)
- [`SocialChoiceMonotonicity.isCyclicallyMonotone_iff_exists_dsic`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/CyclicImplementability.lean#L171)
- [`SocialChoiceMonotonicity.isCyclicallyMonotone_iff_bounded_cycles`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/CyclicImplementability.lean#L262)

## Week 6

**Source and hypotheses.** HN-I §2. Discrete strictly sorted support, nonnegative masses, IC, IR and feasibility; interval envelope is not a hypothesis.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L73), [B](examples/RevenueAuctionImplementation.lean#L78), [C](examples/RevenueAuctionImplementation.lean#L93).

- [`FiniteMonopolyRevenue.postedRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L56)
- [`FiniteMonopolyRevenue.postedPrice_incentiveCompatible`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L87)
- [`FiniteMonopolyRevenue.allocation_monotone`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L201)
- [`FiniteMonopolyRevenue.exists_threshold_mixture_bound`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L250)
- [`FiniteMonopolyRevenue.expectedPayment_le_of_postedRevenue_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L276)
- [`FiniteMonopolyRevenue.exists_optimal_postedMechanism`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L301)

## Week 7

**Source and hypotheses.** CDW §3 Fig. 1 (comparison only). Finite reports and whole outcomes; BIC and interim IR use a normalized nonnegative joint prior.

**Checked solutions:** [A](examples/RevenueAuctionImplementation.lean#L120), [B](examples/RevenueAuctionImplementation.lean#L124), [C](examples/RevenueAuctionImplementation.lean#L134).

- [`FiniteRevenueProgram.utilityRow_apply`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L136)
- [`FiniteRevenueProgram.toMechanism`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L82)
- [`FiniteRevenueProgram.ofMechanism_toMechanism`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L97)
- [`FiniteRevenueProgram.exists_exPostFeasible_revenue_iff`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L285)
- [`FiniteRevenueProgram.exists_bayesFeasible_revenue_iff`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L300)
- [`FiniteRevenueProgram.conditionalWeight_probability`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L328)
- [`FiniteRevenueProgram.bayesRows_eq_zero_of_sliceMass_eq_zero`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueProgram.lean#L375)

## Week 8

**Source and hypotheses.** CDW §3 (context); constructed three-type exercise. Finite coefficient identity and feasible witness; specific exact optimum over all feasible truthful IR expected outcomes.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L46), [B](examples/RevenueAuctionCapstone.lean#L52), [C](examples/RevenueAuctionCapstone.lean#L64).

- [`FiniteRevenueProgram.UpperCertificate`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L195)
- [`FiniteRevenueProgram.UpperCertificate.objective_le_bound`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L220)
- [`FiniteRevenueProgram.exPost_isGreatest_of_certificate`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L250)
- [`FiniteRevenueProgram.bayes_isGreatest_of_certificate`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L260)
- [`FiniteRevenueProgram.exPostOPT`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L59)
- [`FiniteRevenueProgram.bayesOPT`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate.lean#L63)
- [`ThreeTypeRevenue.revenueCertificate`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate/ThreeType.lean#L204)
- [`ThreeTypeRevenue.revenueCertificate_bound`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate/ThreeType.lean#L224)
- [`ThreeTypeRevenue.exPostOPT_eq`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate/ThreeType.lean#L322)
- [`ThreeTypeRevenue.bayesOPT_eq`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate/ThreeType.lean#L330)
- [`ThreeTypeRevenue.lotteryPoint_lt_opt`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteRevenueCertificate/ThreeType.lean#L341)
- [`ThreeTypeRevenue.revenue_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L255)
- [`ThreeTypeRevenue.optimal_revenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L277)

## Week 9

**Source and hypotheses.** HN-C §§3.2–3.3, Prop. 3.1(i), (iii), (6), Ex. 3.2. Finite non-outside entries, nonnegative prices, additive buyer, measurable choice, arbitrary joint law.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L27), [B](examples/RevenueAuctionApproximation.lean#L37), [C](examples/RevenueAuctionApproximation.lean#L43).

- [`MenuSizeRevenue.price_le_bundleValue_of_isChoice`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L106)
- [`MenuSizeRevenue.menuRevenue_one`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L218)
- [`MenuSizeRevenue.Menu.revenue_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L152)
- [`MenuSizeRevenue.menuRevenue_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L163)
- [`MenuSizeRevenue.deterministicRevenue_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L377)
- [`MenuSizeRevenue.bundleRevenue_twoAxisLaw`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L605)
- [`MenuSizeRevenue.menuRevenue_twoAxisLaw`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L676)
- [`MenuSizeRevenue.twoAxisLaw_approaches_two`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L708)

## Week 10

**Source and hypotheses.** HN-I Thm. 1, §4.1. One additive buyer, two independent nonnegative coordinates, no finite-mean or i.i.d. hypothesis. The finite theorem constrains reports only on the finite product of supports.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L65), [B](examples/RevenueAuctionApproximation.lean#L80), [C](examples/RevenueAuctionApproximation.lean#L94).

- [`MeasurableSellingMechanism.coe_optimalRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MeasurableSellingMechanism.lean#L140)
- [`scalar_optimalRevenue_eq_monopolyRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ScalarSellingRevenue.lean#L222)
- [`firstGoodSlice`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/IndependentGoodsRevenue.lean#L60)
- [`twoGood_marginals_realizable`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/IndependentGoodsRevenue.lean#L48)
- [`separateRevenue_eq_add`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/IndependentGoodsRevenue.lean#L241)
- [`optimalRevenue_prod_le_two_separateRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/IndependentGoodsRevenue.lean#L256)
- [`iSup_expectedRevenue_prod_le_two_separateRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/IndependentGoodsRevenue.lean#L273)
- [`finite_optimalRevenue_prod_le_two_separateRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteIndependentGoodsRevenue.lean#L118)
- [`finite_iSup_expectedRevenue_prod_le_two_separateRevenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteIndependentGoodsRevenue.lean#L152)

## Week 11

**Source and hypotheses.** CDW §§2–3 (context); constructed benchmark. Independence across buyers only; ex-post IR for each scalar benchmark component; scalar bids fixed per class.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L120), [B](examples/RevenueAuctionCapstone.lean#L157), [C](examples/RevenueAuctionCapstone.lean#L184).

- [`FiniteMonopolyRevenue.fixedRivals_incentiveCompatible`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L344)
- [`ThreeTypeRevenue.item_slice_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L179)
- [`ThreeTypeRevenue.bundle_slice_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L193)
- [`ThreeTypeRevenue.item_first_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L210)
- [`ThreeTypeRevenue.bundle_first_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L222)
- [`ThreeTypeRevenue.item_second_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L233)
- [`ThreeTypeRevenue.bundle_second_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L246)

## Week 12

**Source and hypotheses.** Constructed case, not a literary theorem. Labeled items, independent buyers, a shared first-buyer lottery coin, per-outcome capacity and realized IR; DSIC in expectation.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L222), [B](examples/RevenueAuctionCapstone.lean#L235), [C](examples/RevenueAuctionCapstone.lean#L247).

- [`ThreeTypeRevenue.gets`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L142)
- [`ThreeTypeRevenue.charge`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L150)
- [`ThreeTypeRevenue.utility_table`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L189)
- [`ThreeTypeRevenue.chosen_beats`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L203)
- [`ThreeTypeRevenue.lottery_revenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L244)
- [`ThreeTypeRevenue.deterministic_revenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L249)
- [`ThreeTypeRevenue.physical_no_double`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L141)
- [`ThreeTypeRevenue.offer_truthful`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L167)
- [`ThreeTypeRevenue.physical_realized_ir`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L233)
- [`ThreeTypeRevenue.physical_dsic`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L213)
- [`ThreeTypeRevenue.mean_leftoverCount`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L249)
- [`ThreeTypeRevenue.physical_second_revenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L271)
- [`ThreeTypeRevenue.physical_revenue`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/TwoBidder.lean#L293)

## Week 13

**Source and hypotheses.** BGN §1 is research context only. The core finite-support equality is for one additive buyer, measurable DSIC/IR, and a law concentrated on a finite set; not a uniform dimension-only bound.

**Checked solutions:** [A](examples/RevenueAuctionApproximation.lean#L106), [B](examples/RevenueAuctionApproximation.lean#L111), [C](examples/RevenueAuctionApproximation.lean#L118).

- [`MenuSizeRevenue.Menu.exists_compress_of_ae_mem`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L525)
- [`MenuSizeRevenue.exists_menu_dominating_payment_on`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteSupportMenuRevenue.lean#L226)
- [`MenuSizeRevenue.optimalRevenue_eq_menuRevenue_of_ae_mem`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteSupportMenuRevenue.lean#L238)
- [`MenuSizeRevenue.iSup_expectedRevenue_eq_menuRevenue_of_ae_mem`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/FiniteSupportMenuRevenue.lean#L259)

## Week 14

**Source and hypotheses.** Constructed synthesis; benchmarks range over all scalar DSIC/IR auctions allowed by the specified information. No two-bidder unrestricted OPT claim.

**Checked solutions:** [A](examples/RevenueAuctionCapstone.lean#L254), [B](examples/RevenueAuctionCapstone.lean#L261), [C](examples/RevenueAuctionCapstone.lean#L276).

- [`ThreeTypeRevenue.separate_optimum`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L305)
- [`ThreeTypeRevenue.bundle_optimum`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue.lean#L322)
- [`ThreeTypeRevenue.separate_auction_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L269)
- [`ThreeTypeRevenue.bundle_auction_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L283)
- [`ThreeTypeRevenue.srev`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L318)
- [`ThreeTypeRevenue.brev`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L321)
- [`ThreeTypeRevenue.srev_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L343)
- [`ThreeTypeRevenue.brev_le`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L347)
- [`ThreeTypeRevenue.srev_lt_physical`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L377)
- [`ThreeTypeRevenue.brev_lt_physical`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L381)
- [`ThreeTypeRevenue.physical_gap`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L364)
- [`ThreeTypeRevenue.separate_auction_lt_physical`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L385)
- [`ThreeTypeRevenue.bundle_auction_lt_physical`](https://github.com/facebookresearch/atlas-lean/blob/2253f49456ae828e4f1a0cd51a8d8fb0eae4a348/MathlibExt/GameTheory/MechanismDesign/ThreeTypeRevenue/ScalarBenchmarks.lean#L391)
