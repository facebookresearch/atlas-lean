# Mechanism design

Mechanism design studies how to choose the rules of a game, with or without money, so that self-interested agents with private information reach a desired outcome in equilibrium: the revelation principle, incentive compatibility and Myerson's characterization of single-parameter mechanisms, revenue equivalence and optimal auctions, Vickrey–Clarke–Groves mechanisms, and impossibility results for bilateral trade.

The [revelation principle](revelation-principle/README.md) reduces the design problem to direct mechanisms in which truthful reporting is an equilibrium, in dominant strategies or in the Bayesian sense. With quasi-linear utilities and one-dimensional private values, [Myerson's lemma](myerson-s-lemma-and-revenue-equivalence/README.md) characterizes incentive compatibility: the allocation must be monotone, and the payments are then determined by the envelope formula up to the utility of the lowest type, which gives revenue equivalence. Integrating the payment formula against the value distribution expresses expected revenue as expected *virtual surplus*, which reduces [optimal auction design](optimal-auctions-and-virtual-valuations/README.md) to maximizing virtual valuations pointwise; for one bidder whose virtual valuation changes sign once, a posted price at the sign change is optimal. For welfare rather than revenue, [Vickrey–Clarke–Groves mechanisms](vickrey-clarke-groves-mechanisms/README.md) make truthful reporting a dominant strategy in every quasi-linear environment, and the [Myerson–Satterthwaite theorem](myerson-satterthwaite.md) shows that no Bayesian incentive-compatible, individually rational mechanism trades efficiently between a buyer and a seller with overlapping value ranges.

A fourteen-week course on information elicitation runs through five folders of this topic. It starts with [proper scoring rules for observed outcomes](proper-scoring-rules-quadratic-logarithmic-and-l/README.md#a-semester-on-scoring-rules-peer-prediction-and-prediction-markets), continues to [peer prediction and the Bayesian truth serum](reputation-and-peer-to-peer-incentives/README.md#weeks-6-to-10-of-the-course) and [market scoring rules](standard-scoring-rules/README.md#weeks-11-and-14-of-the-course), and ends with a capstone that separates truthful reports, peer equilibria, price construction and calibration.

- [Revelation principle](revelation-principle/README.md)
- [Myerson's lemma and revenue equivalence](myerson-s-lemma-and-revenue-equivalence/README.md)
- [Optimal auctions and virtual valuations](optimal-auctions-and-virtual-valuations/README.md)
- [Vickrey–Clarke–Groves mechanisms](vickrey-clarke-groves-mechanisms/README.md)
- [Myerson–Satterthwaite theorem](myerson-satterthwaite.md)
- [Bilateral trade](bilateral-trade/README.md)
- [Screening with two types](screening-with-two-types/README.md)
- [Characterization of proper scoring rules](characterization-of-proper-scoring-rules.md)
- [Scoring rules and properness for finite outcomes](remaining-clauses-of-scoring-rules-and-properness.md)
- [Contracts and Rational Cryptography](contracts-and-rational-cryptography/README.md)
- [Reputation Systems and Peer-to-Peer Incentives](reputation-and-peer-to-peer-incentives/README.md)
- [Characterizations of Dominant-Strategy Incentive Compatibility](dsic-characterizations/README.md)
- [Combinatorial Auctions](combinatorial-auctions/README.md)
- [Divisible Resource Allocation Mechanisms](divisible-resource-allocation/README.md)
- [Facility Location without Money](facility-location-without-money/README.md)
- [Indirect Mechanisms and Ex-Post Implementation](indirect-mechanisms-and-ex-post-implementation/README.md)
- [Ironing and Optimal Auctions for Irregular Distributions](ironing-and-irregular-distributions/README.md)
- [Online Mechanism Design](online-mechanism-design/README.md)
- [Prior-Free Digital Goods and Position Auctions](prior-free-and-position-auctions/README.md)
- [Single-Parameter Auctions](single-parameter-auctions/README.md)
- [Standard scoring rules](standard-scoring-rules/README.md)
- [Truthful scheduling and budgets](truthful-scheduling-and-budgets/README.md)
- [Finite-parameter triangular value distribution](finite-triangular-value-distribution.md)
- [The limiting triangular distribution](limiting-triangular-distribution.md)
- [Optimal sequential offers to finite-parameter triangular buyers](optimal-revenue-for-triangular-buyers.md)
- [Revenue at a fixed anonymous reserve](anonymous-reserve-tail-formula.md)

## Study simple versus optimal mechanisms

- **[Graduate course: simple versus optimal mechanisms](https://github.com/facebookresearch/atlas-lean/blob/9eede7f9d04c312902aae84273942ea66a6b9087/docs/teaching/simple-versus-optimal-mechanisms/README.md).** Fifteen lessons on selling one item to bidders with independent values: how much revenue anonymous pricing, sequential posted pricing and the second-price auction with an anonymous reserve can lose against the optimal auction. Start with [Myerson's lemma](myerson-s-lemma-and-revenue-equivalence/README.md) and [optimal auctions and virtual valuations](optimal-auctions-and-virtual-valuations/README.md); the [Bulow–Klemperer theorem](single-parameter-auctions/bulow-klemperer-theorem.md) compares a known prior with one more bidder, and the last lesson takes up the open question of [triangular extremality](triangular-extremality-for-optimal-auction-vs-anonymous-reserve.md).

These are teaching links. Only the prerequisites in each page's dependency sections determine the mathematical graph.

## Related topics

- [Noncooperative games](../noncooperative-games/README.md): Nash equilibrium and its existence ([Nash's theorem](../noncooperative-games/nash-s-theorem/README.md)), the solution concept that mechanisms are designed to induce.
- [Selfish routing and the price of anarchy](../noncooperative-games/selfish-routing-and-the-price-of-anarchy/README.md): how inefficient the equilibria of a given game can be, the question mechanism design answers by changing the game.
- [Correlated equilibria](../noncooperative-games/correlated-equilibria/README.md): equilibria with a mediator who sends private recommendations, the communication counterpart of direct mechanisms.
- [Social choice theory](../social-choice/README.md): aggregation of preferences without money, where the Gibbard–Satterthwaite theorem rules out nontrivial strategy-proof rules.
- [Matching markets](../matching-markets/README.md): mechanisms without money for two-sided matching with ordinal preferences and private outcomes, where Roth's impossibility theorem rules out stable mechanisms that are strategy-proof for both sides.

## Research directions

- [Menu-size complexity of revenue approximation](menu-size-complexity-of-revenue-approximation.md)
- [Optimal prophet-secretary ratio](optimal-prophet-secretary-ratio.md)
- [Triangular extremality for the optimal auction versus the anonymous reserve](triangular-extremality-for-optimal-auction-vs-anonymous-reserve.md)

- [Computing Clarke payments with two outcomes](computing-clarke-payments-with-two-outcomes/README.md)

- [Proper scoring rules](proper-scoring-rules/README.md)

- [Proper scoring rules: quadratic, logarithmic and linear rules](proper-scoring-rules-quadratic-logarithmic-and-l/README.md)

- [The taxation principle](the-taxation-principle/README.md)

- [Common-prior peer prediction](common-prior-peer-prediction/README.md)

- [Finite bundle revenue](finite-bundle-revenue/README.md)

- [Finite mechanism synthesis](finite-mechanism-synthesis/README.md)

- [Finite revenue programs](finite-revenue-programs/README.md)

- [Finite-support auction revenue](finite-support-auction-revenue/README.md)

- [Graph item pricing](graph-item-pricing/README.md)

- [Hidden action and observable outcomes](hidden-action-and-observable-outcomes/README.md)

- [Lotteries over feasible allocations](lotteries-over-feasible-allocations/README.md)

- [Multi-item revenue and lotteries](multi-item-revenue-and-lotteries/README.md)

- [Revenue maximization with multiple items](revenue-maximization-with-multiple-items/README.md)

- [Simple versus optimal mechanisms](simple-versus-optimal-mechanisms/README.md)

- [Unit-demand item pricing](unit-demand-item-pricing/README.md)
