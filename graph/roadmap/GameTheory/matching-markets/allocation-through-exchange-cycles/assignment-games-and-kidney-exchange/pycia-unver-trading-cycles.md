# Trading cycles with brokers and owners

With more objects than agents, a mechanism for allocating indivisible objects without money is group strategy-proof and Pareto efficient exactly when it is a trading-cycles mechanism with brokers and owners; with equal numbers the same holds for a slightly wider class.

**Setting.** Finite sets of agents and objects, with at least as many objects as agents; each agent finds every object acceptable, has a strict preference over objects and gets exactly one object. In a trading-cycles mechanism with brokers and owners, at each round every remaining object is controlled by a remaining agent, either as an owner or as a broker, subject to the source's consistency conditions; objects point to their controllers; any broker points to her favorite remaining owned object, while other agents point to their favorite remaining object; the resulting directed cycles are executed, and control is reassigned by a fixed control-rights structure.

**Theorem (Pycia and Unver 2017).** Let there be more objects than agents. A mechanism is group strategy-proof and Pareto efficient if and only if it is a trading-cycles mechanism with brokers and owners, as above and on the linked page, where at most one object is brokered at a time. Mechanisms with owners only are exactly the hierarchical exchange rules.

**Equal numbers.** With as many objects as agents the equivalence holds for a wider class, by the supplement to the same paper: at a stage with exactly three remaining objects all three may be brokered, by three different agents. Then every agent points to her favorite remaining object. As long as a broker in a cycle points to an object to which another agent points too, that broker moves on to her next choice; after that the cycles are executed. The one-broker rule does not cover this case. If three agents broker one of three objects each, an object that everybody likes best goes to one of the other two agents, and which one depends on the rest of the preferences. With at most one brokered object, at least two of the three objects go to their owners when everybody likes them best.

## Expansion

- Show every brokers-and-owners mechanism is group strategy-proof and efficient by a round-by-round trading-cycles argument.
- Conversely, define control rights at each submarket from the mechanism's outcomes when agents rank objects first.
- Prove the consistency conditions on brokers and owners hold and that the mechanism coincides with the induced trading-cycles mechanism.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)

## Proof depends on

- [Strategyproof assignment by hierarchical exchange](papai-hierarchical-exchange.md)

## Sources

- [Pycia and Unver, Incentive compatible allocation and exchange of discrete resources, Theoretical Economics 12 (2017), 287-329](https://doi.org/10.3982/te2201)
- [Supplement to the same paper](https://www.econometricsociety.org/publications/theoretical-economics/browse/2017/02/01/Incentive-compatible-allocation-and-exchange-of-discrete-resources/supp/2201-17053-1-SU.pdf), Appendix F, Theorem 8: as many objects as agents
