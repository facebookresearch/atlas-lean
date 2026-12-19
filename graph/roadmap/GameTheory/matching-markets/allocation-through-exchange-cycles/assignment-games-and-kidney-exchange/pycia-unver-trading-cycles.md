# Trading cycles with brokers and owners

A mechanism for allocating indivisible objects without money is group strategy-proof and Pareto efficient exactly when it is a trading-cycles mechanism with brokers and owners.

**Setting.** Finite sets of agents and objects; each agent has a strict preference over objects and receiving nothing and gets at most one object. In a trading-cycles mechanism with brokers and owners, at each round every remaining object is controlled by a remaining agent, either as an owner or as a broker, subject to the source's consistency conditions; objects point to their controllers; any broker points to her favorite remaining owned object, while other agents point to their favorite remaining object; the resulting directed cycles are executed, and control is reassigned by a fixed control-rights structure.

**Theorem (Pycia and Unver 2017).** A mechanism is group strategy-proof and Pareto efficient if and only if it is a trading-cycles mechanism with brokers and owners. Mechanisms with owners only are exactly the hierarchical exchange rules.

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
