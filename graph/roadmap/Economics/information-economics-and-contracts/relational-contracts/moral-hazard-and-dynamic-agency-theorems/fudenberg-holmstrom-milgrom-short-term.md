# Fudenberg–Holmström–Milgrom short-term contracts

Efficient long-term agency contracts can be implemented by sequences of short-term contracts when future-relevant information is public at each recontracting date, the agent has equal access to credit, and the utility frontier slopes down.

**Setting.** A finite-horizon agency relation over periods $t=1,\dots,T$ between a principal and an agent with hidden actions, in which each period's payoffs depend on actions, publicly observed outcomes and payments. A long-term contract specifies payments as functions of public histories. A short-term contract covers one period and is signed at its start.

**Theorem (Fudenberg, Holmström and Milgrom 1990).** Suppose

1. at each recontracting date, all information relevant to future preferences and technology is public;
2. the agent can borrow and save at the same interest rate as the principal, so payment timing is irrelevant to both;
3. at every public history, the frontier of continuation payoff pairs attainable by incentive-compatible continuation contracts is strictly decreasing.

Then every efficient long-term contract is sequentially efficient, and its outcome can be implemented by a sequence of short-term contracts, each accepted by both parties, that yields the same distribution of actions, outcomes and payoffs.

## Expansion

- Use equal credit access to shift all payments to the period they reward without changing payoffs.
- Public information lets each continuation be priced by its value on the frontier, which condition 3 makes a function of one party's payoff.
- Show by backward induction that the continuation of an efficient contract lies on the continuation frontier, so short-term contracts replicate it.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

None.

## Sources

- [Fudenberg, Holmström and Milgrom (1990), Short-Term Contracts and Long-Term Agency Relationships, Journal of Economic Theory 51, 1–31](https://doi.org/10.1016/0022-0531(90)90048-o)
