# Cumulative offer mechanism and incentives

In [matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md), hold the priority orders of the slots and the precedence orders of the branches fixed, and fix a proposal order. The *cumulative offer mechanism* maps each profile of the agents' preferences over their contracts and their null contracts to the outcome of the cumulative offer process that is run with these preferences and this proposal order.

## Idea

Only the agents report something: the priorities and the precedence orders belong to the branches and are known. So the question about incentives is whether an agent, or a group of agents, can gain by a false report. A direct mechanism is strategy-proof if no single agent can, and group strategy-proof if no group has a joint false report from which every member gains strictly. An agent judges an outcome only by its own contract in it. These two properties are defined for every direct mechanism, not only for the cumulative offer mechanism, and nothing is claimed here about which mechanisms have them.

## Statements

- [Cumulative offer mechanism](cumulative-offer-mechanism.md)
- [Strategy-proof direct mechanism](strategy-proof-direct-mechanism.md)
- [Group strategy-proof direct mechanism](group-strategy-proof-direct-mechanism.md)

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839>
