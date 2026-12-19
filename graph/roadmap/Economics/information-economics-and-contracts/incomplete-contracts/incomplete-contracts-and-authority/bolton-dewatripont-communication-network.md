# Bolton–Dewatripont firm as a communication network

When processing information takes time and passing reports is costly, the networks that aggregate information with minimal delay are hierarchies in which each member reports to one superior, balancing gains from specialization against communication costs.

**Setting.** A flow of information cohorts, each made of $n$ items, must be processed and aggregated into a single report. Agents process items at a fixed rate; an agent aggregating reports spends time $a>0$ absorbing each report received and time $\lambda>0$ per communication link. A network is a directed graph on agents through which partial reports are sent, with a designated root that delivers the final report. Its delay is the time from a cohort's arrival to the root's final report; a network is efficient if no other network with the same number of agents has both lower delay and lower total processing and communication cost.

**Theorem (Bolton and Dewatripont 1994).** (i) Every efficient network is a hierarchy: a directed tree in which each agent other than the root sends its report to exactly one other agent. (ii) For the regular arrival of cohorts, the efficient hierarchy is pyramidal, with agents at lower levels specializing in processing raw items and higher levels aggregating, and with the number of levels determined by the ratio of processing to communication costs.

## Expansion

- Show that any network with an agent sending reports to two recipients can be pruned to a tree without raising delay or cost.
- Derive the optimal division of items across leaves to trade specialization against aggregation time.
- Characterize the resulting depth and span to obtain the pyramid.

## Depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Proof depends on

None.

## Sources

- [Bolton and Dewatripont (1994), The Firm as a Communication Network, Quarterly Journal of Economics 109, 809–839](https://doi.org/10.2307/2118349)
