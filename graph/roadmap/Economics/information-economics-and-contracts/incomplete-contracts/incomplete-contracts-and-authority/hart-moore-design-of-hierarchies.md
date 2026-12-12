# Hart–Moore design of hierarchies

When authority over assets is allocated in a chain of command, agents whose ideas concern broad sets of assets, the coordinators, should sit above specialists whose ideas concern narrow sets, so that generalists can override specialists.

**Setting.** There is a finite set of assets and a finite set of agents. Each agent $i$ has, with some probability, an idea for using a set $A_i$ of assets, which yields value only if all assets in $A_i$ are allocated to that idea; ideas involving overlapping sets conflict. An organization is a chain of command, a partial order on agents in which a superior's decision overrides any conflicting subordinate's, and the expected value of the organization is the expected value of implemented ideas. Agent $i$ is a coordinator relative to $j$ if $A_j\subsetneq A_i$, and a specialist relative to $i$.

**Theorem (Hart and Moore 2005).** Under Hart and Moore's conditions on idea probabilities and values, in an optimal hierarchy every coordinator is placed above each specialist whose asset set it contains, so authority flows from generalists down to specialists; when the specialist's idea is more valuable but rarer, the ranking can reverse only through the relative probabilities stated in their conditions.

## Expansion

- Compare the two orderings of a coordinator and a nested specialist through the expected value of resolved conflicts.
- Show that placing the coordinator on top preserves the specialist's control in states where the coordinator has no idea.
- Extend the pairwise argument to the whole chain of command by induction over nested asset sets.

## Depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Proof depends on

- [Allocation of decision authority](authority-allocation-game.md)

## Sources

- [Hart and Moore (2005), On the Design of Hierarchies: Coordination versus Specialization, Journal of Political Economy 113, 675–702](https://doi.org/10.1086/431794)
