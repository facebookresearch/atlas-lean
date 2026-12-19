# Wilson coarse core of an economy

Wilson's coarse core lets a coalition block only on events that are common knowledge among its members, with every member better off conditionally on her own information; in exchange economies with differential information the coarse core is nonempty.

**Setting.** The state space $\Omega$ is finite with prior $\mu(\omega)>0$ for all $\omega$. Finitely many agents $i\in I$ trade $L$ commodities; agent $i$ has an information partition $\mathcal{F}_i$, an endowment $e_i:\Omega\to\mathbb{R}^L_{++}$ and utilities $u_i(\omega,\cdot)$ that are continuous, concave and strictly increasing on $\mathbb{R}^L_+$. Allocations are state-contingent contracts $x_i:\Omega\to\mathbb{R}^L_+$, enforceable ex post. Interim utility is $V_i(x_i\mid\omega)=\mathbb{E}[u_i(\cdot,x_i(\cdot))\mid\mathcal{F}_i(\omega)]$. For a coalition $S$, let $\bigwedge_{i\in S}\mathcal{F}_i$ be the meet, the finest common coarsening of the members' partitions.

**Definition (Coarse core).** A nonempty coalition $S$ coarsely blocks an allocation $x$ if there are a nonempty event $E$ that is a union of cells of $\bigwedge_{i\in S}\mathcal{F}_i$ and contracts $(y_i)_{i\in S}$ with

$$
\sum_{i\in S}y_i(\omega)=\sum_{i\in S}e_i(\omega)\ \text{ for }\omega\in E,\qquad V_i(y_i\mid\omega)>V_i(x_i\mid\omega)\ \text{ for all }i\in S,\ \omega\in E.
$$

The coarse core is the set of allocations with $\sum_ix_i=\sum_ie_i$ in every state that no coalition coarsely blocks.

**Theorem (Wilson 1978).** The coarse core is nonempty.

**Remarks.** Because $E$ is a union of cells of every member's partition, each conditional expectation in the blocking condition only uses values of $y_i$ on $E$. The fine core, which allows blocking on events identified by pooling members' information, is not covered by this result.

## Expansion

- Fix a cell structure and associate with each coalition and common-knowledge event the set of conditional utility vectors it can achieve.
- Show the resulting NTU game, indexed by coalition-event pairs, is balanced, using concavity and the fact that common-knowledge events are measurable for each member.
- Apply Scarf's theorem to obtain an allocation not blocked on any event.
- Check exact feasibility and that unblocked status holds for every common-knowledge event simultaneously.

## Depends on

None.

## Proof depends on

None.

## Sources

- Wilson, R. (1978). Information, efficiency, and the core of an economy. *Econometrica* 46, 807-816.
- Related record comparing the private core with Wilson's coarse and fine cores: [Yannelis (1991), The core of an economy with differential information, *Economic Theory* 1, 183-197](https://doi.org/10.1007/bf01211533).
