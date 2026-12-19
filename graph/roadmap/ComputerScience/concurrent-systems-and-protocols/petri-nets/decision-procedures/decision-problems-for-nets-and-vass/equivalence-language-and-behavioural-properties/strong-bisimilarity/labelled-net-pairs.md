# Pairs of labelled ordinary Petri nets

The place and transition sets are finite and disjoint. As in the survey, both sets are only required to be finite, so either may be empty. A marking assigns a natural token count to each place, and each net comes with an initial marking. All arcs have weight one. A transition can fire exactly when each input place holds at least one token. It takes one token from each input and adds one to each output, so a place on both sides must be marked but keeps its token count. Each transition carries one letter of a common finite alphabet. Distinct transitions may carry the same letter.

In the labelled reachability graph the vertices are markings reachable by finitely many firings, including the initial marking. Write $M \xrightarrow{a} M'$ when one firing with letter $a$ takes $M$ to $M'$. A place $p$ is *unbounded* if for every $k\in\mathbb N$ some reachable $M$ has $M(p)>k$.

For the input code, use a positive integer whose binary expansion starts with a sentinel $1$. After it, write each natural number $r$ as $1^r0$. Write the alphabet size $s$ and then two net records. Each record gives:

- the place count $p$ and transition count $t$, with separate indices starting at zero for each set;
- the $p$ initial token counts in place order;
- for each transition in order, a label index less than $s$, then its $p$ input and $p$ output indicators in place order, each a number in $\{0,1\}$.

An empty alphabet permits no transitions. The number zero is not a pair code. A positive code is invalid if a field is missing or out of range, or if data remain after the second record.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../../boundedness-and-safeness.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets: a survey*](https://arxiv.org/pdf/2411.01592v1), arXiv:2411.01592v1 (2024), §2, PDF p. 2 (nets, firing and labels), and §4, PDF p. 10 (unbounded places). The numerical record format here fixes a representation of these finite data.
- Antonín Kučera and Petr Jančar, [*Equivalence-Checking on Infinite-State Systems: Techniques and Results*](https://arxiv.org/pdf/cs/0505025v1), arXiv:cs/0505025v1 (2005), whose first page states that the paper was accepted on 10 May 2005 to appear in *Theory and Practice of Logic Programming* (read 19 December 2026), §2, Definition 1, p. 3 (finite action alphabet).
