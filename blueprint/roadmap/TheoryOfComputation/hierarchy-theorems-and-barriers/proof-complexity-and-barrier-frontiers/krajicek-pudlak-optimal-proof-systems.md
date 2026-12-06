# Krajíček–Pudlák criterion for optimal and $p$-optimal proof systems

If $\mathrm{NE} = \mathrm{coNE}$ then there exists an optimal propositional proof system (simulating every proof system with polynomial length blow-up), and if $\mathrm{E} = \mathrm{NE}$ then there exists a $p$-optimal propositional proof system.

## Statement

For propositional proof systems and the notions of optimal and $p$-optimal systems:

1. If $\mathrm{NE} = \mathrm{coNE}$, then an *optimal* propositional proof system exists.
2. If $\mathrm{E} = \mathrm{NE}$, then a *$p$-optimal* propositional proof system exists.

## Proof

Consider the binary-encoded soundness language $S$ of pairs $\langle M, t_{\mathrm{bin}} \rangle$ such that deterministic Turing machine $M$ is sound up to time bound $t$ (no input of length at most $t$ is accepted by $M$ within $t$ steps unless it encodes a tautology). Because an unsoundness witness is a proof string $w$ of length $\le t$ together with a falsifying assignment to the formula $\tau$ output by $M(w)$, $S$ lies in $\mathrm{coNE}$ in the binary length $O(\log t)$ of $t_{\mathrm{bin}}$. Under $\mathrm{NE} = \mathrm{coNE}$, we obtain $S \in \mathrm{NE}$, so the unary-padded soundness predicate $\langle M, 1^t \rangle$ belongs to $\mathrm{NP}$; defining a proof system $P$ whose proof of $\tau$ from a $Q$-proof $w$ (verified by $M_Q$ in $t$ steps) is $(M_Q, w, 1^t)$ together with a soundness certificate for $\langle M_Q, 1^t \rangle$ yields an optimal proof system. Under $\mathrm{E} = \mathrm{NE}$ (which already implies $\mathrm{NE} = \mathrm{coNE}$), $S \in \mathrm{E}$, so the unary soundness check runs in deterministic time $\mathrm{poly}(t)$ and $P$ is $p$-optimal.

## Depends on

- [Optimal and p-optimal propositional proof systems](../../../Logic/proof-theory/extended-frege-and-bounded-arithmetic/optimal-proof-systems-and-incompleteness/optimal-and-p-optimal-proof-systems.md)
- [Cook–Reckhow theorem](../../../Logic/propositional-logic/propositional-proof-complexity/cookreckhow-theorem.md)

## Proof depends on

- [Optimal and p-optimal propositional proof systems](../../../Logic/proof-theory/extended-frege-and-bounded-arithmetic/optimal-proof-systems-and-incompleteness/optimal-and-p-optimal-proof-systems.md)
- [Cook–Reckhow theorem](../../../Logic/propositional-logic/propositional-proof-complexity/cookreckhow-theorem.md)

## Sources

- J. Krajíček and P. Pudlák, "Propositional proof systems, the consistency of first order theories and the complexity of computations", *The Journal of Symbolic Logic* 54(3):1063–1079, 1989, Theorem 2.1, [https://doi.org/10.2307/2274765](https://doi.org/10.2307/2274765).
