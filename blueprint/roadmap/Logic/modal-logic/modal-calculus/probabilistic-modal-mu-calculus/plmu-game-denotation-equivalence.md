# Denotational and game semantics of pLμ coincide on all PLTSs

Let $\mathcal L$ be any probabilistic labelled transition system with countably many labels, an arbitrary set $P$ of states, and no bound on the number of transitions from a state. For every pLμ formula $F$ (put in normal form by renaming bound variables), every interpretation $\rho$, and every $p\in P$,

$$
[\![F]\!]_\rho(p)=\mathrm{Val}_{\downarrow}(\mathcal G^F_\rho)(\langle p,F\rangle)
=\mathrm{Val}_{\uparrow}(\mathcal G^F_\rho)(\langle p,F\rangle).
$$

In particular the evaluation game is determined. The induction is on the formula and quantifies over all variable interpretations. For a variable, Boolean connective or modality, the one-step equations give the corresponding operation on denotations; a stuck diamond or box uses its terminal reward. For a binder, the induction hypothesis for the body applies with every interpretation of its newly free variable. The unfolding step gives its least or greatest fixed-point value; the forced first move from the binder to its body leaves that value unchanged. To see determinacy also from positions inside the body, cut at the first visit to the bound variable and use that common continuation value as the exit reward. Both values then agree by the induction hypothesis for the cut game.

## Depends on

- [The probabilistic (quantitative) modal μ-calculus pLμ](probabilistic-modal-mu-calculus.md)
- [The pLμ evaluation game](plmu-evaluation-game.md)
- [Lower and upper values of a stochastic parity game](stochastic-parity-game-values.md)

## Proof depends on

- [One-step value equations for stochastic parity games](stochastic-parity-one-step-values.md)
- [The fixed-point unfolding step for pLμ games](plmu-fixed-point-unfolding.md)

## Sources

- M. Mio, “On the equivalence of game and denotational semantics for the probabilistic μ-calculus”, *Logical Methods in Computer Science* 8(2:07) (2012), doi:[10.2168/LMCS-8(2:7)2012](https://doi.org/10.2168/LMCS-8(2:7)2012), Theorem 5.1, p. 12, and its proof, §6, pp. 13–20.
