# From a reactive design specification to game data

Fix a reactive design specification in assume–guarantee form. For each side $a\in\{e,s\}$ let $\theta_a$ be its initial test, $B_{a,k}$ ($k\in K_a$) its step tests and $J_{a,h}$ ($h\in H_a$) its recurrence tests. Write $I$ and $O$ for the input and output variables, and $\Sigma$ for the valuations of $V=I\cup O$. In the translation of Piterman, Pnueli and Sa'ar, the game has a single initial test $\Theta=\theta_e\land\theta_s$ on the whole state.

For a step test $B$, let $\tau(B)$ replace each $\mathbf{X}v$ by the primed variable $v'$ and leave current variables unchanged. Primed variables are evaluated in the next state. The two transition tests and the objective are

$$
\rho_a=\bigwedge_{k\in K_a}\tau(B_{a,k})\quad(a=e,s),\qquad
\psi=\left(\bigwedge_{h\in H_e}\mathbf{G}\mathbf{F} J_{e,h}\right)
\to \left(\bigwedge_{h\in H_s}\mathbf{G}\mathbf{F} J_{s,h}\right).
$$

Each step follows the step rule of a [Game structure](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/game-structure.md) whose inputs are the valuations of $I$, whose outputs are the valuations of $O$ and whose transition constraints are $\rho_e$ and $\rho_s$. Unlike that page, which has one initial constraint on inputs and one on states, this translation has the single initial test $\Theta$. In this convention a play is a maximal sequence of states that starts in a $\Theta$-state and in which each state follows the previous one by such a step. The system wins a play precisely when it is infinite and satisfies $\psi$.

## Depends on

- [Assume–guarantee specifications for reactive designs](reactive-design-specification.md)
- [Game structure](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/game-structure.md)
- [Evaluating a propositional formula at a letter](../../../../Logic/temporal-logic/b-chi-automata-for-a-fragment-of-linear-temporal/eval.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Implication in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/imp.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)
- [Satisfaction of LTL formulas on runs](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)
- [GR(1) condition on a sequence of states](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/gr1-holds.md)

## Proof depends on

None.

## Sources

- N. Piterman, A. Pnueli and Y. Sa'ar, [*Synthesis of Reactive(1) Designs*](https://www.cse.chalmers.se/~piterman/publications/2006/PPS06.pdf), VMCAI 2006, author copy, §2.1, PDF p. 3 (input form), and §2.2, PDF pp. 3–4 (moves, plays and the translation immediately before §2.3). [Springer edition](https://doi.org/10.1007/11609773_24), LNCS 3855, pp. 364–380 (not read; unverified).
