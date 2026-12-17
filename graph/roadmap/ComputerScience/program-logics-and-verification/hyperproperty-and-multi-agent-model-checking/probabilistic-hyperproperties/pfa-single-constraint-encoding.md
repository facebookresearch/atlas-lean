# One PHyperLTL constraint captures strict-cutpoint nonemptiness

Let $F$ be a probabilistic finite automaton with one absorbing accepting state distinct from its initial state, let $0<\lambda<1$ be a rational cutpoint as in the strict-cutpoint emptiness problem, and let $M_F$ be its two-component last-letter MDP. Then $L_\lambda(F)\ne\varnothing$ if and only if $M_F$ satisfies the following PHyperLTL formula, where $\pi_1,\pi_2$ are distinct policy variables and $x_1,x_2$ are distinct state variables:

$$
\exists(\pi_1\,\pi_2).\ \forall x_1\in\{(q_0,\bot)_1\}(\pi_1).\ \forall x_2\in\{(\bot)_2\}(\pi_2).\ \mathbb P\!\left(\left(\bigvee_{\alpha\in\Sigma_\bot}(\alpha_{x_1}\land\alpha_{x_2})\right)\,\mathbf U\,\left(\bigvee_{\alpha\in\Sigma}((t_\alpha)_{x_1}\land\alpha_{x_2})\right)\right)>\lambda.
$$

The policy quantifiers choose deterministic functions from finite local state-action histories ending in a state to actions in $\Sigma$. The singleton state quantifiers fix the two starting states, and the copies evolve synchronously with independent transitions under their respective policies. A proposition tagged by $x_i$ is evaluated on the current state of copy $i$ for $i=1,2$. The operator $\mathbf U$ is strong until: its right operand must hold at some finite time, and its left operand must hold at every earlier time. The probability is taken over these joint infinite runs.

## Depends on

- [Strict-cutpoint emptiness for probabilistic automata with an absorbing accepting state](absorbing-pfa-strict-cutpoint-emptiness.md)
- [The two-component last-letter MDP of a probabilistic automaton](pfa-last-letter-mdp.md)
- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)
- [Discrete-time Markov chains](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)

## Proof depends on

None.

## Sources

- Francesco Pontiggia, Filip Macák, Roman Andriushchenko, Michele Chiari and Milan Češka, "Decentralized Planning Using Probabilistic Hyperproperties", AAMAS 2025, pp. 1688–1697, doi:10.65109/vnon1089, arXiv:2502.13621v1, Sections 3.1–3.2 and Appendix A, construction of the formula and both directions of the equivalence in the proof of Theorem 3.1.
