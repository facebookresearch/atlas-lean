# Minimax regret in a finite partial-monitoring game

Write $[m]=\{1,\ldots,m\}$ for a positive integer $m$. A game $G=(L,\Phi)$ has $k\ge 1$ actions, $d\ge 1$ outcomes and a finite nonempty signal alphabet $\Sigma$. The learner knows the loss table $L\in\mathbb R^{k\times d}$ and the feedback table $\Phi\in\Sigma^{k\times d}$. Write $\ell_a$ for row $a$ of $L$.

For a horizon $n\ge 1$, the adversary fixes a hidden sequence $i_{1:n}\in[d]^n$ before play. A policy $\pi$ assigns a distribution on $[k]$ to each history of past actions and signals, starting with the empty history. In round $t$ the learner draws $A_t$ from this distribution, incurs $L_{A_t i_t}$ and receives only the signal $\Phi_{A_t i_t}$.

The expected regret against the best fixed action and its minimax value are

$$
R_n(\pi,i_{1:n},G)=\max_{a\in[k]}\mathbb E_\pi\!\left[\sum_{t=1}^n (L_{A_t i_t}-L_{a i_t})\right],
$$

$$
R_n^*(G)=\inf_{\pi}\max_{i_{1:n}\in[d]^n}R_n(\pi,i_{1:n},G).
$$

The expectation is over the learner’s choices and the infimum ranges over all policies.

## Depends on

- [Standard simplex](../../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Expectation under a probability mass function](../../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect.md)

## Proof depends on

None.

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.1, p. 480 (tables, play and expected regret), and §37.2, p. 483 (minimax value).
- T. Lattimore and C. Szepesvári, [*Cleaning up the neighborhood: A full classification for adversarial partial monitoring*][lattimore2019cleaning], ALT 2019, PMLR 98, §1, PDF p. 2 (finite signals and policies; the paper takes losses in $[0,1]$).

[lattimore2019cleaning]: https://proceedings.mlr.press/v98/lattimore19a/lattimore19a.pdf
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf
