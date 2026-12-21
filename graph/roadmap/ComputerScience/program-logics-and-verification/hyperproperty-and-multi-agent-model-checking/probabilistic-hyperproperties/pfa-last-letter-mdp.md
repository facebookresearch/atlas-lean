# The two-component last-letter MDP of a probabilistic automaton

For a probabilistic finite automaton $F=(Q,\Sigma,\delta,q_0,q_{\mathrm{acc}})$ as in strict-cutpoint emptiness with an absorbing accepting state, choose a fresh symbol $\bot$ and put $\Sigma_\bot=\Sigma\cup\{\bot\}$. Define $M_F$ on the disjoint union of $Q\times\Sigma_\bot$ and $\Sigma_\bot$, writing the states as $(q,\alpha)_1$ and $(\alpha)_2$, respectively. Every letter $\beta\in\Sigma$ is an action available at every state. From $(q,\alpha)_1$, action $\beta$ moves to $(p,\beta)_1$ with probability $\delta(q,\beta,p)$ for each $p\in Q$; from $(\alpha)_2$, it moves to $(\beta)_2$ with probability one. All other transition probabilities are zero.

Use the letters in $\Sigma_\bot$ as propositions and take distinct fresh propositions $t_\alpha$ for $\alpha\in\Sigma_\bot$. The label of $(q,\alpha)_1$ is $\{\alpha\}$ if $q\ne q_{\mathrm{acc}}$ and $\{t_\alpha\}$ otherwise. The label of $(\alpha)_2$ is $\{\alpha\}$. The tag $t_\bot$ only labels $(q_{\mathrm{acc}},\bot)_1$, which cannot be reached from $(q_0,\bot)_1$.

## Depends on

- [Strict-cutpoint emptiness for probabilistic automata with an absorbing accepting state](absorbing-pfa-strict-cutpoint-emptiness.md)
- [Markov decision processes and adversaries](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/markov-decision-processes-and-adversaries.md)

## Proof depends on

None.

## Sources

- Francesco Pontiggia, Filip Macák, Roman Andriushchenko, Michele Chiari and Milan Češka, "Decentralized Planning Using Probabilistic Hyperproperties", AAMAS 2025, pp. 1688–1697, doi:10.65109/vnon1089, arXiv:2502.13621v1, Appendix A, construction and labeling of the two MDP components in the proof of Theorem 3.1.
