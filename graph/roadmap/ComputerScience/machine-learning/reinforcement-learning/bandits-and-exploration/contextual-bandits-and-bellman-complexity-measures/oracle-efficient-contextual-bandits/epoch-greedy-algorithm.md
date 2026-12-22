# The epoch-greedy algorithm

For a contextual bandit with $K$ arms and nonempty policy class $H$, let $s$ assign a nonnegative integer to each nonempty finite sequence of exploration observations. The epoch-greedy algorithm starts with an empty sequence $W_0$ and runs epochs $\ell=1,2,\ldots$ without taking the horizon as input.

Each epoch starts with one exploration round. Draw an arm uniformly from $[K]$, independently of the earlier draws and the context–reward pairs of all rounds, earlier, current and later, taken jointly. Append the context, chosen arm and observed reward to $W_{\ell-1}$ to obtain $W_\ell$. For $W_\ell=((x_i,a_i,y_i))_{i=1}^{\ell}$, a rule $\widehat h$ selects an empirical reward maximizer

$$
\widehat h(W_\ell)\in\operatorname*{arg\,max}_{h\in H}
\sum_{i=1}^{\ell}y_i\mathbf 1\{h(x_i)=a_i\},
$$

where the indicator selects observations on which the policy agrees with the exploratory arm. Use the chosen policy on each new context for the next $s(W_\ell)$ rounds, possibly none. These rounds add nothing to the exploration sequence. The next epoch then begins.

## Depends on

- [Expected regret in contextual bandits with side information](expected-regret-with-side-information.md)
- [Independent random variables](../../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Uniform distribution on a finite type](../../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Indicator function of a set](../../../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

None.

## Sources

- J. Langford and T. Zhang, [*The Epoch-Greedy Algorithm for Multi-armed Bandits with Side Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/4b04a686b0ad13dce35fa99fa4161c65-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), Section 2, PDF p. 3, Definition 3.1, PDF p. 4, Figure 1, PDF p. 5, and the proof of Theorem 3.1, PDF pp. 5-6.
