# The Fixed-Share Markov prior on expert sequences

Let $N,T \ge 1$ be integers and $0 \le \alpha \le 1$. The Fixed-Share prior on sequences of $T$ experts from $E = \{1,\ldots,N\}$ starts with a uniform draw. At each subsequent round, keep the previous expert with probability $1-\alpha$ and otherwise draw uniformly from all of $E$, including the previous expert.

With rows indexed by the previous expert $i$ and columns by the next expert $j$, the transition matrix is

$$
P_\alpha(i,j) = (1-\alpha)\mathbf{1}_{\{i=j\}} + \frac{\alpha}{N}.
$$

The prior mass of $a=(a_1,\ldots,a_T)\in E^T$ is

$$
\pi_\alpha(a) = \frac{1}{N}\prod_{t=2}^T P_\alpha(a_{t-1},a_t),
$$

where the product is $1$ when $T=1$.

## Depends on

- [Stochastic matrix](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)

## Proof depends on

None.

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §5.1 (Markov prior, PDF p. 10) and Appendix C (uniform initial weights and Corollary 11, PDF p. 20).
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, pp. 6–7, Figure 5 and the paragraph after the proof of Theorem 4 (redraws allow the same expert; the share rate ranges over $[0,1]$).
