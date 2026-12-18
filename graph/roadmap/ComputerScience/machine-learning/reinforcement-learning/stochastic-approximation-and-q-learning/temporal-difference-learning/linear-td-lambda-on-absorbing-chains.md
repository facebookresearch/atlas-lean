# Convergence of linear TD(λ) on absorbing Markov chains

This node collects convergence results for [linear TD(λ) with one weight update per sequence](linear-td-lambda-per-sequence-updates.md) on an absorbing Markov chain whose representation vectors $(x_i)_{i \in \mathcal N}$ are linearly independent. Every terminal return is assumed integrable, so that the expected values below exist. The predictions $w_n \cdot x_i$ are compared with the ideal predictions $e^* = (I - Q)^{-1} h$, where $Q = (q_{ij})_{i, j \in \mathcal N}$, $h_i = \sum_{j \in \mathcal T} s_{ij} \bar v_j$ and $\bar v_j$ is the expected terminal return at $j$, so that $e^*_i$ is the expected terminal return from $i$.

## Remarks

The source's claims beyond the statement above. Dayan and Sejnowski conclude (Section 3, p. 299) that the variant which clips the predictions to a cube containing $e^*$ converges almost surely. No source settles this claim.

## Depends on

- [Linear TD(λ) with one weight update per sequence](linear-td-lambda-per-sequence-updates.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page, with a source that settles it, for each of two results:

1. when the sequences are independent, every terminal return has a finite expected value and no nonterminal state is inaccessible from $\mu$, the existence of $\varepsilon > 0$ such that, for every constant learning rate $\alpha_n = \alpha \in (0, \varepsilon)$ and every initial weight vector, the expected predictions $\mathbb E[w_n \cdot x_i]$ converge to $e^*_i$; Dayan and Sejnowski state it as Theorem T (p. 297), crediting Sutton (1988) for $\lambda = 0$ (not read; unverified) and Dayan (1992) for $0 < \lambda < 1$ (not read; unverified). The proof needs independent sequences: if every sequence uses the same coin toss to choose its second state, each one still has the law of the chain, but a state that the toss rules out is never updated;
2. the almost sure convergence of the predictions to $e^*$ for independent sequences and learning rates $0 < \alpha_n < 1$ with $\sum_n \alpha_n = \infty$ and $\sum_n \alpha_n^2 < \infty$, under the further conditions its source gives.

## Sources

- P. Dayan and T. J. Sejnowski, *TD($\lambda$) converges with probability 1*, Machine Learning 14 (1994) 295–301: the ideal predictions (equations (1) and (2), pp. 296–297), Theorem T (p. 297), and Section 3 (pp. 298–299), an argument for the almost sure convergence of a variant that clips the predictions to a cube. <https://papers.cnl.salk.edu/PDFs/TD_lambda_%20Converges%20With%20Probability%201%201994-3747.pdf>
- R. S. Sutton, *Learning to predict by the methods of temporal differences*, Machine Learning 3 (1988) 9–44 (not read; unverified).
- P. Dayan, *The convergence of TD(λ) for general λ*, Machine Learning 8 (1992) 341–362 (not read; unverified).
