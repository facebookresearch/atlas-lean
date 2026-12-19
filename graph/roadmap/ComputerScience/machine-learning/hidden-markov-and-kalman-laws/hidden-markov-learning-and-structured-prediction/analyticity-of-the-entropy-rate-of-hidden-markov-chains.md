# Han-Marcus: analyticity of the entropy rate of hidden Markov chains

The entropy rate of a hidden Markov chain is a real-analytic function of its parameters at any point where, for each output symbol, some state producing it has a strictly positive transition column and every column is either zero or strictly positive.

**Theorem (Han–Marcus).** Let $(Y_n)$ be a hidden Markov chain $Y_n=\Phi(X_n)$, where $(X_n)$ is a stationary Markov chain on a finite set with transition matrix $\Delta$ whose entries are real-analytic functions of a parameter $\vec\varepsilon$ ranging over an open subset of $\mathbb R^d$, and $\Phi$ is a fixed map onto a finite alphabet. Suppose that at $\vec\varepsilon=\vec\varepsilon_0$: (1) for every symbol $a$ there is a state $j$ with $\Phi(j)=a$ such that the $j$-th column of $\Delta$ is strictly positive; and (2) every column of $\Delta$ is either identically zero or strictly positive. Then the entropy rate $H(Y)$ is a real-analytic function of $\vec\varepsilon$ in a neighbourhood of $\vec\varepsilon_0$. In particular this holds whenever all entries of $\Delta(\vec\varepsilon_0)$ are positive.

## Expansion

The conditional entropies $H(Y_0\mid Y_{-1},\dots,Y_{-n})$ are written through the filter recursion, which extends to complex parameters near $\vec\varepsilon_0$; the column conditions keep the relevant symbol probabilities away from zero and make the complexified recursion contract uniformly, giving uniform convergence to the entropy rate on a complex neighbourhood, and a uniform limit of analytic functions is analytic. A good expansion adds pages for the complexified filter recursion, its uniform contraction under the column conditions, and the Weierstrass convergence theorem.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Blackwell's formula for the entropy rate of a hidden Markov process](blackwell-entropy-rate-of-a-hidden-markov-process.md)

## Sources

- G. Han, B. Marcus, *Analyticity of entropy rate of hidden Markov chains*, IEEE Transactions on Information Theory 52(12):5251-5266, 2006 (numbering as in arXiv:math/0507235v4). Theorem 1.1. <https://doi.org/10.1109/TIT.2006.885481>
