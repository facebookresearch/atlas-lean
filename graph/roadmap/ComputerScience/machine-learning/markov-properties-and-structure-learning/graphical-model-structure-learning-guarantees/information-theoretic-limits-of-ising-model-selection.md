# Santhanam-Wainwright: information-theoretic lower bounds for Ising model selection

Any method that recovers the graph of an Ising model on p nodes with degree at most d needs a number of samples growing logarithmically in p, inversely with lambda tanh lambda, and, once the class contains disjoint cliques of size d plus one, at the clique rate displayed in case 2.

**Theorem (Santhanam–Wainwright, ensemble lower bounds).** For a zero-field Ising model $P_\theta(x)\propto\exp(\sum_{(s,t)\in E}\theta_{st}x_sx_t)$ on $x\in\{-1,1\}^p$ with graph $G=(V,E)$, let $\lambda^\ast(\theta)=\min_{(s,t)\in E}|\theta_{st}|$ and $\omega^\ast(\theta)=\max_{s\in V}\sum_{t\in N(s)}|\theta_{st}|$. For $\lambda>0$ and $\omega\ge\lambda$ let $\mathcal G_{p,d}(\lambda,\omega)$ be the family of such models whose graph has maximum degree at most $d\ge1$ and which satisfy $\lambda^\ast(\theta)\ge\lambda$ and $\omega^\ast(\theta)\le\omega$. Let $\phi$ be any graph decoder from $n$ i.i.d. samples, and write $\mathrm{err}(\phi)=\max_{\theta\in\mathcal G_{p,d}(\lambda,\omega)}P_\theta[\phi(X_1^n)\neq G]$. Then $\mathrm{err}(\phi)\ge1/2$ in each of the following cases.

1. (single edges) $p\ge4$ and $n<\dfrac{\log\big(\binom p2/4\big)}{2\lambda\tanh\lambda}$.
2. (cliques minus an edge) $\lambda d\ge1$, $\omega\ge d\lambda$, $M=\lfloor p/(d+1)\rfloor\binom{d+1}{2}>4$, and

$$
n<\frac{\exp(d\lambda/2)\,\log(M/4)}{8\,d\lambda\,\exp(3\lambda/2)} .
$$

3. (counting) $p>8d$, $\omega\ge d\lambda$, and $n<\dfrac d8\log\dfrac{p}{8d}-\dfrac{\log2}{p}$.

In case 2 the exponent is the neighbourhood weight $d\lambda$ of the constructed clique ensemble, not the class cap $\omega$: for $d=1$, a matching, recovery from $O(\log p)$ samples is possible whatever $\omega$ is.

## Expansion

Each case applies Fano's inequality in the forms $n<\log(M/4)/\bar S$ (with $\bar S$ an upper bound on the pairwise symmetrized divergence) and $nI<\frac12\log(M/4)$ (with $I$ an upper bound on the mutual information per sample) to an ensemble of $M$ models contained in the class: graphs with a single edge of weight $\lambda$, whose pairwise symmetrized divergence is $2\lambda\tanh\lambda$; disjoint $(d+1)$-cliques with one edge removed, exactly $M=\lfloor p/(d+1)\rfloor\binom{d+1}{2}$ graphs whose symmetrized divergences are at most $8\lambda d\exp(3\lambda/2)/\exp(\lambda d/2)$ for $\lambda d\ge1$; and all graphs of maximum degree $d$, at least $\exp(\tfrac{dp}{4}\log\tfrac{p}{8d})$ of them, with the trivial mutual-information bound $np$. The printed thresholds of the source are slightly larger; the ones stated here follow directly from the displayed Fano bounds. The ensembles in cases 2 and 3 use couplings $\lambda$ on graphs of degree $d$, which is why $\omega\ge d\lambda$ is required. A good expansion adds pages for Fano's inequality over graph ensembles, the symmetrized divergence representation and the three constructions.

## Depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)

## Proof depends on

- [Hammersley–Clifford: positive weights factorize exactly when they are pairwise Markov](../hammersley-clifford-positive-markov-weights-fact/gibbs-factorization-iff-pairwise-markov.md)

## Sources

- N. P. Santhanam, M. J. Wainwright, *Information-theoretic limits of selecting binary graphical models in high dimensions*, IEEE Transactions on Information Theory 58(7):4117-4134, 2012 (numbering as in arXiv:0905.2639v1). Definition 1, Section 4.1 (Fano bounds (27)-(28)) and Section 4.3 (Ensembles A-C, Lemma 2). <https://doi.org/10.1109/TIT.2012.2191659>
