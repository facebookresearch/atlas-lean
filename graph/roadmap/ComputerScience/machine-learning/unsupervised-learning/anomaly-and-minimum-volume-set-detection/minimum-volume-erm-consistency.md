# Strong universal consistency of MV-ERM on growing classes

Fix $0<\alpha<1$ and a reference measure $\mu$. For $k\ge1$ let $\mathcal G^k$ be nonempty classes of measurable sets with respective distribution-free complexity penalties $\phi_k$. Take positive integers $k(n)\to\infty$ and $0<\delta_n<1$ with $\sum_{n\ge1}\delta_n<\infty$.

For every data law $P$, write $S_n$ for the first $n$ independent observations of law $P$. Assume for each $P$ that the unrestricted optimum is finite and that the first limit below holds. Assume also the second limit, which involves no law, where the supremum runs over all samples $S$ of size $n$:

$$
\lim_{k\to\infty}\inf_{G\in\mathcal G^k:\,P(G)\ge\alpha}\mu(G)=\mu^*_\alpha,
\qquad
\lim_{n\to\infty}\sup_{S\in\mathcal X^n}\,\sup_{G\in\mathcal G^{k(n)}}\phi_{k(n)}(G,S,\delta_n)=0.
$$

Then MV-ERM on $\mathcal G^{k(n)}$ with $\phi_{k(n)}$ and $\delta_n$ is strongly universally consistent: for every $P$, its estimates satisfy $\mathcal E(\widehat G_n)\to0$ almost surely. For an $n$ at which the empirical feasible class is empty, $\widehat G_n$ may be any set of the nonempty class $\mathcal G^{k(n)}$. When an empirical infimum is not attained, §2.5 allows feasible approximations with volume tolerance tending to zero.

## Depends on

- [Minimum volume at a prescribed mass](minimum-volume-set.md)
- [Distribution-free complexity penalty for a class of sets](minimum-volume-complexity-penalty.md)
- [Empirical risk minimization for minimum volume sets](minimum-volume-erm.md)
- [Strong consistency for minimum volume estimation](minimum-volume-consistency.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Mass and volume bounds for MV-ERM](minimum-volume-erm-bound.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §2.5, p. 673, §3, (10)-(12) and Theorem 9, p. 674, and Appendix B, pp. 696-697.
