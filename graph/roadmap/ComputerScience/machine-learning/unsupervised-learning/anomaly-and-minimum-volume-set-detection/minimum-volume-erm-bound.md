# Mass and volume bounds for MV-ERM

Let $S$ consist of $n\ge1$ independent observations with law $P$. Fix $\alpha,\delta\in(0,1)$, a reference measure $\mu$, and a class $\mathcal G$ with distribution-free complexity penalty $\phi$ and $\mathcal G_\alpha\ne\varnothing$.

With probability at least $1-\delta$, the empirical feasible class is nonempty and every MV-ERM choice $\widehat G$ satisfies both bounds

$$
P(\widehat G)\ge\alpha-2\phi(\widehat G,S,\delta),\qquad
\mu(\widehat G)\le\mu_{\mathcal G,\alpha}+\varepsilon.
$$

Here $\varepsilon=0$ for an exact minimum. If the empirical infimum is not attained, take $\varepsilon>0$ and a feasible choice within $\varepsilon$ of that infimum. The population comparison uses an infimum, not a chosen minimizer.

## Depends on

- [Minimum volume at a prescribed mass](minimum-volume-set.md)
- [Distribution-free complexity penalty for a class of sets](minimum-volume-complexity-penalty.md)
- [Empirical risk minimization for minimum volume sets](minimum-volume-erm.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- Scott and Nowak, Lemma 4: failure of the mass or volume comparison for exact minimizers requires a deviation beyond the penalty.

## Sources

- C. D. Scott and R. D. Nowak, [*Learning Minimum Volume Sets*](https://jmlr.org/papers/volume7/scott06a/scott06a.pdf), Journal of Machine Learning Research 7 (2006), §2, Theorem 3 and Lemma 4, p. 670, §2.5, p. 673, Appendix A, pp. 695-696, and Appendix D, p. 698 (off the deviation event every set of $\mathcal G_\alpha$ is empirically feasible).
