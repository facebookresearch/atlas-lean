# Expected AUC at random module size

Let $\mu$ be a posterior probability distribution on a finite set $\Omega$ of outcomes, given the observed vertex weights. In each outcome $\omega$, the active module $S_\omega$ is a nonempty proper subset of the $n$ vertices. Write $M=|S_\omega|$ for its random size. The [weighted membership](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/weighted-membership.md) of a vertex $v$ is

$$
q(v)=\mathbb E_\mu\!\left[\frac{\mathbf 1_{\{v\in S_\omega\}}}{M(n-M)}\right].
$$

For any permutation $r=(r_1,\ldots,r_n)$ of the vertices, best first, let $\operatorname{AUC}(r,S_\omega)$ be the trapezoidal area under the empirical ROC curve with $S_\omega$ as the positive class and score $1-i$ for vertex $r_i$. Then

$$
\mathbb E_\mu[\operatorname{AUC}(r,S_\omega)]
=1-\sum_{i=1}^n i\,q(r_i)
+\mathbb E_\mu\!\left[\frac{M+1}{2(n-M)}\right].
$$

The last term is an expectation of a ratio. For random $M$ the source prints a formula that divides by $\mathbb E_\mu[M(n-M)]$ and has the constant $\mathbb E_\mu[M(M+1)]/2$ (after Lemma 1), a ratio of expectations, which is not the expected AUC in general; the form here follows from Lemma 1 by conditioning on $M=m$ and averaging over $m$.

## Sources

- N. Alexeev, J. Isomurodov, V. Sukhov, G. Korotkevich and A. Sergushichev, "Markov chain Monte Carlo for active module identification problem", BMC Bioinformatics 21 (Suppl. 6) (2020) 261, <https://doi.org/10.1186/s12859-020-03572-9>, PMCID PMC7672893. Lemma 1 (proof in Appendix S1).
