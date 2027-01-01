# Ranking by weighted membership maximizes expected AUC at random module size

Let $\mu$ be a posterior probability distribution on a finite set $\Omega$ of outcomes. In each outcome $\omega$, let the active module $S_\omega$ be a nonempty proper subset of the $n$ vertices. Write $M=|S_\omega|$ for its random size and assign each vertex $v$ the [weighted membership](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/weighted-membership.md)

$$
q(v)=\mathbb E_\mu\!\left[\frac{\mathbf 1_{\{v\in S_\omega\}}}{M(n-M)}\right].
$$

A ranking is a permutation of the vertices, best first. Its AUC is the trapezoidal area under the empirical ROC curve for positive class $S_\omega$, with score $1-i$ at rank $i$ starting at $1$.

If a ranking $s$ satisfies $q(s_1)\ge\cdots\ge q(s_n)$, with ties broken arbitrarily, then every ranking $r$ satisfies

$$
\mathbb E_\mu[\operatorname{AUC}(r,S_\omega)]
\le \mathbb E_\mu[\operatorname{AUC}(s,S_\omega)].
$$

## Sources

- N. Alexeev, J. Isomurodov, V. Sukhov, G. Korotkevich and A. Sergushichev, "Markov chain Monte Carlo for active module identification problem", BMC Bioinformatics 21 (Suppl. 6) (2020) 261, <https://doi.org/10.1186/s12859-020-03572-9>, PMCID PMC7672893. Lemma 1 (proof in Appendix S1).
