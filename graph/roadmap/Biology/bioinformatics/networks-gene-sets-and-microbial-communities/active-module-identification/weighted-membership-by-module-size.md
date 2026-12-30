# Weighted membership by module size

Let $\mu$ be a posterior probability distribution on a finite set $\Omega$ of outcomes. In each outcome $\omega$, the active module $S_\omega$ is a nonempty proper subset of the $n$ vertices. Write $M=|S_\omega|$ for its random size. For each vertex $v$, define its [weighted membership](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/weighted-membership.md) by

$$
q(v)=\mathbb E_\mu\!\left[\frac{\mathbf 1_{\{v\in S_\omega\}}}{M(n-M)}\right],
$$

where the indicator is one for a member and zero otherwise. Then

$$
q(v)=\sum_{m=1}^{n-1}
\frac{\Pr_\mu(M=m)\,\Pr_\mu(v\in S_\omega\mid M=m)}{m(n-m)},
$$

with the conditional probability taken to be zero whenever $\Pr_\mu(M=m)=0$.

## Sources

- N. Alexeev, J. Isomurodov, V. Sukhov, G. Korotkevich and A. Sergushichev, "Markov chain Monte Carlo for active module identification problem", BMC Bioinformatics 21 (Suppl. 6) (2020) 261, <https://doi.org/10.1186/s12859-020-03572-9>, PMCID PMC7672893. Lemma 1 (proof in Appendix S1).
