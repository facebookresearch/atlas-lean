# Ranking by membership probability maximizes expected AUC at fixed module size

Let $\mu$ be a posterior probability distribution on a finite set $\Omega$ of outcomes. For each $\omega\in\Omega$, let the active module $S_\omega$ be a nonempty proper subset of the $n$ vertices. For a fixed integer $1\le m<n$, suppose $|S_\omega|=m$ whenever $\mu(\omega)>0$. Put $p(v)=\Pr_\mu(v\in S_\omega)$ for each vertex $v$.

A ranking is a permutation of the vertices, best first. Its AUC is the trapezoidal area under the empirical ROC curve for positive class $S_\omega$, with score $1-i$ at rank $i$ starting at $1$.

If a ranking $s$ satisfies $p(s_1)\ge\cdots\ge p(s_n)$, with ties broken arbitrarily, then every ranking $r$ satisfies

$$
\mathbb E_\mu[\operatorname{AUC}(r,S_\omega)]
\le \mathbb E_\mu[\operatorname{AUC}(s,S_\omega)].
$$

## Sources

- N. Alexeev, J. Isomurodov, V. Sukhov, G. Korotkevich and A. Sergushichev, "Markov chain Monte Carlo for active module identification problem", BMC Bioinformatics 21 (Suppl. 6) (2020) 261, <https://doi.org/10.1186/s12859-020-03572-9>, PMCID PMC7672893. Lemma 1 (proof in Appendix S1).
