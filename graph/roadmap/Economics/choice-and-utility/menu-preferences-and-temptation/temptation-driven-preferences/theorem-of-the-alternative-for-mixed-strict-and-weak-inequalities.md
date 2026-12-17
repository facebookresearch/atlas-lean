# Theorem of the alternative for mixed strict and weak linear inequalities

Let $z_0, \dots, z_{m-1} \in \mathbb R^N$, $Z_0, \dots, Z_{m-1} \in \mathbb R$ and $1 \le \ell \le m$, and suppose the system $z_i \cdot y \le Z_i$, $i = \ell, \dots, m-1$, has a solution $y \in \mathbb R^N$.

**Theorem.** Exactly one of the following holds:

- (a) there is $y \in \mathbb R^N$ with $z_i \cdot y < Z_i$ for $i = 0, \dots, \ell-1$ and $z_i \cdot y \le Z_i$ for $i = \ell, \dots, m-1$;
- (b) there are $\lambda_0, \dots, \lambda_{m-1} \ge 0$, not all of $\lambda_0, \dots, \lambda_{\ell-1}$ zero, with $\sum_i \lambda_i z_i = 0$ and $\sum_i \lambda_i Z_i \le 0$.

**Variant with equations.** If some of the weak constraints $z_i \cdot y \le Z_i$ ($i \ge \ell$) are replaced by equations $z_i \cdot y = Z_i$, the same dichotomy holds once the sign restriction $\lambda_i \ge 0$ is dropped for those $i$. The page assumes that the system of weak inequalities and equations, $i \ge \ell$, has a solution.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, Lemma 10 (p. 967), quoted from Rockafellar (1970, Theorem 22.2). This settles the statement as quoted, not its proof. The variant with equations is the source's remark that "it is easy to use this result to show that if we have some equality constraints, we simply drop the requirement that the corresponding $\lambda$'s are non-negative". The proof of Theorem 1 uses that variant.
