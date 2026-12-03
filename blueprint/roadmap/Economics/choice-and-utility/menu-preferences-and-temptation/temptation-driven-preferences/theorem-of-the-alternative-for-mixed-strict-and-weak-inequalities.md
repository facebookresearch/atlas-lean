# Theorem of the alternative for mixed strict and weak linear inequalities

Let $z_1, \dots, z_m \in \mathbb R^N$, $Z_1, \dots, Z_m \in \mathbb R$ and $1 \le \ell \le m$, and suppose the system $z_i \cdot y \le Z_i$, $i = \ell+1, \dots, m$, has a solution $y \in \mathbb R^N$.

**Theorem.** Exactly one of the following holds:

- (a) there is $y \in \mathbb R^N$ with $z_i \cdot y < Z_i$ for $i = 1, \dots, \ell$ and $z_i \cdot y \le Z_i$ for $i = \ell+1, \dots, m$;
- (b) there are $\lambda_1, \dots, \lambda_m \ge 0$, not all of $\lambda_1, \dots, \lambda_\ell$ zero, with $\sum_i \lambda_i z_i = 0$ and $\sum_i \lambda_i Z_i \le 0$.

**Variant with equations.** If some of the weak constraints $z_i \cdot y \le Z_i$ ($i > \ell$) are replaced by equations $z_i \cdot y = Z_i$, the same dichotomy holds once the sign restriction $\lambda_i \ge 0$ is dropped for those $i$. The consistency hypothesis must then cover the equations as well: the system of weak inequalities and equations, $i > \ell$, has a solution. This follows by writing each equation as two weak inequalities and taking the difference of their two multipliers.

## Depends on

None beyond the definitions on this page.

## Proof depends on

The statement is R. T. Rockafellar, *Convex Analysis* (1970), Theorem 22.2, pp. 198–199, from which Dekel, Lipman and Rustichini quote it.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix E, Lemma 10 (p. 967), quoted from Rockafellar (1970, Theorem 22.2). This settles the statement as quoted, not its proof. The variant with equations is the source's remark that "it is easy to use this result to show that if we have some equality constraints, we simply drop the requirement that the corresponding $\lambda$'s are non-negative". The proof of Theorem 1 uses that variant.
