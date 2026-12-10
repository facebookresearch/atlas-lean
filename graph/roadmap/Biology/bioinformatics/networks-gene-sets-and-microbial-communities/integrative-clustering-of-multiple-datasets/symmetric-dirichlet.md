# Symmetric Dirichlet prior on mixture proportions

For $N \ge 1$ components and a mass
parameter $a$, the Dirichlet distribution $\mathrm{Dirichlet}(a/N, \dots, a/N)$ on
$\mathbb{R}^N$, that is `dirichletMeasure` with every parameter equal to $a/N$. For $N = 0$ it is
the Dirac measure at the unique point of $\mathbb{R}^0$.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.1, Eq. (2).
