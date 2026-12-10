# The basic integer program for a homomorphism

Let $\mathbb I$ and $\mathbb A$ be finite structures over the same finite relational signature. The basic integer program $\mathrm{IP}_{\mathbb A}(\mathbb I)$ uses two kinds of $0/1$ variables: $x_{v,a}$ for $v\in I$ and $a\in A$, and $y^R_{s,t}$ for $s\in R^{\mathbb I}$ and $t\in R^{\mathbb A}$. For each vertex $v$ and each constraint $(R,s)$, respectively, impose

$$
\sum_{a\in A}x_{v,a}=1,\qquad \sum_{t\in R^{\mathbb A}}y^R_{s,t}=1.
$$

For every such constraint, each coordinate $i$ of $s$, and each $a\in A$, impose the marginal equation

$$
\sum_{t\in R^{\mathbb A}\, :\, t_i=a}y^R_{s,t}=x_{s_i,a}.
$$

The system is feasible exactly when $\mathbb I\to\mathbb A$. Indeed, the first equation picks a unique image for each vertex. The other two say that, for every constraint, these images form the selected tuple of $R^{\mathbb A}$. Conversely, a homomorphism gives a solution by setting precisely the variables for its images and image tuples to one.

## Depends on

- [Finite relational structures and homomorphisms](../../finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §2, equation (1).
