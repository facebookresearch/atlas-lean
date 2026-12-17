# Real complement property and the $2n - 1$ injectivity threshold

A finite family $\Phi = \{f_1, \dots, f_m\}$ in $\mathbb{R}^n$ determines every vector $x \in \mathbb{R}^n$ up to global sign from the magnitudes $(|\langle x, f_j \rangle|)_{j=1}^m$ if and only if $\Phi$ satisfies the complement property, which forces $m \ge 2n - 1$ and holds for every full-spark frame of size at least $2n - 1$.

Let $n \ge 1$, $m \ge 1$, and $\Phi = (f_1, \dots, f_m)$ be a finite family of vectors in $\mathbb{R}^n$.

1. **Complement property equivalence.** The measurement map $x \mapsto (|\langle x, f_j \rangle|)_{j=1}^m$ is injective on $\mathbb{R}^n / \{\pm 1\}$ if and only if $\Phi$ satisfies the **complement property**: for every subset $S \subseteq \{1, \dots, m\}$, either

$$
\operatorname{span}\{f_j : j \in S\} = \mathbb{R}^n \qquad \text{or} \qquad \operatorname{span}\{f_j : j \in \{1, \dots, m\} \setminus S\} = \mathbb{R}^n.
$$

2. **Sharp $2n - 1$ threshold.** If $\Phi$ satisfies the complement property, then $m \ge 2n - 1$ (otherwise partitioning $\{1, \dots, m\}$ into two sets of size at most $n - 1$ makes neither span $\mathbb{R}^n$). Conversely, if $m \ge 2n - 1$ and $\Phi$ is **full spark** (every $n$-element subset of $\Phi$ spans $\mathbb{R}^n$), then $\Phi$ satisfies the complement property; in particular, a generic (open dense, full-measure) family of $m \ge 2n - 1$ vectors in $\mathbb{R}^n$ does real phase retrieval.

The proof of equivalence observes that $|\langle x, f_j \rangle| = |\langle y, f_j \rangle|$ for all $j$ means $u = x + y$ vanishes on $S = \{j : \langle x, f_j \rangle = -\langle y, f_j \rangle\}$ while $v = x - y$ vanishes on $S^c$; thus $u \ne 0$ and $v \ne 0$ exist if and only if neither $\{f_j : j \in S\}$ nor $\{f_j : j \in S^c\}$ spans $\mathbb{R}^n$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)

## Proof depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Finite frame](../../hilbert-spaces/frames-and-riesz-bases/frames-in-hilbert-spaces/is-frame.md)
- [Orthogonal complement dimension](../../hilbert-spaces/orthogonality-and-projections/orthogonal-projections/orthogonal-complement-dimension.md)

## Sources

- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356, Theorem 2.8 and Corollary 2.9, [doi:10.1016/j.acha.2005.07.001](https://doi.org/10.1016/j.acha.2005.07.001).
- A. S. Bandeira, J. Cahill, D. G. Mixon, and A. A. Nelson, *Saving phase: Injectivity and stability for phase retrieval*, Appl. Comput. Harmon. Anal. 37 (2014), 106–125, Theorem 2.2, [doi:10.1016/j.acha.2013.10.002](https://doi.org/10.1016/j.acha.2013.10.002).
