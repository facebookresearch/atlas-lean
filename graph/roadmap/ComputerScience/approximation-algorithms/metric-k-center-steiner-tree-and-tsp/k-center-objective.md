# The k-center objective

Let $\alpha$ be a set, let $d:\alpha\times\alpha\to\mathbb R_{\ge0}$ be any nonnegative cost function, let $V\subseteq\alpha$ be finite, and let $k\in\mathbb N$. For a finite center set $S\subseteq V$, its radius is

$$
r(S)=\max_{v\in V}\min_{c\in S} d(v,c),
$$

with values in $\mathbb R_{\ge0}\cup\{\infty\}$. The maximum over no demand points is $0$, while the minimum over no centers is $\infty$; hence a nonempty demand set with $S=\emptyset$ has infinite radius.

The **$k$-center optimum** is

$$
r_k^*=\min_{\substack{S\subseteq V\\ |S|\le k}} r(S).
$$

The empty center set is admissible, so this definition also covers the budget $k=0$. No metric law is required of $d$.

## Remarks

The source's claims beyond the statement above. The [radius](radius.md) and its [finite-bound characterization](radius-le-iff.md) have separate pages, as do existence of [optimal centers](exists-optimal-centers.md) and [monotonicity in the center budget](optimum-antitone.md). The usual metric $k$-center problem additionally imposes zero diagonal, symmetry, and the triangle inequality; these [pseudometric laws](has-pseudometric-laws.md) do not require distinct points to have positive distance.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011.
- T. F. Gonzalez, "Clustering to minimize the maximum intercluster distance", *Theoretical Computer Science* 38 (1985), 293–306.
