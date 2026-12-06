# Poisson random measure of jumps of a Lévy process

The jump counting measure $N(dt, dx) = \sum_{s > 0 : \Delta X_s \ne 0} \delta_{(s, \Delta X_s)}$ of an $\mathbb{R}^d$-valued Lévy process is a Poisson random measure on $(0, \infty) \times (\mathbb{R}^d \setminus \{0\})$ with intensity $dt \otimes \nu(dx)$.

Let $X = (X_t)_{t \ge 0}$ be an $\mathbb{R}^d$-valued Lévy process with generating triplet $(b, A, \nu)$, and write $\Delta X_s = X_s - X_{s-}$ for $s > 0$. Define the jump counting measure on $E = (0, \infty) \times (\mathbb{R}^d \setminus \{0\})$ by

$$
N(B) := \#\{s > 0 : \Delta X_s \ne 0,\; (s, \Delta X_s) \in B\}
$$

for Borel sets $B \subset E$. Then:

1. $N$ is a Poisson random measure on $E$ with intensity measure $\operatorname{Leb}_{(0,\infty)} \otimes \nu$; in particular, for any Borel set $\Lambda \subset \mathbb{R}^d \setminus \{0\}$ bounded away from $0$, $t \mapsto N((0, t] \times \Lambda)$ is a Poisson process of rate $\nu(\Lambda) < \infty$.

2. For any Borel set $\Lambda$ bounded away from $0$, the jump sum $J_t^\Lambda$, summing $\Delta X_s$ over $0 < s \le t$ with $\Delta X_s \in \Lambda$, is a compound Poisson process independent of $X - J^\Lambda$.

## Depends on

- [Counting measure of a finite tuple of points](../../point-processes/poisson-point-processes/counting-measure.md)
- [Point counts of a Poisson point process are Poisson](../../point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)

## Proof depends on

- [Counting measure of a finite tuple of points](../../point-processes/poisson-point-processes/counting-measure.md)
- [Point counts of a Poisson point process are Poisson](../../point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 4, Theorem 19.2 and Section 19.
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter I, Section 1, Theorem 1 and Chapter 0, Section 5.
