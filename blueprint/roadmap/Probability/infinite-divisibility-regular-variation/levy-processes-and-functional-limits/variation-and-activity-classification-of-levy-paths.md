# Sample-path variation and jump-activity classification of Lévy processes

An $\mathbb{R}^d$-valued Lévy process with triplet $(b, A, \nu)$ has paths of finite variation on compact intervals almost surely if and only if $A = 0$ and $\int_{\{\|x\| \le 1\}} \|x\|\, \nu(dx) < \infty$.

Let $X = (X_t)_{t \ge 0}$ be an $\mathbb{R}^d$-valued Lévy process with generating triplet $(b, A, \nu)$. Then its sample paths obey a zero–one dichotomy:

1. **Finite versus infinite jump activity:** $X$ has finitely many jumps on every compact interval $[0, t]$ almost surely if and only if $\nu(\mathbb{R}^d) < \infty$ (in which case the jump part is compound Poisson); if $\nu(\mathbb{R}^d) = \infty$, then almost surely the jump times are dense in $[0, \infty)$.

2. **Finite versus infinite total variation:** $X$ has finite total variation on compact intervals almost surely if and only if

    $$
    A = 0 \qquad \text{and} \qquad \int_{\{\|x\| \le 1\}} \|x\|\, \nu(dx) < \infty,
    $$

    in which case $X_t = b_0 t + \sum_{0 < s \le t} \Delta X_s$ with absolutely convergent jump sum and drift $b_0 = b - \int_{\{\|x\| \le 1\}} x\, \nu(dx)$. Otherwise, $X$ has infinite variation on every nonempty interval $[0, t]$ almost surely.

## Depends on

- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md)

## Proof depends on

- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)
- [Lévy–Itô path decomposition](levy-ito-path-decomposition.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 4, Theorem 21.9 (p. 140).
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter I, Section 1, Proposition 3.
