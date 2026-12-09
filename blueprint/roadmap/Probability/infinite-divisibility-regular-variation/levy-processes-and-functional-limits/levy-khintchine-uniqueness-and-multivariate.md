# Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet

A probability measure $\mu$ on $\mathbb{R}^d$ ($d \ge 1$) is infinitely divisible if and only if its characteristic function has a Lévy–Khintchine exponent determined by a unique generating triplet $(b, A, \nu)$.

Fix $d \ge 1$. A probability measure $\mu$ on $\mathbb{R}^d$ is infinitely divisible if and only if there exist a vector $b \in \mathbb{R}^d$, a symmetric positive-semidefinite $d \times d$ real matrix $A$, and a Borel measure $\nu$ on $\mathbb{R}^d$ satisfying $\nu(\{0\}) = 0$ and $\int_{\mathbb{R}^d} \min(1, \|x\|^2)\, \nu(dx) < \infty$ such that for all $\xi \in \mathbb{R}^d$,

$$
\hat{\mu}(\xi) = \exp\left(i \langle b, \xi \rangle - \frac{1}{2}\langle \xi, A \xi \rangle + \int_{\mathbb{R}^d} \bigl(e^{i\langle \xi, x \rangle} - 1 - i\langle \xi, x \rangle \mathbf{1}_{\{\|x\| \le 1\}}\bigr)\, \nu(dx)\right).
$$

Moreover, for a fixed truncation function (here $x \mathbf{1}_{\{\|x\| \le 1\}}$), the **generating triplet** $(b, A, \nu)$ is uniquely determined by $\mu$.

## Expansion

Statement prerequisites:

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)

Proof prerequisites:

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)

## Sources

- K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), [Cambridge University Press](https://www.cambridge.org/9780521553025), Chapter 2, Theorem 8.1 (parts (i)–(iii), pp. 37–45).
- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), [Cambridge University Press](https://www.cambridge.org/9780521646321), Chapter I, Theorem 1.
