# Bounded solutions of a forward expectational recursion

On a filtered probability space, an adapted, uniformly bounded real process with $c_t = \nu\,E(c_{t+1} \mid \mathcal F_t)$ for
every $t$ must vanish when $|\nu| < 1$; when $|\nu| \ge 1$ and the filtration carries a bounded, nonzero increment with zero
conditional mean, there are infinitely many such processes.

## Idea

Iterating the recursion with the tower property gives $c_t = \nu^k E(c_{t+k} \mid \mathcal F_t)$, and conditional expectation
does not increase a uniform bound, so $|c_t| \le |\nu|^k B \to 0$ when $|\nu| < 1$. When $|\nu| \ge 1$, the recursion run
backwards, $c_{t+1} = c_t/\nu$ plus a zero-mean surprise, no longer expands, so a single surprise at time 1 propagates
boundedly.

## Statements

- [Bounded solutions of a scalar forward expectational recursion](bounded-solutions-of-a-scalar-forward-expectational-recursion.md)

## Sources

- The statement page derives the result from the conditional-expectation pages it links. In economics the condition $|\nu| < 1$ is the scalar case of the determinacy condition of O. J. Blanchard and C. M. Kahn, *Econometrica* 48(5):1305–1311, 1980, <https://doi.org/10.2307/1912186>, which was not used.
