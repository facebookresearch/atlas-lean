# The supremum over events bounds integrals of functions between 0 and 1

Let $\nu$ be a
signed measure on a measurable space $S$ and $g : S \to [0, 1]$ a measurable function. Then

$$
\Big\lvert \int_S g \, d\nu \Big\rvert \le \sup_B \lvert \nu(B) \rvert ,
$$

the supremum over the measurable sets $B \subseteq S$, both sides in $[0, \infty]$, where the
integral is Mathlib's integral against a vector measure.

## Sources

- derived here from a Hahn decomposition $(P, P^c)$ of $\nu$, which gives $\nu(P^c) \le \int_S g \, d\nu \le \nu(P)$.
