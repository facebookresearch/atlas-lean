# The values of $\wp$ at the half periods are distinct

Let $L$ be a period pair with periods
$\omega_1, \omega_2$ and Weierstrass function $\wp$, and let $e_1 = \wp(\omega_1/2)$,
$e_2 = \wp(\omega_2/2)$ and $e_3 = \wp((\omega_1 + \omega_2)/2)$. Then $e_1 \ne e_2$,
$e_1 \ne e_3$ and $e_2 \ne e_3$.

The proof uses `PeriodPair.weierstrassP_eq_weierstrassP_iff`: the sums and differences of two
distinct half periods have a coefficient $\pm\frac12$ in the basis $\omega_1, \omega_2$, so they
are not lattice points.

## Sources

- Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, Lemma 3.6 and its proof, p. 95.
