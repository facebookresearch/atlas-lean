# Every undominated mechanism is optimal for some independent prior

In [the monopolist's problem](feasible-mechanisms-of-the-multiple-good-monopolist.md), for every undominated transfer $\bar t \in T$ there is an essentially bounded density $f$ with independent marginals, $f(x) = f_1(x_1) \cdots f_N(x_N)$, for which $\bar t$ maximizes expected revenue.

## Proof sketch

Suppose not. Each independent density $f$ admits a transfer $t_f$ beating $\bar t$, and also beating it on a weak* neighborhood of $f$; weak* compactness gives finitely many such $t_f$, and a finite-dimensional separating hyperplane gives a convex combination $\tilde t$ beating $\bar t$ under every independent density. Since the class contains densities concentrated on any set where $\bar t > \tilde t$, that set is null, so $\tilde t$ dominates $\bar t$.

## Depends on

- [Feasible mechanisms of the multiple-good monopolist](feasible-mechanisms-of-the-multiple-good-monopolist.md)

## Proof depends on

None.

## Sources

- Alejandro M. Manelli and Daniel R. Vincent, "Multidimensional mechanism design: Revenue maximization and the multiple-good monopoly", Journal of Economic Theory 137 (2007), 153–185, doi:10.1016/j.jet.2006.12.007, Section 5, Theorem 9 and its proof (pp. 164–166).
