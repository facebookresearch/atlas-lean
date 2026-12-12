# Karmarkar–Karp theorem: polynomial-time bin packing within OPT + O(log² OPT) bins

Bin Packing admits a polynomial-time approximation algorithm using only $O(\log^2 \mathrm{OPT})$ additive bins above the optimum, an asymptotic fully polynomial-time approximation scheme (AFPTAS) that eliminates multiplicative approximation error entirely.

**Theorem (Karmarkar and Karp, 1982).** Given $n$ items with rational sizes $s_1, \dots, s_n \in (0, 1]$, let $\mathrm{OPT}$ be the minimum number of unit-capacity bins needed to pack all $n$ items. There exists a deterministic polynomial-time algorithm that computes a valid packing using at most

$$
\mathrm{OPT} + O\!\left(\log^2 \mathrm{OPT}\right)
$$

bins (and in fact at most $\mathrm{LP}_{\mathrm{Gilmore\text{-}Gomory}} + O(\log^2 \mathrm{OPT})$ bins).

In particular, Bin Packing admits an asymptotic FPTAS achieving $(1 + \varepsilon)\mathrm{OPT} + O(1/\varepsilon^2)$ in time polynomial in $n$ and $1/\varepsilon$.

## Depends on

- [Packings and the volume bound](packings-and-volume-bound.md)
- [Attainment of the optimum](../next-fit-bin-packing/packings-and-the-volume-bound/exists-packing-opt-bins.md)

## Proof depends on

- [Packings and the volume bound](packings-and-volume-bound.md)
- [Decision feasibility](../next-fit-bin-packing/packings-and-the-volume-bound/bin-packing-feasible-iff-exists.md)

## Expansion

Formalize the Gilmore–Gomory configuration linear program for Bin Packing (variables $x_p \ge 0$ for valid bin patterns $p$) and prove it can be solved to additive error $+1$ in polynomial time via the ellipsoid method using a knapsack FPTAS as an approximate separation oracle. Build the Karmarkar–Karp iterative rounding algorithm: (1) set aside small items of size $< \varepsilon$ (packed greedily at the end); (2) apply geometric grouping of the remaining items into $O(\log n)$ size classes so that the configuration LP has at most $O(\log n)$ distinct item types and thus a basic feasible solution with at most $O(\log n)$ fractional patterns; (3) round down integer parts of $x_p$ into full bins and recurse on the residual fractional items (whose total size drops by at least a factor of $2$ per round), incurring at most $O(\log \mathrm{OPT})$ extra bins per round over $O(\log \mathrm{OPT})$ rounds for total additive error $O(\log^2 \mathrm{OPT})$.

## Sources

- N. Karmarkar and R. M. Karp, "An efficient approximation scheme for the one-dimensional bin-packing problem", *Proceedings of the 23rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 1982)*, 312–320.
