# Karmarkar–Karp theorem: OPT + O(log² OPT) approximation for Bin Packing

Bin Packing admits a polynomial-time approximation algorithm using at most $O(\log^2 \mathrm{OPT})$ additive bins above the optimum, yielding an asymptotic fully polynomial-time approximation scheme (AFPTAS).

**Theorem (Karmarkar and Karp, 1982).** Given $n$ items with rational sizes $s_1, \dots, s_n \in (0, 1]$ (equivalently, positive integer sizes $a_i \le C$ scaled by the bin capacity $C$, matching [the bin-packing volume-bound page](packings-and-volume-bound.md)), let $\mathrm{OPT}(I)$ be the minimum number of unit-capacity bins needed to pack all $n$ items of the instance $I$, and let $\mathrm{LP}(I)$ denote the optimum value of the Gilmore–Gomory configuration linear programming relaxation for $I$. There exists a deterministic polynomial-time algorithm that computes a valid packing using at most

$$
\mathrm{OPT}(I) + O\!\left(\log^2 \mathrm{OPT}(I)\right)
$$

bins (and in fact at most $\mathrm{LP}(I) + O(\log^2 \mathrm{OPT}(I))$ bins).

In particular, Bin Packing admits an asymptotic FPTAS achieving $(1 + \varepsilon)\mathrm{OPT} + O(1/\varepsilon^2)$ in time polynomial in $n$ and $1/\varepsilon$.

## Depends on

- [Packings and the volume bound](packings-and-volume-bound.md)
- [Attainment of the optimum](../next-fit-bin-packing/packings-and-the-volume-bound/exists-packing-opt-bins.md)

## Proof depends on

- [Decision feasibility](../next-fit-bin-packing/packings-and-the-volume-bound/bin-packing-feasible-iff-exists.md)
- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Expansion

Formalize the Gilmore–Gomory configuration linear program for Bin Packing (one variable $x_p \ge 0$ per valid bin pattern $p$, minimizing $\sum_p x_p$ subject to $\sum_p p_i x_p \ge b_i$ for each item size $i$). Build the Karmarkar–Karp iterative rounding algorithm: (1) set aside small items of size $\le g / 2$ (packed greedily at the end); (2) apply geometric linear grouping of large items into groups of size $g$ to reduce the number of distinct item sizes to $k$; (3) solve the configuration LP to additive accuracy $O(1)$ in polynomial time via the ellipsoid method using the knapsack FPTAS as an approximate separation oracle for the dual LP, obtaining a basic feasible solution with at most $k$ fractional variables; and (4) pack $\lfloor x_p \rfloor$ copies of each pattern, iterate on the fractional residual items while halving $g$ across $O(\log \mathrm{OPT})$ stages, and bound total additive waste across all stages by $O(\log^2 \mathrm{OPT})$.

## Sources

- N. Karmarkar and R. M. Karp, "An efficient approximation scheme for the one-dimensional bin-packing problem", *Proceedings of the 23rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 1982)*, 312–320.
