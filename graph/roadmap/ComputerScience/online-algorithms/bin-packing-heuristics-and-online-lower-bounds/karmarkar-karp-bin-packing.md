# Karmarkar–Karp theorem: OPT + O(log² OPT) approximation for Bin Packing

Bin Packing admits a polynomial-time approximation algorithm using at most $O(\log^2 \mathrm{OPT})$ additive bins above the optimum, yielding an asymptotic fully polynomial-time approximation scheme (AFPTAS).

**Theorem (Karmarkar and Karp, 1982).** Given $n$ items with rational sizes $s_1, \dots, s_n \in (0, 1]$ (equivalently, positive integer sizes $a_i \le C$ scaled by the bin capacity $C$, matching [the bin-packing volume-bound page](packings-and-volume-bound.md)), let $\mathrm{OPT}(I)$ be the minimum number of unit-capacity bins needed to pack all $n$ items of the instance $I$, and let $\mathrm{LP}(I)$ denote the optimum value of the Gilmore–Gomory configuration linear programming relaxation for $I$. There exists a deterministic polynomial-time algorithm that computes a valid packing using at most

$$
\mathrm{OPT}(I) + O\!\left(\log^2 \mathrm{OPT}(I)\right)
$$

bins (Theorem 4; the same Algorithm 2 analysis in Section 5 bounds the output by $\mathrm{LP}(I) + O(\log^2 \mathrm{OPT}(I))$ bins).

In particular, Bin Packing admits an asymptotic FPTAS achieving $(1 + \varepsilon)\mathrm{OPT} + O(1/\varepsilon^2)$ in time polynomial in $n$ and $1/\varepsilon$.

## Depends on

- [Packings and the volume bound](packings-and-volume-bound.md)
- [Attainment of the optimum](../next-fit-bin-packing/packings-and-the-volume-bound/exists-packing-opt-bins.md)

## Proof depends on

- [Decision feasibility](../next-fit-bin-packing/packings-and-the-volume-bound/bin-packing-feasible-iff-exists.md)
- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Expansion

Formalize the Gilmore–Gomory configuration linear program for Bin Packing (one variable $x_p \ge 0$ per valid bin pattern $p$, minimizing $\sum_p x_p$ subject to $\sum_p p_i x_p \ge b_i$ for each item size $i$). Build Karmarkar and Karp's Algorithm 2 (FOCS 1982, Sections 4–6, Lemma 5, Theorem 2, and Theorem 4) with fixed parameters $k$ (integer) and threshold $g$: (1) eliminate small items of size at most $g$ (inserted greedily at the end via Lemma 3); (2) while the residual total item size exceeds $1 + \frac{1}{1 - 1/k} \ln(1/g)$, apply *geometric grouping* with fixed parameter $k$ (Section 4, Lemma 5: partition items into dyadic size classes $I_r$ of items in $(2^{-(r+1)}, 2^{-r}]$ and apply linear grouping with parameter $k \cdot 2^r$ to each class $I_r$), producing a rounded instance $J$ with $m(J) \le \mathrm{SIZE}(I)/k + O(\log(1/g))$ distinct sizes and a discarded instance $J'$ packed directly in $O(k \log(1/g))$ bins; (3) invoke the Fractional Bin-Packing ellipsoid/knapsack-FPTAS subroutine (Section 6) on $J$ with additive tolerance $h = 1$ to obtain a basic feasible solution $x$ with at most $m(J)$ nonzero variables, pack $\lfloor x_p \rfloor$ copies of each pattern, and replace the residual instance by the fractional remainder (whose total size decreases by a constant factor per iteration, yielding $t = O(\log \mathrm{SIZE}(I))$ iterations); and (4) pack the remaining small-total-size instance directly and insert the eliminated small items, choosing $k = 2$ and $g = \Theta(1/\mathrm{SIZE}(I))$ to obtain $\mathrm{OPT}(I) + O(\log^2 \mathrm{OPT}(I))$ bins (Theorem 4).

## Sources

- N. Karmarkar and R. M. Karp, "An efficient approximation scheme for the one-dimensional bin-packing problem", *Proceedings of the 23rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 1982)*, 312–320, Sections 4–6 (Lemma 5, Algorithm 2, and Theorem 4).
