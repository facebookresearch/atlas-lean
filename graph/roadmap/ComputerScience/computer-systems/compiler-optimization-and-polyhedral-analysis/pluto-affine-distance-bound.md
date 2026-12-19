# PLuTo's affine bound on dependence distances

For one row of a statement-wise affine transformation, let $\delta_e(x,y)$ be the target value minus the source value on edge $e$. PLuTo uses **one bound shared by the edges** in the optimization. For program parameters $p=(p_1,\ldots,p_q)$, the bound has integer coefficients $u=(u_1,\ldots,u_q)$ and $w$:

$$
v(p)=u\cdot p+w=\sum_{r=1}^q u_r p_r+w.
$$

For each legality edge subject to the tiling condition, the constraints at every valid $p$ and every pair $(x,y)\in P_e(p)$ are

$$
0\le \delta_e(x,y)\le v(p).
$$

An input dependence included for reuse alone has the constraint $|\delta_e(x,y)|\le v(p)$ instead: either ordering of the two reads is allowed.

The **objective** minimizes the unknowns of the integer program in lexicographic order, with $u_1,\ldots,u_q$ first, then $w$, then the transformation coefficients. The nonnegative-coefficient option excludes the all-zero linear part for each statement $S$ by requiring $\sum_{r=1}^{d_S}a_{S,r}\ge 1$, where $a_{S,r}$ multiplies iterator $r$ in this row. The constant term does not enter this sum.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Dependence distances in a statement-wise affine transformation](affine-scattering-distances.md)

## Proof depends on

None.

## Sources

- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, [*A Practical Automatic Polyhedral Parallelizer and Locality Optimizer*](https://www.ece.lsu.edu/jxr/Publications-pdf/pldi08.pdf), PLDI 2008, author copy, PDF pp. 3–4: §§3.1–3.2, (2)–(5) for the common bound and objective, §4.1 for read pairs and §4.2 for the nonzero constraint.
