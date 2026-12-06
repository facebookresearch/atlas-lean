# Harten's theorem for total-variation-diminishing incremental schemes

An explicit finite-volume scheme written in incremental form is total-variation-diminishing whenever its forward and backward increment coefficients are nonnegative and satisfy a point-coupled sum bound at most one.

Consider a discrete update written in incremental form (where $C_{j+1/2}$ and $D_{j-1/2}$ may depend nonlinearly on the grid state $U^n$; note that Harten (1983) writes $C_{+,j+1/2}$ and $C_{-,j-1/2}$, whereas LeVeque swaps the $C$/$D$ letters):

$$
U_j^{n+1} = U_j^n + C_{j+1/2} (U_{j+1}^n - U_j^n) - D_{j-1/2} (U_j^n - U_{j-1}^n) \qquad (j \in \mathbb{Z}).
$$

If for every $j \in \mathbb{Z}$ the coefficients satisfy Harten's conditions

$$
C_{j+1/2} \ge 0, \qquad D_{j+1/2} \ge 0, \qquad C_{j+1/2} + D_{j+1/2} \le 1,
$$

then the scheme is total-variation-diminishing: $\mathrm{TV}(U^{n+1}) \le \mathrm{TV}(U^n)$.

The proof writes $\Delta U_{j+1/2}^{n+1} = U_{j+1}^{n+1} - U_j^{n+1}$ as

$$
\Delta U_{j+1/2}^{n+1} = (1 - C_{j+1/2} - D_{j+1/2}) \Delta U_{j+1/2}^n + C_{j+3/2} \Delta U_{j+3/2}^n + D_{j-1/2} \Delta U_{j-1/2}^n,
$$

applies the triangle inequality using nonnegativity of all three weights, and reindexes the sum over $j \in \mathbb{Z}$ so the coefficients multiplying $|\Delta U_{j+1/2}^n|$ sum identically to $1$.

## Depends on

- [Discrete total variation and total-variation-diminishing (TVD) schemes](discrete-total-variation-and-tvd-schemes.md)

## Proof depends on

- [Discrete total variation and total-variation-diminishing (TVD) schemes](discrete-total-variation-and-tvd-schemes.md)

## Sources

- [A. Harten, High resolution schemes for hyperbolic conservation laws, *J. Comput. Phys.* 49 (1983), 357–393](https://doi.org/10.1016/0021-9991(83)90136-5), Lemma 2.2, pp. 363–364.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 6.12, Theorem 6.1, p. 116.
