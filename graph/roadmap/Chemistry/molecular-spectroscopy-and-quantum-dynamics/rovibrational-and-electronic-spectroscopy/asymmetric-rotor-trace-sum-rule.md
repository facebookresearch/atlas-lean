# King-Hainer-Cross Asymmetric-Rotor Sum Rules

For each total angular momentum, the rigid asymmetric-top levels obey exact trace identities: their sum and the sum of their squares are explicit polynomials in the rotational constants, and the Wang blocks satisfy companion trace relations.

Let $H = XJ_x^2 + YJ_y^2 + ZJ_z^2$ with rotational constants $X, Y, Z > 0$ (energy units) act on the $(2J+1)$-dimensional space of total angular momentum $J \ge 0$ (fixed laboratory projection), and let $E_1, \dots, E_{2J+1}$ be its eigenvalues with multiplicity. Write $x = J(J+1)$. Then

$$
\sum_{i=1}^{2J+1} E_i = \frac{(2J+1)\,x}{3}\,(X + Y + Z),
$$

$$
\sum_{i=1}^{2J+1} E_i^2 = \frac{(2J+1)\,x}{15}\left[(3x - 1)(X^2 + Y^2 + Z^2) + (2x + 1)(XY + YZ + ZX)\right].
$$

Moreover, for the Wang blocks $E^\pm, O^\pm$ of [Wang Block Factorization of the Asymmetric-Top Hamiltonian](wang-asymmetric-top-factorization.md) (built with $z$ as quantization axis), the sums of eigenvalues within blocks satisfy, for $J \ge 1$,

$$
\operatorname{tr}E^+ - \operatorname{tr}E^- = \tfrac12(X + Y)\,x, \qquad \operatorname{tr}O^+ - \operatorname{tr}O^- = \tfrac12(X - Y)\,x .
$$

## Context

These identities give exact checks on computed asymmetric-rotor levels and allow interpolation of levels from partial information, as used in the King-Hainer-Cross tables. They express rotational-level sums directly in terms of rotational constants.

## Depends on

- [Wang Block Factorization of the Asymmetric-Top Hamiltonian](wang-asymmetric-top-factorization.md)

## Proof depends on

- [Wang Block Factorization of the Asymmetric-Top Hamiltonian](wang-asymmetric-top-factorization.md)

## Expansion

The eigenvalue sums equal $\operatorname{tr}H$ and $\operatorname{tr}H^2$. Rotational invariance of the trace on the spin-$J$ representation gives $\operatorname{tr}J_x^2 = \operatorname{tr}J_y^2 = \operatorname{tr}J_z^2 = \sum_K K^2 = (2J+1)x/3$, $\operatorname{tr}J_z^4 = (2J+1)x(3x-1)/15$, and, from $\operatorname{tr}(\mathbf J^2)^2 = (2J+1)x^2 = 3\operatorname{tr}J_z^4 + 6\operatorname{tr}(J_x^2J_y^2)$, the value $\operatorname{tr}(J_x^2J_y^2) = (2J+1)x(2x+1)/30$; expanding $\operatorname{tr}H^2$ gives the second formula (checked at $J=1$, where the levels are $X+Y, Y+Z, Z+X$). For the block relations, the diagonal Wang matrix elements of $|K,+\rangle$ and $|K,-\rangle$ coincide for $K \ge 2$, the extra $K=0$ element of $E^+$ equals $\tfrac12(X+Y)x$, and for $K=1$ the term $\tfrac14(X-Y)(J_+^2+J_-^2)$ contributes $\pm\tfrac14(X-Y)x$ because $\langle J,1|J_+^2|J,-1\rangle = x$. Prerequisites: power sums $\sum K^2$, $\sum K^4$, unitary invariance of traces, and the Wang block structure.

## Sources

- G. W. King, R. M. Hainer, P. C. Cross, The Asymmetric Rotor I. Calculation and Symmetry Classification of Energy Levels, J. Chem. Phys. 11, 27-42 (1943), [doi:10.1063/1.1723778](https://doi.org/10.1063/1.1723778)
