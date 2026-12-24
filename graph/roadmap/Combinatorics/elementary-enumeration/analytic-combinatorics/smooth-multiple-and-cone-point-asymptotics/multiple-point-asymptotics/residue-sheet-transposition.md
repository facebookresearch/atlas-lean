# Exchanging two sheets negates the ordered residue

Let $\omega=P\,dz/(Q_1\cdots Q_k)$ have an ordered transverse simple pole at $p\in(\mathbb C^*)^d$, with $2\le k<d$. Thus $P,Q_j$ are holomorphic near $p$, the $Q_j$ vanish there with independent differentials, and none divides the germ of $P$. Write $dz=dz_1\wedge\cdots\wedge dz_d$.

Keep the coordinates along the common zero set $S=\{Q_1=\cdots=Q_k=0\}$ near $p$ in a fixed order. Write $\operatorname{Res}_{Q}(\omega)$ for the residue on $S$ obtained with the normal differentials in the order $Q=(Q_1,\ldots,Q_k)$. If $Q'$ is obtained by interchanging two entries of $Q$, then

$$
\operatorname{Res}_{Q'}(\omega)=-\operatorname{Res}_{Q}(\omega).
$$

## Depends on

- [An ordered transverse simple pole and its stratum](ordered-simple-pole-data.md)
- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)
- [The complex Jacobian formula for the ordered residue on a transverse stratum](ordered-residue-jacobian.md)

## Proof depends on

- Exchanging two rows negates the determinant (`Matrix.det_permute` and `Equiv.Perm.sign_swap` in Mathlib).

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/9781108874144), expanded second edition, Cambridge University Press (2024). Locations in the [authors’ PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=513): Appendix C, (C.2.8), p. 512, and the sheet-order remark following Theorem C.17, p. 513.
