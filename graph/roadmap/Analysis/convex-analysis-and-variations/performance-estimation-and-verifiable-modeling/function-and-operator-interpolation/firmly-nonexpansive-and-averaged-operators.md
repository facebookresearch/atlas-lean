# Firmly nonexpansive and averaged operators

An operator $T \colon D \to H$ on a subset $D$ of a real Hilbert space $H$ is firmly nonexpansive if $\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle$ for all $x, y \in D$, and $\alpha$-averaged for $\alpha \in (0, 1]$ if $T = (1 - \alpha) I + \alpha N$ for some nonexpansive map $N \colon D \to H$.

Let $H$ be a real Hilbert space and $D \subseteq H$.

An operator $T \colon D \to H$ is **firmly nonexpansive** if for all $x, y \in D$,

$$
\|Tx - Ty\|^2 \le \langle Tx - Ty, x - y \rangle,
$$

equivalently $\|Tx - Ty\|^2 + \|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2$, and equivalently $2T - I$ is nonexpansive on $D$.

For $\alpha \in (0, 1]$, an operator $T \colon D \to H$ is **$\alpha$-averaged** if there exists a nonexpansive operator $N \colon D \to H$ (satisfying $\|Nx - Ny\| \le \|x - y\|$ on $D$) such that $T = (1 - \alpha) I + \alpha N$. Equivalently, for all $x, y \in D$,

$$
\|Tx - Ty\|^2 + \frac{1 - \alpha}{\alpha}\|(I - T)x - (I - T)y\|^2 \le \|x - y\|^2,
$$

which clears denominators to $\|Tx - Ty\|^2 - 2(1 - \alpha)\langle Tx - Ty, x - y \rangle + (1 - 2\alpha)\|x - y\|^2 \le 0$.

Firmly nonexpansive operators coincide exactly with $\frac{1}{2}$-averaged operators, while $1$-averaged operators are nonexpansive operators. Nearest-point projections onto nonempty closed convex sets are canonical firmly nonexpansive examples, and for $f \in \mathcal{F}_{0, L}(H)$ with $0 < h \le 2/L$, the gradient step $I - h \nabla f$ is $\frac{hL}{2}$-averaged.

## Depends on

- [Nonexpansive self-map](../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/is-nonexpansive-self-map.md)
- [Firm nonexpansiveness of the convex projection](../../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/convex-projection-firmly-nonexpansive.md)

## Proof depends on

- [Nonexpansive self-map](../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/is-nonexpansive-self-map.md)
- [Firm nonexpansiveness of the convex projection](../../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/convex-projection-firmly-nonexpansive.md)

## Sources

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer, 2017, Definition 4.1, Proposition 4.4, Definition 4.33, and Proposition 4.35, [doi:10.1007/978-3-319-48311-5](https://doi.org/10.1007/978-3-319-48311-5).
