# Measuring bending on the tangent sphere

Changing speed on a straight track produces acceleration but no turning. For a smooth regular traversal $r(t)$ with speed $v=\|r'\|$, it is the component of acceleration perpendicular to the track that matters. Equivalently one can watch the point $T=r'/v$ move on the unit sphere and compare the distance it travels with distance along the original curve. This comparison still works when $T$ stops moving.

## Expansion

- With $D_s=v^{-1}d/dt$, the bending vector $D_sT$ is perpendicular to $T$. For a unit-speed curve it is just acceleration.
- Writing $a_\perp=r''-\langle r'',T\rangle T$, one has $D_sT=a_\perp/v^2$. Its norm equals the cross-product curvature at every regular time.
- The spherical path $T$ has speed $v\kappa$ in the original parameter, so its regular points are exactly the points of positive curvature of $r$.
- On each compact subarc $[a,b]$, the length of $T$ counted with multiplicity is $\int_a^b \kappa v\,dt$. In particular the one-period total curvature measures travel on the sphere, not just the length of its image as a set.
- On a connected regular interval, $\kappa$ vanishes identically if and only if the trace is contained in a line: $T$ is then constant even if $v$ is not.
- A dilation of the trace by $\lambda>0$ divides its curvature at corresponding times by $\lambda$; a rigid motion preserves curvature.
- For a unit-speed arc in an oriented plane, let $J$ be positive quarter-turn and set $n=JT$. The equations $T'=k n$ and $n'=-kT$ hold even at an inflection. Reversing either the traversal or the plane orientation negates $k$ at corresponding points; space curvature is $|k|$.
- On a parameter interval the tangent has a smooth angle lift $\alpha$, unique up to addition of $2\pi m$ for $m\in\mathbb Z$. At unit speed $\alpha'=k$; for a graph $y=f(x)$ the resulting unsigned curvature is $|f''|/(1+(f')^2)^{3/2}$.
- An arc on the unit sphere has $\kappa\ge1$: at unit speed $\langle r,r''\rangle=-1$.
- At a point of a smooth unit-speed curve, the squared chord has expansion $\|r(s+h)-r(s)\|^2=h^2-\kappa(s)^2h^4/12+o(h^4)$. Consequently, if all corresponding chords of one such arc are at least as long as those of another on the same interval, the first has no larger curvature at each time.

## Depends on

- [Regular branches and their tangents](branches.md)
- [Cross-product curvature](../f-ry-milnor-theorem/curvature.md)
- [One-period total curvature](../f-ry-milnor-theorem/total-curvature.md)
- [An angle lift for planar velocity](../hopf-s-umlaufsatz/is-tangent-angle-lift.md)
- [Signed curvature of a lifted tangent angle](../hopf-s-umlaufsatz/signed-curvature.md)
- [Length as the integral of speed](../../../Analysis/real-functions/multivariable-calculus/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§3A–E, pp. 28–32 (Exs. 3.2–3.6 and Obs. 3.10); Ex. 5.7, p. 50 and hint p. 191 (comparison by chords); §§6A–B, pp. 54–56, especially Cor. 6.3 (signed curvature and lifting the tangent angle).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.1, pp. 299–300 (oriented planar frame and signed curvature).
