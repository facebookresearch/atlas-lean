# Rasmussen's s-invariant of positive torus knots

For any coprime positive integers $p, q \ge 1$, the positive $(p, q)$-torus knot $T_{p,q}$ has exact Rasmussen invariant $s(T_{p,q}) = (p - 1)(q - 1)$.

**Theorem (Rasmussen 2010, Section 5.2).** Let $p, q \ge 1$ be coprime positive integers ($\gcd(p, q) = 1$), and let $T_{p,q}$ be the positive $(p, q)$-torus knot, realized smoothly by the $xy$-plane mirror reflection $t \mapsto ((2 + \cos qt)\cos pt, (2 + \cos qt)\sin pt, -\sin qt)$ of the standard $(p, q)$-torus curve (whose unreflected $xy$-projection has negative crossings) and combinatorially as the closure of the positive $p$-strand braid

$$
\beta_{p,q} = (\sigma_1 \sigma_2 \cdots \sigma_{p-1})^q \in B_p.
$$

Then:

$$
s(T_{p,q}) = (p - 1)(q - 1).
$$

For the standard braid-closure diagram $D_{p,q}$ of $\beta_{p,q}$: every crossing is positive ($n_-(D_{p,q}) = 0$), the crossing count is $c(D_{p,q}) = (p - 1)q$, and smoothing all crossings in the oriented ($0$-)way leaves the $p$ parallel closed braid strands, so $O(D_{p,q}) = p$. Applying Rasmussen's formula for positive knot diagrams gives

$$
s(T_{p,q}) = c(D_{p,q}) - O(D_{p,q}) + 1 = (p - 1)q - p + 1 = (p - 1)(q - 1).
$$

For the boundary cases $p = 1$ or $q = 1$, $T_{p,q}$ is the unknot and $(p-1)(q-1) = 0 = s(U)$. By mirror symmetry, the negative torus knot $T_{p, -q} = \overline{T_{p,q}}$ satisfies $s(T_{p,-q}) = -(p - 1)(q - 1)$.

## Depends on

- [Standard torus curve](../distortion-of-knots/standard-torus-curve.md)
- [Reflection in the $xy$-plane](../knots-links-and-ambient-isotopy/reflect-z.md)
- [Polyline closure of a braid word](../knots-links-and-ambient-isotopy/braid-closure.md)
- [Rasmussen's s-invariant for positive knot diagrams](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-positive-diagrams.md)

## Proof depends on

- [Rasmussen's s-invariant for positive knot diagrams](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-positive-diagrams.md)
- [Polyline closure of a braid word](../knots-links-and-ambient-isotopy/braid-closure.md)

## Sources

- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 5.2, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
