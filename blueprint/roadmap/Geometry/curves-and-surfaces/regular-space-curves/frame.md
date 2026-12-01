# The frame of a bending arc

Where a smooth curve bends, its tangent and its direction of bending select a plane. In oriented Euclidean three-space a choice of their order also selects a side of that plane. Following this frame along the curve separates bending within the plane from rotation of the plane itself. The latter has a sign: here positive torsion means that the principal normal turns towards the binormal.

## Expansion

- At unit speed with $\kappa>0$, set $T=r'$, $N=T'/\kappa$ and $B=T\times N$. These vectors form a positive orthonormal frame. At a zero of curvature, normalising $T'$ does not determine $N$.
- At $s$ the plane through $r(s)$ normal to $B(s)$ is the unique plane from which $r(s+h)$ has distance $o(h^2)$ as $h\to0$.
- In that plane the circle centred at $r+N/\kappa$ with radius $1/\kappa$, traversed at unit speed with the given initial tangent, matches the curve through its second derivative at the contact point.
- The signed torsion $\tau=\langle N',B\rangle$ gives the arc-length equations $T'=\kappa N$, $N'=-\kappa T+\tau B$ and $B'=-\tau N$; thus the speed of the binormal is $|\tau|$.
- With derivatives instead taken in a regular time variable, $B=(r'\times r'')/\|r'\times r''\|$ and $\tau=\langle r'\times r'',r'''\rangle/\|r'\times r''\|^2$ wherever $r',r''$ are independent.
- On a connected arc with $\kappa>0$, identically zero torsion is equivalent to containment in one fixed affine plane: the binormal is constant in that case.
- Offsetting a unit-speed arc by one unit along $B$ gives a curve of speed $\sqrt{1+\tau^2}$. On a compact arc its length cannot decrease.
- For the test curve $(t,t^2,t^3)$ put $q=1+9t^2+9t^4$. Its curvature is $2\sqrt q/(1+4t^2+9t^4)^{3/2}$ and its torsion is $3/q$; in particular the chosen sign is positive at the origin.

## Depends on

- [Bending vector and spherical tangent](bending.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§5A–C, pp. 47–50, especially Exs. 5.3–5.6 (frame, torsion convention and test curves).
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), 2025–26, §8.1.2, pp. 302–305 (frame and contact circle). Paulin's equation (35) uses $B'=T_c N$, so his $T_c$ is $-\tau$ in the convention above; the determinant formula on p. 305 has the corresponding minus sign.
