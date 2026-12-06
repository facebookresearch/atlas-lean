# Contractible open neighbourhoods in a CW complex

Why can one do local homotopy theory at a vertex where infinitely many cells meet? Even there, for every open set $O$ containing a point $x$ of a CW complex $X$, there is an **open** set $W$ with $x\in W\subseteq O$ that contracts **inside itself** to $x$. The contraction can keep $x$ fixed. Neither a bound on dimension nor local finiteness is needed. This is more information than a nullhomotopy of an inclusion into a larger neighbourhood.

Start in the open cell containing $x$, say of dimension $d$. Its interior is open in the $d$-skeleton, even though it need not be open in $X$. In ball coordinates choose a small open ball $W_d$ about $x$ inside $O$ and contract it linearly to $x$ (in dimension zero take the vertex itself). Now suppose we have an open $W_n\subseteq O\cap X^{(n)}$ and a contraction $H_n$ of it, running from the identity to $x$.

In each new closed disk let $q$ be the characteristic map. Thicken the boundary points $u$ with $q(u)\in W_n$ by short inward radial segments $(1-t)u$, $0\le t<\epsilon(u)$. Choose the thickness continuously so that the segments stay in $q^{-1}(O)$: for example take half the smaller of $1$ and the distance from $u$ to the complement of $q^{-1}(O)$ in the disk (use $1/2$ if the complement is empty). The allowed boundary points form an open subset of the sphere; adding these collars to $W_n$ therefore gives an open $W_{n+1}$ by the attaching quotient. Its trace on the old skeleton is exactly $W_n$.

There is no need to lift $H_n$ through the attaching map. A point at depth $t$ travels radially to its boundary point during the first $t$ units of time. For the remaining time it follows $H_n$ from $q(u)$ to $x$. Explicitly, at time $s\le t$ use $q((1-t+s)u)$; at time $s\ge t$ use $H_n(q(u),(s-t)/(1-t))$. The formulas agree at $s=t$ and at depth zero give precisely $H_n$. They descend continuously: on each collar this is pasting along two closed time regions, and multiplying an attaching quotient by the locally compact interval preserves the quotient topology.

Take $W=\bigcup_{n\ge d}W_n$. Its intersections with the skeleta are open, so the CW weak topology makes $W$ open in $X$. The contractions agree on those intersections, and the same quotient-product fact gives a continuous contraction on $W\times[0,1]$. It fixes $x$ because the first contraction did. These neighbourhoods are path connected and all their loops already contract there; in particular a CW complex is locally path connected and semilocally simply connected. The argument does **not** say that a skeleton is a deformation retract of the whole complex.

## Depends on

- [CW complexes](../cw-complex.md)
- [Contractible space](contractible-space.md)

## Proof depends on

- [A quotient map times the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=82), ENS, 2009–2010, §4.4, Proposition 4.8, pp. 82–83 (skeletal neighbourhood construction).
- Allen Hatcher, [*Algebraic Topology*, Appendix, Proposition A.4, p. 522](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=531) (arbitrarily small contractible open neighbourhoods).
