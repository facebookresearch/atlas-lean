# Straight coordinates on a rank-one patch

Let $X(u,v)$ be a smooth oriented regular chart on an open rectangle. Assume throughout it that $SX_u=0$ and $SX_v=kX_v$ for $S=-dN$, with $k$ nowhere zero. These are assumptions on the whole patch, not just on a point where $K=0$. At a point where $S=0$ every tangent vector is in the kernel: there is no distinguished ruling direction from $S$ there.

## Expansion

- Put $U=X_u/|X_u|$ and $V=X_v/|X_v|$. The distinct principal values give $U\perp V$. In this frame $N_u=0$ and $N_v=-kX_v\ne0$, so $N$ depends on $v$ alone and $V$ is, up to a constant sign, its normalised $v$-derivative.
- Both $V$ and $U$ are constant as ambient vectors when $v$ is held fixed: $U$ is one of the two unit vectors perpendicular to $N,V$, with continuous choice of sign. Each $u$-curve therefore traces a straight interval, and $X_{uu}$ is parallel to $X_u$ even before reparametrisation.
- Since $X_u\cdot X_v=0$ and $X_{uu}\cdot X_v=0$, differentiating the first identity in $u$ gives $\partial_v |X_u|^2=0$. Consequently if $|X_u(u,v_0)|=1$ for every $u$ at one $v_0$, the same unit speed holds throughout the rectangle.
- With this normalisation $X_{uu}=0$. Fixing $u_0$, write $X(u,v)=X(u_0,v)+(u-u_0)U(v)$; the transverse velocity $X_v$ is then affine in $u$. Since $X_v=-N_v/k$ and $N_v$ is fixed and nonzero on each such line, $1/k$ is affine (possibly constant) in its arclength coordinate $u$.

## Depends on

- [The signed normal derivative and the determinant test on a ruling](ruled-patches.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=97), v7, §10D, Exercise 10.12(a)–(d), p. 97, and semisolutions p. 196. The unit-speed hypothesis is used for the affine parameter, not to obtain the direction of the straight segments.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=333), 2025–26, §8.4, pp. 333–335 (zero determinant versus vanishing of the entire second form).
