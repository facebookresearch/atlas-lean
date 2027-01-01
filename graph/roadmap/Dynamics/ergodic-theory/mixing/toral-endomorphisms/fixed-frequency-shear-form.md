# Integral shear form for a fixed frequency collision

Let $u,v\in\mathbb Z^2$ be nonzero columns, and let $d_u=\gcd(|u_1|,|u_2|)$ and $d_v=\gcd(|v_1|,|v_2|)$ be their positive coordinate gcds. Write $\mathrm{SL}_2(\mathbb Z)$ for the $2\times2$ integer matrices of determinant one. There is no $M\in\mathrm{SL}_2(\mathbb Z)$ with $M^{\mathsf T}u=v$ unless $d_u=d_v$. If $d_u=d_v=d$, there exist $C,D\in\mathrm{SL}_2(\mathbb Z)$ with first columns $u/d$ and $v/d$, respectively. For any such $C,D$, put $H=(DC^{-1})^{\mathsf T}$ and $K=(DE_{12}C^{-1})^{\mathsf T}$, where $E_{12}$ has entry $1$ in row $1$, column $2$, and zeros elsewhere. Then $H$ has determinant one, $K$ is integral of rank one, and

$$
\{M\in\mathrm{SL}_2(\mathbb Z):M^{\mathsf T}u=v\}=\{H+sK:s\in\mathbb Z\}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, Université Paris-Saclay M2 lecture notes, 2026–27 preliminary version, [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), §14.2, solution of Exercise E.110 C(3), p. 414, the reduction using the stabilizer of the first basis vector.
