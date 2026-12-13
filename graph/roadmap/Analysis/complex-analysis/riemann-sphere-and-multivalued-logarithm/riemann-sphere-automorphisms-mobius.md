# Automorphisms of the Riemann sphere are Möbius transformations

The biholomorphic automorphisms of the Riemann sphere $\widehat{\mathbb{C}}=\mathbb{C}\cup\{\infty\}$ are exactly the Möbius transformations $z\mapsto(az+b)/(cz+d)$ with $a,b,c,d\in\mathbb{C}$ and $ad-bc\ne0$. They form a group isomorphic to $\mathrm{PSL}(2,\mathbb{C})=\mathrm{SL}(2,\mathbb{C})/\{\pm I\}$.

Here $\widehat{\mathbb{C}}$ carries the complex structure given by the two charts $z\mapsto z$ on $\mathbb{C}$ and $z\mapsto1/z$ on $\widehat{\mathbb{C}}\setminus\{0\}$, with $1/\infty=0$. A biholomorphic automorphism is a bijection $T:\widehat{\mathbb{C}}\to\widehat{\mathbb{C}}$ such that $T$ and $T^{-1}$ are holomorphic in these charts. For an invertible complex matrix

$$
M=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad ad-bc\ne0,
$$

the Möbius transformation $T_M$ is $T_M(z)=(az+b)/(cz+d)$ for $z\in\mathbb{C}$ with $cz+d\ne0$; if $c\ne0$ then $T_M(-d/c)=\infty$ and $T_M(\infty)=a/c$, and if $c=0$ then $T_M(\infty)=\infty$. The theorem states:

1. each $T_M$ is a biholomorphic automorphism of $\widehat{\mathbb{C}}$, and $T_M\circ T_N=T_{MN}$, $T_I=\mathrm{id}$;
2. every biholomorphic automorphism of $\widehat{\mathbb{C}}$ equals $T_M$ for some $M\in\mathrm{GL}(2,\mathbb{C})$;
3. $T_M=T_N$ if and only if $N=\lambda M$ for some $\lambda\in\mathbb{C}\setminus\{0\}$.

Hence $M\mapsto T_M$ is a surjective group homomorphism from $\mathrm{GL}(2,\mathbb{C})$ onto $\operatorname{Aut}(\widehat{\mathbb{C}})$ whose kernel is the group of nonzero scalar matrices. Its restriction to $\mathrm{SL}(2,\mathbb{C})$ is still surjective, since $M/\sqrt{\det M}$ has determinant $1$, and has kernel $\{I,-I\}$. Therefore

$$
\operatorname{Aut}(\widehat{\mathbb{C}})\cong\mathrm{PGL}(2,\mathbb{C})\cong\mathrm{PSL}(2,\mathbb{C}).
$$

## Depends on

- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Atlas eq](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/atlas-eq.md): the two charts of the Riemann sphere.
- [The group PSL(2, C)](../../../Geometry/geometric-group-theory/lattices-and-rigidity/surface-subgroups-of-kleinian-groups/psl2-c.md)

## Proof depends on

- [Meromorphic functions on the Riemann sphere are rational](../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/exists-polynomial-eventually-eq-div.md)
- [A bijective holomorphic map of one-dimensional complex manifolds is biholomorphic](../geometric-function-theory/injective-holomorphic-maps/exists-homeomorph-of-bijective.md)
- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Related topics

- [Möbius transformations and the Riemann sphere](../mobius-transformations/README.md) — [a Möbius transformation is a bijection of the extended complex plane](../mobius-transformations/mobius-transformation-of-the-extended-plane.md), extending linear fractional transformations to $\widehat{\mathbb{C}}$.
- [The projective line is the one-point compactification](../../../Geometry/affine-and-projective-geometry/projective-line/one-point-compactification/homeomorph-projectivization.md) — $\widehat{\mathbb{C}}$ as the complex projective line, on which $\mathrm{GL}(2,\mathbb{C})$ acts linearly.
- [A Möbius map from the unit disk onto the upper half-plane](../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md)
- [Frequency splitting on the Riemann sphere](../../distributions/sato-hyperfunctions-and-frequency-splitting/riemann-sphere-frequency-splitting.md)

## Sources

- Gareth A. Jones and David Singerman, *Complex Functions: An Algebraic and Geometric Viewpoint*, Cambridge University Press, 1987 (Möbius transformations and the automorphisms of the Riemann sphere).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §8.3.
