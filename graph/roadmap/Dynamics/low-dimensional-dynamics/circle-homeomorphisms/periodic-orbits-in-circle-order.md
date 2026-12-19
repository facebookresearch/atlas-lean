# Periodic orbits in circle order

Let $f$ preserve orientation on $\mathbb T=\mathbb R/\mathbb Z$ and be a homeomorphism. Write $R_a(z)=z+a$. The rotation number records a displacement in turns, not a length between adjacent orbit points. For a map with rotation number $2/5$, each periodic orbit visits every second point of its five-point cycle in positive circle order. The motion in the open gaps need not be periodic.

## Proof depends on

- [Rational Rotation Periodic Orbits](../translation-number-rat-iff-and-periodic.md)
- [Cyclic order of a rational periodic orbit](cyclic-order-of-a-rational-periodic-orbit.md)
- [Lift criterion for conjugacy to a rational rotation](lift-criterion-for-conjugacy-to-a-rational-rotation.md)

## Expansion


- Define $\rho(f)$ as the class of the real translation number $t$ of a lift $F$. Such lifts are strictly increasing and satisfy $F(x+1)=F(x)+1$; replacing $F$ by $F+k$, $k\in\mathbb Z$, adds $nk$ to its $n$th iterate and hence $k$ to $t$.
- Prove that periodic points exist exactly when $\rho(f)$ is rational. For $\rho(f)=[p/q]$ in lowest terms, $q>0$, choose $F$ with real drift $p/q$. The periodic points are exactly the projections of the solutions of $F^q(x)=x+p$, and each has least period $q$.
- Label a periodic orbit $z_0,\ldots,z_{q-1}$ in positive circle order. Then $f(z_i)=z_{i+p\bmod q}$. Indeed, on the ordered sequence of all lifts of these points, $F$ shifts the index by a constant; $q$ such shifts move a point by $p$ full turns.
- With the same rational angle, there is an orientation-preserving conjugacy to $R_{[p/q]}$ exactly when $f^q$ is the identity on the whole circle, or equivalently $F^q(x)=x+p$ for **every** real $x$. For $q>1$ a parametrisation on one gap of a periodic orbit extends round all the gaps by iteration. For $q=1$, having a fixed point gives rotation number zero; conjugacy to $R_0$ requires every point to be fixed.
- Under a change of coordinates by any circle homeomorphism $u$, the new angle is $\rho(ufu^{-1})=\deg(u)\rho(f)$. Reflection negates the lifted displacement; composing with reflection reduces the reversing case to the preserving one. Thus rigid rotations are conjugate by an arbitrary homeomorphism precisely for angles equal up to sign, and by a positive one precisely for equal angles.

[Rational Rotation Periodic Orbits](../translation-number-rat-iff-and-periodic.md) gives the existence of periodic points. [Cyclic order of a rational periodic orbit](cyclic-order-of-a-rational-periodic-orbit.md) gives their least period and order of visits, while the [Lift criterion for conjugacy to a rational rotation](lift-criterion-for-conjugacy-to-a-rational-rotation.md) distinguishes return on one orbit from return on the whole circle. The remaining proof dependency is the sign change under orientation-reversing conjugacy, used to classify conjugacies between rigid rotations.

## Depends on

- [Rotation number of a lift](../linearization-of-circle-diffeomorphisms/has-rotation-number.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, Propositions 9.1 and 9.3, pp. 207–211; E.70, p. 211 and pp. 219–220. The signed formula uses reflection in addition to Proposition 9.3. The period-one case above distinguishes a fixed point from the identity, unlike the aside on p. 219.
- Université Paris-Saclay, [*Systèmes dynamiques*, TD 1 (English version)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD1SysDyn2024_en.pdf), M2, 2024–25, exercise 5, p. 2.
