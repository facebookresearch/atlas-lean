# Profiles with prescribed or bounded curvature

Prescribing Gaussian curvature $K(s)$ gives the radius equation $r''+K(s)r=0$ in meridian arclength. A positive solution is not yet a surface: the missing height must also satisfy the unit-speed constraint. In contrast, when height $z$ itself is the parameter, convexity of the radius graph decides the sign of $K$.

## Expansion

- For the smooth positive radius $r=f(z)$ on an interval, take the normal pointing radially inward when $f'=0$, with negative radial component throughout. The parallel and meridian bends are $1/(f\sqrt{1+f'^2})$ and $-f''/(1+f'^2)^{3/2}$; primes here are **height** derivatives. Hence $K=-f''/[f(1+f'^2)^2]$. Nonpositive curvature throughout is equivalent to convexity of $f$, and identically zero curvature to $f$ being affine (a cylinder or part of a cone).
- With $f(z)=a\sin z$, $a>0$ and $0<z<\pi$, the spindle has $K=(1+a^2\cos^2 z)^{-2}\le1$, with equality at the widest parallel. The endpoints are not included.
- With $f(z)=\cosh z$ the principal values are $\pm1/\cosh^2 z$; their sum vanishes. Thus this catenoid is minimal even though neither principal value vanishes.
- In arclength $s$, $K=-1$ is equivalent to $r''=r$ on a regular band. The tractrix branch $r=e^{-s}$, $s>0$, admits $h'=\sqrt{1-e^{-2s}}$ and generates a pseudospherical patch. This is not a complete smooth surface of curvature $-1$ obtained by continuing through its rim.
- A sphere of radius $R>0$ off its poles has $r=R\cos(s/R)$, $h=R\sin(s/R)$ for $|s|<\pi R/2$. With the cross-product normal both bends are $1/R$, so $K=1/R^2$. On a cylinder with $r=R$ and $h=s$ only the parallel bend remains, giving $K=0$.
- For $a>0$ the arclength radius $r=a\cos s$ gives $K=1$ with $h'=\sqrt{1-a^2\sin^2 s}$. The open branch through $0$ with $r,h'>0$ is $|s|<\pi/2$ for $a\le1$, and $|s|<\arcsin(1/a)$ for $a>1$. At $s=0$ the principal values in the parallel and meridian directions are $1/a$ and $a$.
- At $a=1$ the band is part of the unit sphere (up to translation). For $a$ near $1$, keeping $s$ fixed and replacing the spherical longitude $\lambda$ by $\phi=\lambda/a$ preserves the metric on a common small disc about an equatorial point: $a^2\cos^2 s\,d\phi^2=\cos^2 s\,d\lambda^2$. With $h(0)=0$ the embeddings vary smoothly with $a$ and are not congruent to the spherical disc for $a\ne1$, by their unequal bends at its centre. The change of longitude is local, not an identification of the full circles.

## Depends on

- [Bending along the two coordinate curves](principal-bends.md)
- [Pointwise pullback of a metric in coordinates](../../riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), v7, §§11B–C, Exercises 11.7(c), 11.8, 11.10–11.11, pp. 100–101; §13A, Exercise 13.1, p. 110; §18G, Exercises 18.13–18.14, p. 160 and semisolution p. 204. The cosine band uses **arclength**, unlike the sine graph in 11.10.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §§8.4.1–2, pp. 329, 331–332 (spherical meridian and profile curvature formula).
