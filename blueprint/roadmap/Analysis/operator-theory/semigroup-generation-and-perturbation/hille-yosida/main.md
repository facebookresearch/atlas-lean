# Hille–Yosida generation with an exponential growth bound

Let $X$ be a Banach space over $\mathbb R$ or $\mathbb C$, $M\ge1$, and $\omega\in\mathbb R$.
A $C_0$ semigroup is a family of bounded linear operators $T(t)$, $t\ge0$, with
$T(0)=I$, $T(s+t)=T(s)T(t)$ and norm-continuous orbits $t\mapsto T(t)x$ for each $x$.
Its generator is $Ax=\lim_{h\downarrow0}(T(h)x-x)/h$ on the vectors for which this norm limit
exists.

A densely defined closed linear operator $A:D(A)\subseteq X\to X$ generates a unique
$C_0$ semigroup satisfying $\|T(t)\|\le M e^{\omega t}$ if and only if, for every real
$\lambda>\omega$, the map $\lambda I-A:D(A)\to X$ is bijective, its inverse is bounded
as an operator $R(\lambda,A):X\to X$, and

$$\|R(\lambda,A)^n\|\le\frac{M}{(\lambda-\omega)^n}\quad(n\ge1).$$

The inverse has range in $D(A)$. There is no separability assumption, and $\omega$ may be
negative. The condition on all resolvent powers is part of the assertion.

## Idea

Resolvents give bounded approximations to an unbounded generator. Uniform power estimates
control the approximating exponentials and allow their limits to form a strongly continuous
semigroup with the stated growth bound.

## Depends on

- [Normed vector spaces](../../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Integral identities for semigroup generators](../../integral-identities-for-semigroup-generators.md)

## Expansion

Separate the general semigroup and generator definitions, density and closedness,
resolvents and their Laplace formula, Yosida approximants, and both directions of generation.
Show how exponential shifts and equivalent norms recover the contraction setting, and
transfer the estimates back to the original norm.

## Sources

- Klaus-Jochen Engel and Rainer Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
- Amnon Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*.
