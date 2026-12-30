# Fuchsian equations with prescribed monodromy

Let $\Sigma$ be a finite subset of the Riemann sphere $\mathbb{P}^1$ and let

$$\rho \colon \pi_1(\mathbb{P}^1 \setminus \Sigma) \to \mathrm{GL}_n(\mathbb{C})$$

be a representation of the fundamental group of its complement. Then there is a linear differential equation

$$y^{(n)} + a_1(z)\, y^{(n-1)} + \dots + a_n(z)\, y = 0$$

with rational functions $a_1, \dots, a_n$ as coefficients such that:

1. every singular point of the equation is regular, that is, the equation is Fuchsian;
2. at every singular point outside $\Sigma$ the monodromy is trivial, so that the monodromy of the equation is a representation of $\pi_1(\mathbb{P}^1 \setminus \Sigma)$ on its $n$-dimensional space of solutions;
3. this representation is isomorphic to $\rho$.

Here a singular point $a$ is *regular* when all solutions have at most polynomial growth near $a$. By Fuchs's criterion this holds at a point $a \in \mathbb{C}$ exactly when each $a_i$ has a pole of order at most $i$ at $a$. The singular points outside $\Sigma$ are called *apparent*. They cannot be avoided in general: a Fuchsian equation of order $n$ with $s$ singular points depends on $\tfrac{n}{2}(ns + s - 2n)$ parameters, while the representations of dimension $n$ of $\pi_1(\mathbb{P}^1 \setminus \Sigma)$, up to isomorphism, depend on $n^2(s - 2) + 1$ parameters when $\Sigma$ has $s$ points, and the second number is the larger one as soon as $n \ge 2$ and $n(s - 2) > 2$.

**Proof.** The representation $\rho$ is the monodromy of a system $y' = A(z) y$ of rank $n$, with $A$ rational, whose singular points are regular and lie in $\Sigma$. A cyclic vector for the corresponding connection, in a suitable meromorphic basis, turns the system into a single equation of order $n$ with the same monodromy and with regular singular points. The coefficients of the equation may have poles where the system is holomorphic, and these are the apparent singular points.

## Proof depends on

- [Regular singular essentially surjective](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-riemann-hilbert/regular-singular-essentially-surjective.md)

## Expansion

This page is still to be broken down. A good expansion has definition pages for the monodromy representation of a linear differential equation or system on the complement of a finite set in the Riemann sphere and for regular and apparent singular points, a statement page for the cyclic vector lemma, and relates the systems with regular singular points used here to the connections of the page linked above.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 21, pp. 470–471. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Beauville, *Monodromie des systèmes différentiels linéaires à pôles simples sur la sphère de Riemann [d'après A. Bolibruch]*, Séminaire Bourbaki 1992–1993, exposé 765, Astérisque 216 (1993), 103–119: Section 6, parts a), c) and d), pp. 116–117. Part d) gives the statement as the positive answer to Hilbert's twenty-first problem, with the remark that the context of the problem allows apparent singular points, and part c) gives the count of parameters (read in the journal's scan).
- J. Plemelj, *Riemannsche Funktionenscharen mit gegebener Monodromiegruppe*, Monatsh. Math. Phys. 19 (1908), 211–245.
- P. Deligne, *Équations différentielles à points singuliers réguliers*, Lecture Notes in Mathematics 163, Springer, 1970; Beauville cites its Lemma 1.3, p. 42, for the cyclic vector.
