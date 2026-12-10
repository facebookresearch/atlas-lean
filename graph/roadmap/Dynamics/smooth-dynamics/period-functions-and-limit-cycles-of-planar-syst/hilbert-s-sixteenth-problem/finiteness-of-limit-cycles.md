# Finiteness of limit cycles of polynomial vector fields

Let $P$ and $Q$ be polynomials in two variables with real coefficients. The vector field $V = (P, Q)$ on $\mathbb{R}^2$, that is, the system

$$\frac{dx}{dt} = P(x, y), \qquad \frac{dy}{dt} = Q(x, y),$$

has only finitely many [limit cycles](limit-cycle.md).

The theorem is a consequence of the answer to Dulac's problem. Let $F$ be an oriented foliation of a real analytic surface that is defined locally by analytic vector fields with isolated singular points. A *polycycle* of $F$ is a finite union of singular points and leaves of $F$ that is compact and connected and has a one-sided return map. The answer to Dulac's problem is that a polycycle is not a limit of limit cycles: if its return map is not the identity, then the fixed point of the return map on the polycycle is isolated. A polynomial vector field on $\mathbb{R}^2$ extends, by compactification, to such a foliation of the closed disc, and by the Poincaré–Bendixson theorem the limit cycles of a foliation of this kind can accumulate only on a polycycle. Since the disc is compact, there are finitely many limit cycles.

Dulac published the theorem in 1923 with a proof that was found to be incomplete in the 1970s. Ilyashenko and Écalle gave proofs, by different methods.

## Depends on

- [Limit cycle of a planar vector field](limit-cycle.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

This page is still to be broken down. A good expansion has definition pages for singular analytic foliations of surfaces, for polycycles and their return maps and for the compactification of a polynomial vector field of the plane, a statement page for the theorem that a polycycle is not a limit of limit cycles, and a statement page for the reduction of the finiteness theorem to it. The proofs of the non-accumulation theorem are long, and their own breakdown follows the monographs cited below.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 16, pp. 464–465. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- Yu. S. Il'yashenko, *Finiteness Theorems for Limit Cycles*, Translations of Mathematical Monographs 94, Amer. Math. Soc., 1991.
- J. Écalle, *Introduction aux fonctions analysables et preuve constructive de la conjecture de Dulac*, Actualités Mathématiques, Hermann, Paris, 1992.
- J.-C. Yoccoz, *Non-accumulation de cycles limites*, Séminaire Bourbaki 1987–1988, exposé 690, Astérisque 161–162 (1988), 87–103: the finiteness statement and the history of Dulac's proof in the Introduction, p. 87, and Dulac's problem with the reduction to it in Section 1, pp. 87–88 (read in the journal's scan).
- H. Dulac, *Sur les cycles limites*, Bull. Soc. Math. France 51 (1923), 45–188.
