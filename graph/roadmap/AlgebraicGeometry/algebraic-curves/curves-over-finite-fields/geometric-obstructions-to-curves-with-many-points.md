# Zeta-function and geometric obstructions to curves with many rational points

Analyzing possible Weil polynomials and Jacobians of curves with $N$ points over $\mathbb{F}_q$ rules out existence via low-degree covers and principal polarization obstructions, showing that $N_q(g)$ lies strictly below the Weil–Serre bound by at least $g/2$ for infinitely many $q$.

Let $q$ be a prime power and let $N_q(g)$ be the maximum number of $\mathbb{F}_q$-rational points on a smooth, projective, geometrically irreducible curve of genus $g \ge 1$ over $\mathbb{F}_q$. Let $m = \lfloor 2\sqrt{q} \rfloor$ denote the Serre parameter.

1. **Defect-one and defect-two obstructions:** If a curve $C/\mathbb{F}_q$ of genus $g$ satisfies $\#C(\mathbb{F}_q) = q + 1 + gm$ (defect $0$), then its Jacobian is $\mathbb{F}_q$-isogenous to $E^g$ for an elliptic curve $E/\mathbb{F}_q$ of trace $-m$. More generally, constraints on the real Weil polynomial $h_C(x) = \prod_{j=1}^g (x + \alpha_j + \bar{\alpha}_j)$ restrict the possible splitting types of $\mathrm{Jac}(C)$ into simple abelian varieties; whenever a candidate isogeny class carries no indecomposable principal polarization (e.g., via gluing obstructions between two complementary abelian subvarieties), no smooth curve with that zeta function exists.
2. **Asymptotic gap below the Weil–Serre bound:** There exists an infinite sequence of prime powers $q$ such that for every integer $g$ satisfying $0 < g < \log_2 q$,

$$
q + 1 + g\lfloor 2\sqrt{q} \rfloor - N_q(g) \ge \frac{g}{2}.
$$

In particular, for these pairs $(q, g)$, the Weil–Serre bound cannot be approached within $g/2$.

## Depends on

- [Serre's improvement to the Hasse–Weil bound](serre-improvement-to-hasse-weil-bound.md)
- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)

## Proof depends on

- [Serre's improvement to the Hasse–Weil bound](serre-improvement-to-hasse-weil-bound.md)
- [Jacobian of a smooth proper curve](../jacobians-of-curves/jacobian.md)

## Expansion

Break down into: (1) classification of totally positive algebraic integers of small trace (Smyth's theorem and real Weil polynomials); (2) Torelli / gluing obstruction for decomposing a principally polarized Jacobian $J \sim A_1 \times A_2$ along a finite group scheme of exponent dividing the resultant of their real Weil polynomials; (3) explicit construction of the infinite family of prime powers $q$ giving the $g/2$ gap below the Weil–Serre bound.

## Sources

- K. E. Lauter, "Geometric methods for improving the upper bounds on the number of rational points on algebraic curves over finite fields", *Journal of Algebraic Geometry* **10** (2001), 19–36 (with an appendix by J.-P. Serre).
- E. W. Howe and K. E. Lauter, "Improved upper bounds for the number of points on curves over finite fields", *Annales de l'Institut Fourier* **53** (2003), 1677–1737, [doi:10.5802/aif.1990](https://doi.org/10.5802/aif.1990), Theorem 1 and Corrigendum, *Annales de l'Institut Fourier* **57** (2007), 1019–1021, [doi:10.5802/aif.2284](https://doi.org/10.5802/aif.2284).
