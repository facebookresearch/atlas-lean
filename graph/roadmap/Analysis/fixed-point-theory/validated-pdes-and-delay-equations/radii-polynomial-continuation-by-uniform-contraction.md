# Radii-polynomial continuation of solution curves by uniform contraction

For an equation $F(x, \lambda) = 0$ on an arbitrary Banach space $X$ with a single norm, if one radii polynomial built from four operator bounds along the segment joining two approximate solutions is negative at some radius, then the parameter-dependent equation has a smooth curve of true solutions inside the tube of that radius around the segment, and no other solutions in it.

**Theorem (Lessard, Theorem 2.6).** Let $X$ and $Y$ be Banach spaces, let $k \in \{1, 2, \dots, \infty\}$, and let $F \in C^k(X \times \mathbb R, Y)$. Fix $(\bar x_0, \lambda_0), (\bar x_1, \lambda_1) \in X \times \mathbb R$ and, for $s \in [0, 1]$, the predictors $\bar x_s := (1 - s) \bar x_0 + s \bar x_1$ and $\lambda_s := (1 - s) \lambda_0 + s \lambda_1$. Write $B_r(x) := \{y \in X : \|y - x\|_X \le r\}$. Let $A^\dagger : X \to Y$ and $A : Y \to X$ be bounded linear operators with $A$ injective. Let $r_0 > 0$ and let $Y_0, Z_0, Z_1, Z_2 \ge 0$ satisfy

$$
\|A F(\bar x_s, \lambda_s)\|_X \le Y_0, \qquad \|I - A A^\dagger\| \le Z_0, \qquad \|A [D_x F(\bar x_0, \lambda_0) - A^\dagger]\| \le Z_1
$$

for every $s \in [0, 1]$, and

$$
\|A [D_x F(\bar x_s + b, \lambda_s) - D_x F(\bar x_0, \lambda_0)]\| \le Z_2 \qquad \text{for all } b \in B_{r_0}(0) \text{ and } s \in [0, 1],
$$

with operator norms on $X$. If the radii polynomial value

$$
p(r_0) := Z_2 r_0 + (Z_1 + Z_0 - 1) r_0 + Y_0
$$

is negative, then there is a $C^k$ map $\tilde x : [0, 1] \to X$ with $\tilde x(s) \in B_{r_0}(\bar x_s)$ and $F(\tilde x(s), \lambda_s) = 0$ for every $s \in [0, 1]$, and for each $s$ the point $\tilde x(s)$ is the only zero of $F(\cdot, \lambda_s)$ in $B_{r_0}(\bar x_s)$.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Smooth dependence of the fixed point of a uniform contraction](uniform-contraction-smooth-parameter-dependence.md)

## Remarks

The source's claims beyond the statement above. In the source $Z_2 = Z_2(r)$ is a bound valid on $B_r(0)$, so $p(r) = Z_2(r) r + (Z_1 + Z_0 - 1) r + Y_0$ is a polynomial in $r$ when the nonlinearity is polynomial. The proof applies the uniform contraction theorem (Theorem 2.5, credited to Chicone's textbook) to $T(x, s) = x - A F(x, \lambda_s)$, whose derivative in $x$ has norm at most $Z_0 + Z_1 + Z_2 < 1$ on each ball. Existence and uniqueness for each fixed $s$ follow from the contraction principle alone; the $C^k$ regularity of $s \mapsto \tilde x(s)$ rests on the [smooth dependence of the fixed point of a uniform contraction](uniform-contraction-smooth-parameter-dependence.md) on its parameter (Theorem 2.5). Lemma 2.7 glues consecutive segments into a global $C^k$ solution curve, and Section 3.1 applies the method to a delayed van der Pol equation, called Nussbaum's equation (Eq. (20)), by writing its periodic solutions as zeros of a Fourier coefficient map in the weighted space $\ell^1_\nu$ (Lemma 3.5), and proves $C^\infty$ branches of symmetric periodic solutions over explicit parameter ranges (Theorems 3.10 and 3.11). Without the parameter, the corresponding statement is the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md).

## Sources

- J.-P. Lessard, *Continuation of solutions and studying delay differential equations via rigorous numerics*, in *Rigorous Numerics in Dynamics*, Proc. Sympos. Appl. Math. 74, Amer. Math. Soc., Providence, RI (2018), 81–122, [DOI:10.1090/psapm/074/03](https://doi.org/10.1090/psapm/074/03); locators as in the undated author's lecture-notes version read, *Delay differential equations and continuation*, [author copy](https://www.math.mcgill.ca/jplessard/papers/AMS_notes_lessard.pdf), whose numbering may differ from the published chapter: Section 2.2, Theorems 2.3 and 2.5; Section 2.3, Eqs. (5)–(11), Theorem 2.6 and Lemma 2.7; Section 3.1, Lemma 3.5 and Theorems 3.10–3.11.
