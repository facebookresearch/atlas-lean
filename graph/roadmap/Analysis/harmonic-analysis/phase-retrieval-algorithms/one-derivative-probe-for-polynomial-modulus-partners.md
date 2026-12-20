# One derivative probe for polynomial modulus partners

Let $P$ be a complex polynomial of degree at most $N$, with $N\ge1$ known. The angles are labeled: the data are functions of $\theta$, not known only up to a rotation of the circle. Suppose its entire boundary intensity $R(\theta)=|P(e^{i\theta})|^2$ is given. Then **one** more reading $|P'(\xi)|^2$ at a point $\xi$ of the unit circle chosen using $R$ alone determines $P$ up to a constant factor of modulus one. The point can be chosen in any prescribed nonempty open arc of the unit circle. Here $P'$ is the complex derivative, not the derivative of the measured real intensity.

**Number of candidates and exceptional probes.** Call a polynomial of degree at most $N$ with boundary intensity $R$ a candidate; two candidates count as the same, or equal up to phase, when one is a constant multiple of modulus one of the other. For nonzero $R$ write $R(\theta)=\sum_jc_je^{ij\theta}$, let $d$ be its trigonometric degree, the largest $|j|$ with $c_j\ne0$, and regard $R$ also as the Laurent polynomial $R(z)=\sum_jc_jz^j$ in $z=e^{i\theta}$. Form $H(z)=z^d R(z)$. Group its off-circle roots into pairs $\{r,1/\bar r\}$, and write $m_j$ for the common multiplicity of each member of pair $j$. The number of candidates up to phase is exactly

$$K=(N-d+1)\prod_j(m_j+1),$$

where an empty product is $1$.

Unit-circle roots have even multiplicity in $H$ and give no choice. For $R=0$ the only candidate is zero. If $K=1$ no derivative reading is needed. Otherwise at most $(2N-2)\binom K2$ angles fail to separate all candidates. In contrast, **any prescribed list of fewer than $N$ derivative probes at points of the unit circle** can fail for some first intensity, even when that intensity is known everywhere. These assertions do not claim that $N$ fixed probes suffice.

**Range of two complete profiles.** Suppose instead that real functions $R,S$ are proposed as $|P|^2,|P'|^2$ on the circle. First require nonnegative trigonometric polynomials of degrees at most $N,N-1$, respectively, allowing the zero function. If $S\equiv0$, the precise further condition is that $R$ be constant. If $S\not\equiv0$, require $R\not\equiv0$ and apply the following tests; a dot denotes differentiation in the angle, so $\dot R$ is again a Laurent polynomial.

1. $RS-(\dot R/2)^2$ must be the square of a trigonometric polynomial $J$ of degree at most $N$, real-valued on the circle and having strictly positive mean (constant Fourier coefficient). There is at most one such $J$.
2. Reduce the following to a rational function of $z$:

    $$L(z)=\frac{J(z)-i\dot R(z)/2}{zR(z)}.$$

    It must have zero polynomial part at infinity. Every finite pole, including zero if present, must be simple with a positive integer residue, and the sum of the residues must not exceed $N$.

These conditions are necessary and sufficient. When they hold, the finite poles and their residues are exactly the roots and multiplicities of $P$. A single intensity value where $R>0$ fixes the remaining scale up to phase.

## Depends on

- [Phase retrieval problem and quotient metric](../phase-retrieval/phase-retrieval-problem-and-quotient-metric.md): candidates are counted up to a constant factor of modulus one.
- [Trigonometric polynomials](../fourier-series/trigonometric-polynomials-with-real-roots/trig-poly.md): here a trigonometric polynomial of degree $d$ may have modes $-d,\ldots,d$. Multiplying its Laurent polynomial in $z=e^{i\theta}$ by $z^d$ gives the linked one-sided form.
- [Partial fraction decomposition over $\mathbb{C}$](../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md): the polynomial part at infinity, the finite poles and the residues of the rational function $L$ in the range test.

## Proof depends on

- [Fourier correlation series of a continuous function on the circle](../fourier-series/fourier-coefficients/fourier-coefficients-of-products-on-the-circle/circle-correlation-has-sum.md)
- [Partial fraction decomposition over $\mathbb{C}$](../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

A good expansion links:

- The factorization $H=AA^*$, with $A$ the polynomial $P$ stripped of its factor $z^{k_0}$ and $A^*=z^d\tilde A$, and the multiplicity relation $\operatorname{mult}_H(w)=\operatorname{mult}_A(w)+\operatorname{mult}_A(1/\bar w)$.
- The count $K=(N-d+1)\prod_j(m_j+1)$ of candidates up to phase, with each candidate built from the choice of a power of $z$ and a split of each root pair.
- The identity $RS-(\dot R/2)^2=J_P^2$ with $J_P=\operatorname{Re}(\bar P\,zP')$ on the circle, whose mean is $\sum_kk|a_k|^2$.
- The identity $L=P'/P$, so the poles and residues of $L$ are the roots and multiplicities of $P$.
- Sufficiency of the two tests: a polynomial built from the poles and residues of $L$ realizes $(R,S)$ after scaling.
- Two candidates that are not phase multiples have different derivative intensities, which agree at no more than $2N-2$ angles.
- The pair $A$ and $zA$, with $A$ vanishing at fewer than $N$ prescribed probes, which share their intensity and their derivative readings there.
- [Partial fraction decomposition over $\mathbb{C}$](../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Fourier correlation series of a continuous function on the circle](../fourier-series/fourier-coefficients/fourier-coefficients-of-products-on-the-circle/circle-correlation-has-sum.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.19) and (4.5.21)–(4.5.22), printed p. 162, for the complex Fourier coefficients of a periodic function, used here for the coefficients $c_j$ of $R$ and for the mean of $J$. The main result is derived here.
