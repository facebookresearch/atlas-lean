# Recurrence coefficients for a positive generalized Charlier bi-lattice

Take real $a>0$, $0<\beta<2$ and $c_1,c_2>0$, and put $t=c_2/c_1$. Define the weight function on the lattice points by

$$
w(x)=\frac{\Gamma(\beta)\,a^x}{\Gamma(\beta+x)\,\Gamma(x+1)}.
$$

For each $k=0,1,2,\ldots$, place mass $c_1w(k)$ at $k$ and mass $c_2w(k+1-\beta)$ at $k+1-\beta$, adding the contributions if the lattices coincide. Let $R_n$ be the monic degree-$n$ polynomials for which, whenever $m\ne n$,

$$
c_1\sum_{k\ge0}R_n(k)R_m(k)w(k)+c_2\sum_{k\ge0}R_n(k+1-\beta)R_m(k+1-\beta)w(k+1-\beta)=0.
$$

With $R_{-1}=0$ and $R_0=1$, write the recurrence in the form

$$
xR_n(x)=R_{n+1}(x)+b_n R_n(x)+r_n R_{n-1}(x)\qquad(n\ge0),
$$

where $r_n$ is the squared recurrence coefficient (denoted $\widetilde a_n^2$ in the source). Then

$$
\begin{aligned}
b_n+b_{n-1}-n+\beta&=\frac{a\,n}{r_n} &&(n\ge1),\\
(r_{n+1}-a)(r_n-a)&=a(b_n-n)(b_n-n+\beta-1) &&(n\ge0).
\end{aligned}
$$

The initial coefficients depend on the ratio of the two measure weights as follows. With $z=2\sqrt a$ and $I_\nu$ the modified Bessel function of the first kind,

$$
r_0=0,\qquad b_0=\sqrt a\,\frac{I_\beta(z)+t I_{-\beta}(z)}{I_{\beta-1}(z)+t I_{1-\beta}(z)}.
$$

## Depends on


- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Formally orthogonal polynomial family](../../favard-s-theorem/is-formally-orthogonal.md), for orthogonality under the sum of the two positive discrete measures in (2.25).
- [Favard's theorem, forward direction](../../favard-s-theorem/favard-forward.md), for the monic recurrence in (2.24), with $r_n$ its backward coefficient.
- [Gamma function at $a + k$ via the rising factorial](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/gamma-add-nat-eq.md) and Smet–Van Assche, (2.1) and §2.2 (v1, pp. 4, 9–10), for the Gamma weight on the original and shifted lattices.
- Smet–Van Assche, Theorem 2.3 (v1, p. 11), for the real-order modified Bessel functions appearing in the initial ratio.
- [Positive generalized Charlier bi-lattice measure](positive-bi-lattice-measure.md)

## Proof depends on


- [Recurrence coefficients for the generalized Charlier weight on the nonnegative integers](single-lattice.md), for the coefficient-compatibility argument of Theorem 2.1 that the proof of Theorem 2.3 applies to the combined orthogonality sum (v1, p. 12).
- [Abel summation by parts](../../../../Combinatorics/riordan-arrays-transforms/sequence-transforms/hypersequences/sum-mul-eq-hypersequence-one-mul-add-sum.md), for summation by parts on the two separately indexed sums. The same Pearson identity (2.2) applies on both lattices; the two boundary terms vanish because $w(-1)=w(-\beta)=0$ (v1, p. 12).
- Smet–Van Assche, §§2.1–2.3 (v1, pp. 8, 10–12): the zeroth and first moments on each lattice give the corresponding moments of the combined measure by linearity; their ratio gives its $b_0$.
- [Pearson identity on both Charlier lattices](bi-lattice-pearson-identity.md)
- [Total mass of the positive Charlier bi-lattice measure](bi-lattice-total-mass.md)
- [First moment of the positive Charlier bi-lattice measure](bi-lattice-first-moment.md)

## Expansion

Instantiate the monic three-term recurrence (2.24) for the measure in (2.25). Derive the forward-difference structure relation by summation by parts on the two lattices, then compare coefficients and telescope the resulting identities to obtain both nonlinear equations of Theorem 2.3. Use the second-moment identity to fix the constant in the product equation. For the initial coefficients, take $r_0=0$ by convention and use degree-one orthogonality to identify $b_0$ as the first moment divided by the positive total mass. Substitute the two moment evaluations and simplify using $t=c_2/c_1$.

## Sources

- Christophe Smet and Walter Van Assche, [*Orthogonal polynomials on a bi-lattice*](https://doi.org/10.1007/s00365-011-9145-8), *Constructive Approximation* **36** (2012), no. 2, 215–242. Locators for [arXiv:1101.1817v1](https://arxiv.org/abs/1101.1817v1): weight (2.1), p. 4; shifted lattice, pp. 9–10; positive combination, (2.24)–(2.25), Theorem 2.3, initial values and proof, pp. 11–12. The coincidence at $\beta=1$ is noted on p. 13.
