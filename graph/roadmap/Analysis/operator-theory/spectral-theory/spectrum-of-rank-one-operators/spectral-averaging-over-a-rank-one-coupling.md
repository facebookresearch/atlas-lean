# Averaging the spectral measure over a real rank-one coupling

Let $A$ be self-adjoint on a separable complex Hilbert space and let $v$ be a unit vector. Take the inner product linear in its second argument. For real $a$, on $D(A)$ put $A_a u=Au+a\langle v,u\rangle v$. Let $E_a$ denote its spectral projection measure and $\mu_a(B)=\langle v,E_a(B)v\rangle$. Then for every Borel set $B\subset\mathbb R$,

$$
\int_{\mathbb R}\mu_a(B)\,da=|B|,
$$

where the right side is Lebesgue measure, possibly infinite. No cyclicity of $v$ or absolute continuity of any individual $\mu_a$ is assumed. Consequently, for a probability density $0\le w\le M$, the weighted average $\int \mu_a(\cdot)w(a)\,da$ is absolutely continuous with density bounded by $M$. The factor one is sharp: in one dimension $A=0$ gives $\mu_a=\delta_a$ and the weighted average has density $w$ itself.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the domain $D(A)$ and self-adjointness of $A$ and of $A_a$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $E_a$ is the projection-valued measure representing the self-adjoint operator $A_a$.
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): $E_a$ is a projection-valued measure on the Borel sets of $\mathbb R$.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the energy set $B$ is Borel; the integration variable $a$ is the real coupling strength, not the energy.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): $|B|$ is the Lebesgue measure of $B$, and $da$ integrates against Lebesgue measure.
- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md): the density of the weighted average with respect to Lebesgue measure.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Expansion

A good expansion links:

- Bounded symmetric perturbations: if $A$ is self-adjoint and $K$ is bounded and symmetric, then $A+K$ is self-adjoint on $D(A)$.
- The Borel transform of the spectral measure: $\langle v,(A_a-z)^{-1}v\rangle=\int d\mu_a(t)/(t-z)$ for $\operatorname{Im}z>0$, whose imaginary part is $\pi$ times the Poisson integral of $\mu_a$.
- The rank-one resolvent formula: with $m_a(z)=\langle v,(A_a-z)^{-1}v\rangle$, $m_a=m_0/(1+a\,m_0)$ on the upper half-plane.
- Measurability in the coupling: $a\mapsto\mu_a(B)$ is Borel for every Borel set $B$.
- Poisson integrals determine a measure: a Borel measure on $\mathbb R$ whose Poisson integral is $1$ at every point of the upper half-plane is Lebesgue measure.
- [Poisson extension of bounded continuous data on a half-space](../../../potential-theory/green-s-identities-and-green-s-functions/poisson-extension-on-a-half-space.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, p. 160, for the setting: the rank-one perturbation $A+\alpha\langle\psi,\cdot\rangle\psi$ of a self-adjoint operator $A$.



- B. Simon, *Spectral analysis of rank one perturbations and applications*, CRM Proc. Lecture Notes 8 (1995), 109–149; author’s preprint mp_arc 94-91, §I.3, Theorem I.8, (I.17)–(I.18). With a nonnegative unperturbed operator, parameter averaging gives Lebesgue measure. A scalar shift also covers operators bounded below.

The extension to an operator not bounded below, the bounded-density consequence and the one-dimensional sharpness example are derived here.
