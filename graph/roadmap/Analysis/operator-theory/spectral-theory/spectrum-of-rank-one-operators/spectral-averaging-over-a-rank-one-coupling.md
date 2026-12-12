# Averaging the spectral measure over a real rank-one coupling

Let $A$ be self-adjoint on a separable complex Hilbert space and let $v$ be a unit vector. Take the inner product linear in its second argument. For real $a$, on $D(A)$ put $A_a u=Au+a\langle v,u\rangle v$. Let $E_a$ denote its spectral projection measure and $\mu_a(B)=\langle v,E_a(B)v\rangle$. Then for every Borel set $B\subset\mathbb R$,

$$
\int_{\mathbb R}\mu_a(B)\,da=|B|,
$$

where the right side is Lebesgue measure, possibly infinite. No cyclicity of $v$ or absolute continuity of any individual $\mu_a$ is assumed. Consequently, for a probability density $0\le w\le M$, the weighted average $\int \mu_a(\cdot)w(a)\,da$ is absolutely continuous with density bounded by $M$. The factor one is sharp: in one dimension $A=0$ gives $\mu_a=\delta_a$ and the weighted average has density $w$ itself.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): $A=A^*$ on its operator domain, which is unchanged by adding the bounded self-adjoint rank-one map. In particular $(A+a\langle v,\cdot\rangle v)^*=A^*+a\langle v,\cdot\rangle v$ on $D(A^*)$.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): taking the diagonal coefficient at $v$ of the spectral projection gives a positive measure of total mass $\|v\|^2=1$.
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): the energy set $B$ is Borel; the integration variable $a$ is the real coupling strength, not the energy.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): for $z=x+iy$, $y>0$, write $m_a(z)=\langle v,(A_a-z)^{-1}v\rangle=\int (t-z)^{-1}\,d\mu_a(t)$ by spectral calculus. The imaginary part of $m_0$ is strictly positive. Multiplying $(A_a-z)u=v$ by the free resolvent and pairing with $v$ gives $m_a=m_0/(1+a m_0)$. If $-1/m_0=s+ib$, then $b>0$ and $\Im m_a=b/((a-s)^2+b^2)$. Its integral over the full coupling line is $\pi$, independent of $x$ and $y$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): write $P_y(t)=y/(\pi(t^2+y^2))$. For continuous compactly supported $h$, the pairing $\int h(x)\Im m_a(x+iy)\,dx/\pi$ equals $\int(P_y*h)\,d\mu_a$ and is continuous in $a$ by the scalar formula and $|m_a|\le 1/y$. As $y\downarrow0$ it tends to $\int h\,d\mu_a$: $P_y$ has mass one and vanishing tails outside each fixed neighborhood of zero, while $h$ is uniformly continuous. Thus these last pairings are Borel in $a$. Increasing continuous compactly supported cutoffs for open sets give Borel measurability of $a\mapsto\mu_a(U)$.
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md): the measurable sets for which the coefficient depends measurably on $a$ include the opens, are closed under complements because the total mass is one, and are closed under countable disjoint unions. Hence the coefficient is measurable for every Borel set. The measure $\nu(B)=\int\mu_a(B)\,da$ is well defined by monotone convergence. Nonnegative interchange of integrals and the coupling integral give $(P_y*\nu)(x)=1$ at every $x,y$. In particular $\int (1+t^2)^{-1}\,d\nu(t)=\pi$, so $\nu$ is locally finite.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): for $0\le h$ continuous and compactly supported, $\int(P_y*h)\,d\nu=\int h\,dx$. Fatou’s lemma (apply monotone convergence to infima of tails along $y=1/n$) gives $\int h\,d\nu\le\int h\,dx$. Approximating open-set indicators from below and using outer regularity of Lebesgue measure yields $\nu\le dx$. Write $dx=\nu+\eta$ with $\eta\ge0$ (first restrict to bounded intervals). Both $dx$ and $\nu$ integrate the strictly positive $P_1$ to one. Thus $\int P_1\,d\eta=0$, which forces $\eta=0$.
- [Integrating against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md): the weighted average on $B$ is bounded by $M\nu(B)=M|B|$. It therefore has a Lebesgue density. A positive-measure set on which that density exceeds $M$ would contradict the bound when tested on a bounded subset of positive measure.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Lemma 6.5, (6.5), printed p. 159; the rank-one resolvent computation is posed as an exercise in Problem 6.4, p. 160. Compare §3.4, Theorem 3.23, (3.104) and the Poisson-kernel computation, pp. 123–124. The full-line coupling average, bounded-density inequality and sharp example are deductions here.
