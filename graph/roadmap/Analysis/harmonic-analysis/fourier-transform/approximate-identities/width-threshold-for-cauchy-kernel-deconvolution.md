# Width threshold for Cauchy kernel deconvolution

For $h>0$ let $P_h(x)=h/[\pi(x^2+h^2)]$ on $\mathbb R$. Given widths $a,b>0$, consider the convolution equation

$$
\int_{\mathbb R}P_a(x-y)\,d\nu(y)=P_b(x)\qquad(x\in\mathbb R)
$$

for a finite complex Borel measure $\nu$. If $b>a$, its unique solution has density $P_{b-a}$. If $b=a$, the unique solution is the unit point mass $\delta_0$. If $b<a$, there is no such measure. Thus an $L^1$ input exists exactly when $b>a$. As $b\downarrow a$ from above, the solution measures converge to $\delta_0$ against every bounded continuous test function; their densities do not converge in $L^1$.

In particular the unnormalized equation

$$
\int_{\mathbb R}\frac{u(x-y)}{1+y^2}\,dy=\frac{1}{4+x^2}
$$

has the unique $L^1(\mathbb R)$ solution $u(x)=1/[2\pi(1+x^2)]$, up to equality almost everywhere.

## Depends on

- [Approximate identities in L¹(ℝ)](tendsto-e-lp-norm-convolution-rescale-su.md): the Poisson kernels are dilates $P_h(x)=h^{-1}P_1(x/h)$ of a nonnegative integrable kernel of mass one. An $L^1$ input $u$ is identified with the measure $u(y)\,dy$.
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md): the allowed measures have finite total variation; in particular $|\widehat\nu(\xi)|\le |\nu|(\mathbb R)$ for $\widehat\nu(\xi)=\int e^{-i\xi y}\,d\nu(y)$.

## Proof depends on

- [Fourier inversion formula](../fourier-inv-fourier-eq.md): in angular frequency the forward transform has phase $e^{-ix\xi}$ and no prefactor; the inverse has prefactor $1/(2\pi)$. Integrating $e^{-h|\xi|}e^{ix\xi}$ on the two half-lines gives $(h-ix)^{-1}+(h+ix)^{-1}=2\pi P_h(x)$. Both functions are integrable and even, so Fourier inversion gives $\widehat{P_h}(\xi)=e^{-h|\xi|}$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): the joint absolute integral of $P_a(x-y)$ against $dx\,d|\nu|(y)$ is $|\nu|(\mathbb R)$. Transforming the convolution therefore gives $e^{-a|\xi|}\widehat\nu(\xi)=e^{-b|\xi|}$. For $b<a$ the forced transform is unbounded. For $b>a$ it is the transform of $P_{b-a}(y)\,dy$, and for $b=a$ it is the transform of $\delta_0$. These candidates solve the equation pointwise: inserting the inverse integral for $P_a$ and exchanging integrations gives the inverse integral for $P_b$. Here $e^{-a|\xi|}$ is integrable and the input has finite variation. In the printed equation the left kernel is $\pi P_1$ and the target is $(\pi/2)P_2$, so the normalized width-one input must be multiplied by $1/2$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a finite complex measure $\eta$ and bounded continuous $g$, testing $(P_h*\eta)(x)\,dx$ against $g$ gives $\int\!\int g(y+hz)P_1(z)\,dz\,d\eta(y)$. Domination by $\|g\|_\infty$ against the finite product $d|\eta|(y)P_1(z)\,dz$ gives the limit $\int g\,d\eta$. Take $\eta=\delta_0$ and $h=b-a$ to get the claimed concentration.
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md): to justify uniqueness, if $\widehat\eta=0$ then the same inverse integral shows $P_h*\eta=0$ for every $h>0$. The preceding testing limit makes $\int g\,d\eta=0$ for every bounded continuous $g$. In particular $\eta(\mathbb R)=0$, and continuous ramps supported on the closure of any bounded open interval, increasing to its indicator, give mass zero to that interval by dominated convergence. The sets of mass zero form a Dynkin system and the bounded open intervals generate the Borel sets, so $\eta=0$. This proves uniqueness among finite measures. An $L^1$ limit of the concentrating densities would give the same test integrals as $\delta_0$, hence the same measure, which is impossible for a density.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §5.3. Inverting convolution by $1/(1+x^2)$ on the target $1/(4+x^2)$ is posed as an exercise in Problem 10(e), printed p. 208. The Poisson multiplier and its real-space kernel are given in §5.3.3, (5.3.18)–(5.3.19), printed p. 200. The arbitrary-width threshold for finite measures and the concentration of the inverse densities are deductions here from that multiplier, not parts of the printed exercise.
