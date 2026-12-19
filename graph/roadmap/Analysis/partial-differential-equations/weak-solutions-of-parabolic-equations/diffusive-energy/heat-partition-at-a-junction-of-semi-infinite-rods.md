# How a junction partitions heat among semi-infinite rods

Let $N\ge2$ semi-infinite rods meet at a junction with no heat capacity of its own. On rod $i$ let $x\ge0$ increase away from the junction, $c_i>0$ be heat capacity per unit length, and $k_i>0$ the conductivity times cross-sectional area, both constant. The temperature above a reference level satisfies $c_i\partial_t u_i=k_i\partial_x^2u_i$ on each open rod. At the junction temperatures agree, $u_i(t,0)=u_j(t,0)$, and the outward fluxes sum to zero, $\sum_i k_i\partial_xu_i(t,0+)=0$. Write $D_i=k_i/c_i$, $e_i=\sqrt{k_ic_i}$ and $E=\sum_i e_i$.

Put one unit of heat at distance $y>0$ on rod $j$. At time $t>0$ the heat on rod $i$ is

$$
 H_{ij}(t;y)=\delta_{ij}(1-h_j)+\frac{e_i}{E}h_j,\qquad h_j=\operatorname{erfc}\!\left(\frac{y}{2\sqrt{D_jt}}\right).
$$

In particular the limiting fractions are $e_i/E$, independent of the source rod and its distance. More generally, for any real initial temperatures $f_j$ with $\sum_j\int_0^\infty c_j|f_j|<\infty$, put $Q_i(t)=\int_0^\infty c_i u_i(t,x)\,dx$. Then $Q_i(t)=\sum_j\int_0^\infty H_{ij}(t;y)c_j f_j(y)\,dy$ and $Q_i(t)\to(e_i/E)\sum_j Q_j(0)$. This is an identity of signed heat contents even when the total is zero.

The temperature kernel giving these laws is relative to the **capacity measure**: $u_i(t,x)=\sum_j\int_0^\infty K_{ij}(t;x,y)f_j(y)c_j\,dy$. With $r=x/\sqrt{D_i}$, $s=y/\sqrt{D_j}$ and $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$, it is

$$
 K_{ij}(t;x,y)=\frac{\delta_{ij}}{e_j}\big[G_t(r-s)-G_t(r+s)\big]+\frac2E G_t(r+s).
$$

## Depends on

- [Anisotropic Fourier law of heat conduction and positive entropy production](../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md): in one dimension the heat current in the direction of increasing $x$ is $-k_i\partial_x u_i$. The flux condition expresses conservation, not equality of derivatives on different rods. The junction has neither a heat source nor a storage term.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the temperature is integrated with weight $c_i\,dx$ to obtain heat. A unit pulse means a unit atom for the initial heat measure, not one unit of the unweighted temperature integral.
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md): use the convention $\operatorname{erfc}(a)=2\pi^{-1/2}\int_a^\infty e^{-z^2}dz$, so that $h_j$ lies between zero and one.

## Proof depends on

- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md): set $v_i(t,r)=u_i(t,\sqrt{D_i}r)$. Each $v_i$ now solves the unit-diffusivity heat equation; the capacity measure becomes $e_i\,dr$, and the flux condition becomes $\sum_i e_i\partial_rv_i(t,0+)=0$. The weighted mean $v_*=(\sum_j e_jv_j)/E$ therefore has zero derivative at the junction. The differences $v_i-v_*$ have zero temperature there by continuity. Conversely these scalar conditions reconstruct both junction conditions since the weighted differences sum to zero.
- [The heat solution at positive times](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-of-pos.md): take the even line extension of the initial mean to evolve it by the Neumann image sum $N_t(r,s)=G_t(r-s)+G_t(r+s)$, and the odd extensions of the initial deviations for the Dirichlet image difference $B_t(r,s)=G_t(r-s)-G_t(r+s)$. The weighted sum of evolved deviations stays zero by linearity. Adding the mean back gives $B_t$ on each input rod plus $(N_t-B_t)$ on the weighted mean. Substitution of $c_jdy=e_jds$ yields precisely $K_{ij}$. The even and odd solutions have the respective traces by symmetry; derivatives at $t>0$ can be taken inside the integrals since the Gaussian derivatives are bounded and the data integrable. The kernel is symmetric in the source and destination pairs, and nonnegative because $G_t(r-s)\ge G_t(r+s)$ for $r,s\ge0$.
- [Approximate identities in L¹(ℝ)](../../../harmonic-analysis/fourier-transform/approximate-identities/tendsto-e-lp-norm-convolution-rescale-su.md): the even and odd extensions are integrable on the line. The line Gaussian is the mass-one rescaling of $G_1$ at scale $\sqrt{t}$; hence the scalar solutions recover their initial profiles in $L^1$. Their reconstruction gives the initial temperatures in the capacity norm. It defines a heat semigroup: parity is preserved under convolution with the even Gaussian and $G_t*G_a=G_{t+a}$ for $t,a>0$ by completing the square. The mean and deviation projections do not change on restarting. For a point pulse, the kernel column has the unit atom as its weak initial heat measure: on the source rod the direct Gaussian concentrates at $s>0$, while the reflected terms on all rods have integrals tending to zero. The concentration follows by scaling against bounded continuous tests and the Gaussian tail bound.
- [The heat kernel has total mass one](../../heat-equation/integral-heat-kernel.md): integrate this column on destination rod $i$ against $e_i\,dr$. The reflected Gaussian has half-line integral $\int_s^\infty G_t(z)dz=h_j/2$ by substitution. The direct one has integral $1-h_j/2$ by evenness and unit line mass. Their difference has integral $1-h_j$; the remaining image term contributes $e_i h_j/E$. This proves the claimed pulse law. Its sum over $i$ is one at every $t$, so no heat is lost or retained at the vertex.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): nonnegativity and the unit column integral allow integration in either order for arbitrary initial heat of finite absolute mass (first integrate the absolute data). This gives the displayed formula for $Q_i(t)$ and conservation of total heat. For every fixed $y>0$, $h_j\to1$ at large time. Since $0\le H_{ij}\le1$, $c_j|f_j(y)|$ dominates each integrand; dominated convergence gives the limit on each rod.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for heat flux, capacity and the constant-coefficient equation. In §3.2.1, (3.2.3)–(3.2.5), printed pp. 106–107, give the scalar Gaussian and half-line image kernels. Checking the initial Dirichlet mass limit and the Neumann unit mass is posed as an exercise in Exercise 3.2.1(a), printed p. 107; checking scalar kernel symmetry is posed as an exercise in Exercise 3.2.1(b), printed p. 107. The junction kernel, its exact heat partition and the long-time fractions for integrable data are deductions here.
