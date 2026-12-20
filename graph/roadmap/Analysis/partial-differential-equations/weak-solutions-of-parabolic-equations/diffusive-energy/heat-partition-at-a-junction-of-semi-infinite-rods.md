# How a junction partitions heat among semi-infinite rods

Let $N\ge2$ semi-infinite rods meet at a junction with no heat capacity of its own. On rod $i$ let $x\ge0$ increase away from the junction, $c_i>0$ be heat capacity per unit length, and $k_i>0$ the conductivity times cross-sectional area, both constant. The temperature above a reference level satisfies $c_i\partial_t u_i=k_i\partial_x^2u_i$ on each open rod. At the junction temperatures agree, $u_i(t,0)=u_j(t,0)$, and the outward fluxes sum to zero, $\sum_i k_i\partial_xu_i(t,0+)=0$. Write $D_i=k_i/c_i$, $e_i=\sqrt{k_ic_i}$ and $E=\sum_i e_i$.

The solution meant here is the kernel solution, relative to the **capacity measure** $c_i\,dx$ on rod $i$ (heat is temperature integrated against it). For $t>0$ and $x,y\ge0$, with $r=x/\sqrt{D_i}$, $s=y/\sqrt{D_j}$ and $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$, put

$$
 K_{ij}(t;x,y)=\frac{\delta_{ij}}{e_j}\big[G_t(r-s)-G_t(r+s)\big]+\frac2E G_t(r+s).
$$

For real initial temperatures $f_j$ with $\sum_j\int_0^\infty c_j|f_j|<\infty$, the kernel solution is $u_i(t,x)=\sum_j\int_0^\infty K_{ij}(t;x,y)f_j(y)c_j\,dy$ for $t>0$, and $u_i(0,\cdot)=f_i$. For $t>0$ each $u_i(t,\cdot)$ is smooth on $[0,\infty)$, the $u_i$ satisfy the rod equations and both junction conditions, and $u_i(t,\cdot)\to f_i$ in $L^1(c_i\,dx)$ as $t\to0^+$. One unit of heat put at distance $y>0$ on rod $j$ evolves by the kernel column $u_i(t,x)=K_{ij}(t;x,y)$, which satisfies the same equations and junction conditions for $t>0$; its heat measures $c_iu_i(t,x)\,dx$ on the rods tend, as $t\to0^+$, to the unit point mass at $y$ on rod $j$, tested against bounded continuous functions on each closed rod.

For that unit of heat, at time $t>0$ the heat on rod $i$, $\int_0^\infty c_iK_{ij}(t;x,y)\,dx$, is

$$
 H_{ij}(t;y)=\delta_{ij}(1-h_j)+\frac{e_i}{E}h_j,\qquad h_j=\operatorname{erfc}\!\left(\frac{y}{2\sqrt{D_jt}}\right).
$$

In particular the limiting fractions as $t\to\infty$ are $e_i/E$, independent of the source rod and its distance. More generally, for the kernel solution with initial temperatures $f_j$ as above, put $Q_i(t)=\int_0^\infty c_i u_i(t,x)\,dx$. Then $Q_i(t)=\sum_j\int_0^\infty H_{ij}(t;y)c_j f_j(y)\,dy$ for $t>0$, and $Q_i(t)\to(e_i/E)\sum_j Q_j(0)$ as $t\to\infty$. This is an identity of signed heat contents even when the total is zero.

## Depends on

- [Anisotropic Fourier law of heat conduction and positive entropy production](../../../../Physics/thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/anisotropic-fourier-heat-conduction-and-entropy-production.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Complementary error function](../../heat-equation/fick-diffusion/erfc.md)

## Proof depends on

- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md)
- [The heat kernel has total mass one](../../heat-equation/integral-heat-kernel.md)
- [Approximate identities in L¹(ℝ)](../../../harmonic-analysis/fourier-transform/approximate-identities/tendsto-e-lp-norm-convolution-rescale-su.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md)

## Expansion

A good expansion links these prerequisites, which have no page yet:

- Smoothness of $(t,x)\mapsto(G_t*F)(x)$ on $(0,\infty)\times\mathbb R$ for $F\in L^1(\mathbb R)$, with $\partial_t=\partial_x^2$ (the existing heat-convolution pages take bounded data).
- The Dirichlet and Neumann half-line heat solutions as convolutions of the odd and even extensions of integrable data.
- The pointwise Gaussian approximate identity at a point of continuity of a bounded function on $\mathbb R$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Example 1.4.5, (1.4.10)–(1.4.12), printed pp. 18–19, for heat flux, capacity and the constant-coefficient equation. In §3.2.1, (3.2.3)–(3.2.5), printed pp. 106–107, give the scalar Gaussian and half-line image kernels.
- The main result is derived here.
