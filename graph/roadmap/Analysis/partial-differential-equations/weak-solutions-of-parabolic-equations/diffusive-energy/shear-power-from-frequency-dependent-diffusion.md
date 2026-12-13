# Shear power from frequency-dependent diffusion

On the cylinder $\mathbb R_x\times(\mathbb R/2\pi\mathbb Z)_y$, let $v$ be smooth, real and of angular mean zero. With known $\kappa>0$ and forcing frequency $\Omega\ge0$, consider the linear equation

$$
 u_t+v(y)\cos(\Omega t)u_x=\kappa(u_{xx}+u_{yy}).
$$

Start from a product probability: uniform in $y$, with any longitudinal law of finite variance $V_0$. Write $V(t)$ for longitudinal variance. The claims hold for every narrowly continuous weak probability solution with second longitudinal moment bounded on compact time intervals, and such solutions exist. Write $v_n=(2\pi)^{-1}\int_0^{2\pi}v(y)e^{-iny}\,dy$, $a_n=\kappa n^2$, and $S_n=|v_n|^2+|v_{-n}|^2$ for $n\ge1$. Then for $\Omega>0$ the effective diffusivity $D(\Omega)=\lim_{t\to\infty}(V(t)-V_0)/(2t)$ satisfies

$$
 D(\Omega)=\kappa+\frac12\sum_{n\ge1}S_n\frac{a_n}{a_n^2+\Omega^2},\qquad
 |V(t)-V_0-2tD(\Omega)|\le\sum_{n\ge1}\frac{S_n}{a_n^2+\Omega^2}\left(\frac{a_n}{2\Omega}+3\right).
$$

The remainder bound is uniform in $t\ge0$ at fixed positive frequency. Steady forcing has $D(0)=\kappa+\sum_{n\ge1}S_n/a_n$: its enhancement above $\kappa$ is twice the limit of the enhancements at positive frequencies tending to zero. The two diffusivities differ if $v\not\equiv0$.

Exact values of $D$ at any sequence of distinct positive frequencies tending to zero determine **every** $S_n$. Conversely the full response, including its steady value, depends only on these powers and cannot recover the phases. This uniqueness statement does not claim stable inversion of noisy data.

## Depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): with normalized angular measure $dy/(2\pi)$, $\sum_{n\ge1}S_n$ is the squared $L^2$ norm of $v$. The shell indexed by $n$ groups the two periodic Laplacian eigenfunctions $e^{iny}$ and $e^{-iny}$. Smoothness gives an absolutely convergent Fourier expansion (integrating twice by parts bounds coefficients by $C/n^2$).

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md): a weak solution here means that the change of each smooth periodic test integral, compactly supported in $x$, is its time integral against $\kappa\Delta\phi+v(y)\cos(\Omega t)\partial_x\phi$. For existence take independent standard real Brownian motions $W_1,W_2$, independent of $(X_0,Y_0)$ with the prescribed product law. Set $Y_t=Y_0+\sqrt{2\kappa}W_2(t)$ modulo $2\pi$ and $X_t=X_0+\sqrt{2\kappa}W_1(t)+\int_0^t v(Y_s)\cos(\Omega s)ds$. Itô’s formula for the lifted periodic test gives that weak equation in expectation: its stochastic integrals have zero expectation by bounded test derivatives. Continuous paths give narrow continuity; the bounded drift and the Brownian second moment bound $\mathbb E X_t^2$ on every compact time interval. The moment computation below does not assume that all weak solutions were constructed this way.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for any solution in the stated class, translate $x$ so its initial mean is zero. One may test with $e^{-iny}$, $xe^{-iny}$ and $x^2$ by multiplying each by a smooth cutoff equal to one on $[-R,R]$, zero outside $[-2R,2R]$ and with first two derivatives bounded by $C/R,C/R^2$. The tests converge at each endpoint of the weak identity by the moment bound. On the time-integrated side, their differentiated terms converge pointwise and are bounded by $C_n(1+x^2)$ uniformly in $R\ge1$ on finite time intervals; the moment hypothesis makes this integrable for the time-space solution measure. Dominated convergence gives the uncut moment equations.

The transverse marginal has $n$th Fourier moment solving $m_n^\prime=-\kappa n^2m_n$; thus it remains uniform, by initial uniformity and density of trigonometric polynomials in continuous circle functions. The longitudinal mean stays zero since its derivative is the transverse average of $v\cos(\Omega t)$. For $n\ne0$ put $M_n(t)=\int xe^{-iny}\,du_t$. The product initial law gives $M_n(0)=0$ and

$$
 M_n^\prime+a_{|n|}M_n=v_n\cos(\Omega t),\qquad
 M_n(t)=v_n J_{a_{|n|}}(t),\qquad J_a(t)=\int_0^t e^{-a(t-s)}\cos(\Omega s)\,ds.
$$

The weak integral identities give absolute continuity in time, so the integrating-factor solution is valid. Testing $x^2$ now yields $V^\prime=2\kappa+2\cos(\Omega t)\sum_{n\ge1}S_n J_{a_n}(t)$: expand $v$ in $\int xv(y)du_t$, use $v_{-n}=\bar v_n$, and pair the two signs. The Fourier series can be integrated against $x\,du_t$ by absolute uniform convergence and the first moment bound.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): as $|J_a|\le1/a$ and $\sum S_n/a_n<\infty$, integration of the variance equation commutes with the series on every finite time interval. For $\Omega>0$, direct integration gives

$$
 J_a(t)=\frac{a\cos(\Omega t)+\Omega\sin(\Omega t)-ae^{-at}}{a^2+\Omega^2}.
$$

In $\int_0^t \cos(\Omega s)J_a(s)ds$, the linear part is $at/[2(a^2+\Omega^2)]$. Inside the common denominator the remaining terms are $a\sin(2\Omega t)/(4\Omega)$, $(1-\cos(2\Omega t))/4$, and $-a\int_0^te^{-as}\cos(\Omega s)ds$. Their absolute values are at most $a/(4\Omega)$, $1/2$, and $1$. Multiplication by $2S_n$ and summation gives the stated uniform estimate and then the limit. At $\Omega=0$, $J_a(t)=(1-e^{-at})/a$, so the variance is exactly $V_0+2t(\kappa+\sum S_n/a_n)-2\sum S_n(1-e^{-a_nt})/a_n^2$. The last term is uniformly bounded. For positive frequencies the summands of the diffusivity are dominated by $S_n/a_n$, so their limit at zero gives half the steady enhancement; the positive-frequency estimate was not uniform as $\Omega\downarrow0$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): put $z=\Omega^2$. The measured function $2(D(\sqrt z)-\kappa)$ on positive real $z$ is the restriction of $F(z)=\sum_{n\ge1}S_na_n/(a_n^2+z)$. On every compact set avoiding the possible poles $-a_n^2$, the tail is bounded termwise by $2S_n/a_n$ for all sufficiently large $n$, since $a_n^2$ eventually exceeds twice the largest $|z|$. Hence the series is locally uniformly convergent and holomorphic away from this discrete set; near $-a_j^2$ its $j$th term has residue $S_j a_j$ and the rest is holomorphic there. The possible poles tend to minus infinity and their complement is connected (any bounded polygonal path can be detoured around the finitely many it meets). If two responses agree on the prescribed frequency sequence their holomorphic difference has zeros accumulating at the regular point zero. A first nonzero Taylor coefficient would isolate that zero; thus the difference vanishes nearby, and continuation by overlapping disks makes it zero on the connected domain. Consequently the unique continuation of the measured germ gives $S_j=a_j^{-1}\lim_{z\to-a_j^2}(z+a_j^2)F(z)$, including zero for a removable point. Conversely changing Fourier phases while preserving the powers does not affect either diffusivity. For example $v(y)=\cos y+\cos 2y$ and $\widetilde v(y)=\cos y+\sin 2y$ have equal powers, yet not even a translation or reflection takes the first to the second: matching the first harmonic fixes the shift modulo $2\pi$, leaving its second cosine unchanged.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.4) and (6.1.6), printed pp. 209–210, for separated heat-mode decay, and §6.1.3(c), printed p. 212, for periodic boundary conditions. The oscillatory-shear moment equations, variance bound, effective-diffusion laws and inversion for the shear powers are deductions here.
