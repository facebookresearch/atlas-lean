# Stationary current through periodic two-height barriers

On a circle of length $L$, let $E$ be the union of $n\ge1$ disjoint high arcs separated by positive low gaps. Their cyclic lengths are $a_i,b_i>0$, with $\sum_i a_i=p$, $\sum_i b_i=q$ and $p+q=L$. Set $V=H\mathbf1_E$ with height $H>0$. Use ordinary length, unit diffusivity and a constant positive tilt $F$. The **model hypothesis**, including its interface convention, is that $u=e^V\rho$ is continuous, absolutely continuous over the period, and periodic, and the stationary current $j$ is constant with

$$j=e^{-V}(Fu-u')\quad\text{almost everywhere},\qquad \int_0^L\rho(x)\,dx=1.$$

Thus the density itself generally jumps. On an arc of constant height the law reads $j=F\rho-\rho'$. No product of a delta distribution with a discontinuous density is used. A unique normalized positive stationary density exists (endpoint values at the jumps are immaterial).

**Optimal arrangement.** Write $\eta=2(\cosh H-1)>0$, $k=F/2$, $A_*=n\tanh(kp/n)$, $B_*=n\tanh(kq/n)$. Then the least possible current at this tilt is

$$j_* = \left[\frac{L}{F}+\frac{2\eta}{F^2}\frac{A_* B_*}{A_*+B_*}\right]^{-1}.$$

The minimum is reached precisely when $a_i=p/n$ and $b_i=q/n$ for all $i$. Up to rotation and null sets, the same arrangement is the unique minimizer for **every** $F>0$.

For an explicit deficit, put $D(s)=\tfrac34 k^2\operatorname{sech}^2(ks)\tanh(ks/(2n))$ for $s>0$. Then

$$\frac1{j_*}-\frac1j\ \ge\ \frac{\eta}{2F^2n^2}\left[\tanh^2(kq)D(p)\sum_i(a_i-p/n)^2+\tanh^2(kp)D(q)\sum_i(b_i-q/n)^2\right].$$

This also bounds $j-j_*$ from below by $j_*^2$ times the right side. The deficit constants are not claimed optimal.

**What the force–current curve determines.** For known $L,p,H$, it determines the full circular overlap function $C(t)=\int_0^L\mathbf1_E(x)\mathbf1_E(x+t)\,dx$. Conversely equal overlap functions give identical curves. In particular the island count is

$$n=\lim_{F\to\infty}\frac{F^2}{\eta}\left(\frac1{j(F)}-\frac{L}{F}\right).$$

Recovery is of the overlap function, not of a labeled arrangement: translations and reflections always preserve these data.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Weak solution of a divergence-form elliptic equation](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Expansion

A good expansion links pages for:

- The circular overlap function in the stationary resistance formula.
- The equal-length optimum with a fixed number of islands.
- Recovery of the circular overlap function from the current as a function of tilt.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for the ordinary diffusive flux and the source-free conservation law that the stationary current extends. The positive tilt and the interface law are model hypotheses here. The main result is derived here.
