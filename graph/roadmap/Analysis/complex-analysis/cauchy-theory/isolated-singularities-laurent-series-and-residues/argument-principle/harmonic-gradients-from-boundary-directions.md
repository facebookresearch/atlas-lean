# Harmonic gradients from boundary directions

Let $u$ be a real harmonic potential on the unit disc, smooth up to its boundary, with no boundary critical point. Encode its gradient by $F=u_x-i u_y$. The boundary instrument observes the **oriented** direction $q=F/|F|$ at every labeled point of the unit circle. With the encoding $u_x+i u_y$ the recorded direction would have to be conjugated first. Potentials differing by an additive real constant cannot be distinguished.

A smooth circle-valued record $q$ is realizable if and only if its winding number $n$ is nonnegative. For such an $n$, the following gives the entire set of gradients. Write $q(e^{it})=\exp(i[nt+\gamma(t)])$ with a smooth real $2\pi$-periodic lift $\gamma$. If $\gamma_j$ are its Fourier coefficients in the convention $e^{-ijt}$ with measure $dt/(2\pi)$, set

$$G(z)=\exp\!\left(i\left[\gamma_0+2\sum_{j\ge1}\gamma_jz^j\right]\right).$$

Choose a strictly positive real trigonometric polynomial $h(t)=\sum_{j=-n}^n c_j e^{ijt}$ with $c_{-j}=\bar c_j$. Form $P_h(z)=\sum_{j=-n}^n c_j z^{n+j}$. Then, with no other restrictions,

$$ F=G P_h,\qquad |F(e^{it})|=|G(e^{it})|h(t).$$

The critical points inside the disc, counted as zeros of $F$ with multiplicity, can be **any** multiset of size $n$. For a fixed multiset $a_1,\ldots,a_n$ all the gradients are the positive scalar multiples of

$$G(z)\prod_{j=1}^n(z-a_j)(1-\bar a_j z).$$

**Mixed calibration.** In addition to $q$, measure the complex gradient at $r$ distinct labeled interior points and its magnitude at $b$ distinct labeled boundary points. The interior points may include zero. For every feasible record the gradient is unique exactly when

$$2r+b\ge2n+1.$$

Below that threshold its ambiguity has real dimension $2n+1-2r-b$. This is in addition to the arbitrary additive constant of the potential. The sample count by itself does not decide whether a record is feasible.

## Depends on

- [Analyticity of the complex gradient of a harmonic function](../../../../potential-theory/harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md): for harmonic $u$, the encoded gradient $F=u_x-iu_y$ is holomorphic.
- [Harmonic conjugate](../../../../potential-theory/harmonic-functions-in-the-plane/harmonic-conjugate.md): conversely, a holomorphic $F$ on the disc is the encoded gradient of a harmonic potential.

## Proof depends on

- [Argument principle on a closed disc](argument-principle-closed-ball-general.md)
- [Boundary maximum principle for subharmonic functions](../../../../potential-theory/subharmonic-functions/subharmonic-boundary-maximum-principle.md)
- [Herglotz Integral](../../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md)
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Expansion

A good expansion links:

- a page on lifting a smooth map from the circle to the unit circle to a smooth real argument, defining its winding number;
- a page on the invariance of the winding number of loops in $\mathbb C\setminus\{0\}$ under homotopies through such loops;
- a page saying that a smooth $2\pi$-periodic function has Fourier coefficients decaying faster than every power of $|j|$, with absolutely and uniformly convergent Fourier series;
- a page saying that a function holomorphic on the open disc and continuous on the closed disc has boundary trace with vanishing negative Fourier coefficients;
- a page on the existence of a holomorphic primitive on a disc;
- a page on the dimension, $\max(N+1-m,0)$, of the complex polynomials of degree at most $N$ vanishing at $m$ distinct points.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=29), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.3, Example 1.4.7, (1.4.14)–(1.4.15), printed p. 19, for the Cauchy–Riemann equations and harmonicity of the components; §§6.4.1–6.4.2, (6.4.10) and (6.4.12), printed pp. 227–228, for the disc harmonic expansion and its boundary Fourier series. The main result is derived here.
