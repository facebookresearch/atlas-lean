# Stability of finite-difference schemes for evolution equations

The Lax–Richtmyer theory of linear time-stepping schemes $v^{n+1} = S_k v^n$ for well-posed linear initial value problems. Stability means that the powers $S_k^n$ stay bounded for $nk \le T$ and all sufficiently small $k$, and for a consistent scheme it is equivalent to convergence (the Lax equivalence theorem). For scalar one-step constant-coefficient schemes on a grid, Fourier analysis reduces stability in $\ell^2$ to the von Neumann condition $|g_k(\xi)| \le 1 + O(k)$ on the amplification factor; for general families of matrices, the Kreiss matrix theorem relates bounded powers to resolvent bounds. The model schemes for linear advection (Lax–Friedrichs and Lax–Wendroff) and the θ-schemes for the heat equation show the resulting step-size restrictions, and Godunov's theorem limits linear schemes that preserve monotonicity to first order.

- [Consistency, stability and convergence of a linear scheme](lax-richtmyer-consistency-stability-and-convergence.md)
- [Lax equivalence theorem](lax-equivalence-theorem.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Kreiss matrix theorem](kreiss-matrix-theorem.md)
- [Accuracy, stability and monotonicity of the Lax–Friedrichs scheme](lax-friedrichs-scheme-for-linear-advection.md)
- [Second-order accuracy and stability of the Lax–Wendroff scheme](lax-wendroff-scheme-for-linear-advection.md)
- [ℓ² stability of the θ-schemes for the heat equation](l2-stability-of-the-theta-scheme-for-the-heat-equation.md)
- [Discrete maximum principle for the θ-scheme for the heat equation](discrete-maximum-principle-for-the-theta-scheme.md)
- [Godunov's order barrier for linear monotone schemes](godunov-order-barrier-for-linear-monotone-schemes.md)
- [Maximum principle for linear schemes with nonnegative weights](linear-schemes-with-nonnegative-weights-summing-to-one.md)
- [Periodic conservation for linear schemes with total weight one](periodic-conservation-for-linear-schemes-with-total-weight-one.md)
- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)
- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md)
- [The unique fourth-order mesh ratio for the explicit periodic heat scheme](fourth-order-step-for-periodic-heat-flow.md)
- [Nyquist-mode instability counterexample for periodic 1D FTCS at r = 3/4](ftcs-heat-nyquist-instability-counterexample.md)
- [Sawtooth mode of the explicit heat scheme on the infinite grid](sawtooth-mode-of-the-explicit-heat-scheme-on-the-infinite-grid.md)
- [Unconditional L² stability and second-order convergence of Crank–Nicolson](crank-nicolson-periodic-1d-heat-stability.md)
- [Modified equation analysis of numerical diffusion and dispersion](modified-equation-diffusion-and-dispersion.md)

## Related topics

- [CFL condition: numerical domain of dependence must contain the true one](../cfl-condition-numerical-domain-of-dependence-must-contain-th.md)
- [Upwind scheme](../upwind-scheme/README.md)
- [Conservative finite-volume schemes](../conservative-finite-volume-schemes/README.md)
- [Operator splitting](../../operator-splitting/README.md)
- [Dahlquist equivalence theorem](../../linear-multistep-methods/dahlquist-equivalence-theorem.md): the analogue for linear multistep methods.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Chapters 3–5. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 5, Sections 1–2. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lectures 6, 14, 15 and 19. <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec15/>

- [Pseudospectrum](pseudospectrum.md)

- [The weighted discrete ℓ² norm](discrete-l2-norm.md)

- [Grid Point](grid-point.md)

- [Second Difference Matrix](second-difference-matrix.md)

- [Spatial Step](spatial-step.md)

- [Update Matrix](update-matrix.md)
