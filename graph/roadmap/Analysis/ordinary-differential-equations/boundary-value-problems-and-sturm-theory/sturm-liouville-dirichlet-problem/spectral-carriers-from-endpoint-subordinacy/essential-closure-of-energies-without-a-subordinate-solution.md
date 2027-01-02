# Essential closure of energies without a subordinate solution

Let $H_\alpha$ be the self-adjoint realization of $\tau u=r^{-1}(-(pu')'+qu)$ in $L^2((a,b),r\,dx)$, with real locally integrable $p^{-1},q,r$ and $p,r>0$ almost everywhere. The left endpoint $a$ is finite and regular (the three coefficients are integrable up to $a$); $b$ is limit point (no extra boundary condition there). Set $u^{[1]}=pu'$ and use the left condition $\cos\alpha\,u(a)-\sin\alpha\,u^{[1]}(a)=0$. Solutions have locally absolutely continuous $u,u^{[1]}$. Write $\mu_\alpha$ for the scalar spectral measure in the transform normalized by the solution with left data $(\sin\alpha,\cos\alpha)$. For real energy $E$, set $\|u\|_x^2=\int_a^x|u|^2r\,dt$. A nonzero solution of $\tau u=Eu$ is sequentially subordinate at $b$ if $\liminf_{x\uparrow b}\|u\|_x/\|v\|_x=0$ for some independent solution $v$ at the same energy. Let $N$ consist of energies admitting no such solution. Then $N$ is a minimal carrier of $(\mu_\alpha)_{\rm ac}$: the complement has zero measure for that component, and any measurable subset of $N$ of zero measure for that component is Lebesgue-null. In particular,

$$\sigma_{\rm ac}(H_\alpha)=\{E\in\mathbb R:\ |(E-\varepsilon,E+\varepsilon)\cap N|>0\ \text{for every }\varepsilon>0\},$$

where $|\cdot|$ denotes Lebesgue measure. The right side is an essential closure, not the ordinary closure of an arbitrarily chosen full-measure set.

## Depends on

- [Endpoint normalization of the Weyl solution](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/subordinacy-and-weyl-boundary-values/endpoint-normalization-of-the-weyl-solution.md)
- [Truncated norms and sequential subordinacy](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/subordinacy-and-weyl-boundary-values/truncated-norms-and-sequential-subordinacy.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Boundary tests for absence of subordinacy and for the selected solution](../../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/subordinacy-and-weyl-boundary-values/boundary-tests-for-absence-and-selected-subordinacy.md), for the simultaneous bounds on the imaginary part and modulus of the Weyl coefficient.
- [Pointwise density bounds for the boundary imaginary part](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/pointwise-density-tests-at-the-real-boundary/pointwise-density-bounds-for-the-boundary-imaginary-part.md), for identifying the imaginary boundary value at points of symmetric differentiation.
- [The support of an absolutely continuous measure from a minimal carrier](essential-closure-of-a-minimal-carrier.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): use the scalar spectral representation of this realization, not the existence of a multiplication model alone.

## Expansion

Check the normalizations in the scalar Weyl spectral representation (9.46), (9.62) against the source. Supply the remaining boundary-measure steps of Theorem 3.27 and Corollary 3.29, in particular the almost-everywhere control of the full Weyl coefficient needed to identify $N$ up to Lebesgue-null sets with the finite positive density set.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=256), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.5, (9.86)–(9.89), pp. 241–242, (9.92) and (9.94), p. 243, and Theorem 9.27, (9.96), p. 244; essential closure in §3.2, (3.82)–(3.83), p. 116, and minimal supports in Appendix A, p. 338.
