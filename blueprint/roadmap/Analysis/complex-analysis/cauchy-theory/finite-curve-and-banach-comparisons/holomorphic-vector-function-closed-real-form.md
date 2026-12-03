# A holomorphic vector function gives a closed real1-form

Let F be a complex normed space, U⊂C open, and f:C→F complex-differentiable at every z∈U. The real one-form omega_h(z)(v)=v•f(z), viewed in C→L[R]F, is real-differentiable on U. Its derivative satisfies D_R omega_h(z)(u)(v)=uv•deriv f(z), and is symmetric in u,v.

## Proof sketch

Complex differentiability gives D_R f(z)(u)=u f_prime(z). The map v↦(h↦h v) from F to the real continuous-linear maps C→F is bounded real linear, since its operator norm is at most||v||. Composing with f gives the asserted norm derivative of ω. Complex scalar commutativity gives symmetry. No C1 assumption on f_prime is used.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bounded linear operators between normed spaces](../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Sources

- Roland Schnaubelt, Spectral Theory, Karlsruhe Institute of Technology summer2025 lecture notes, dated30 July2025 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/st-skript.pdf), §5.1, Banach curve integrals and scalarization, equations(5.1)–(5.2), printed p.109.
- Atlas-Lean at public revision 80de01e6e54dd59556ce1e37960ff140876e5524, existing project mathematical source — [source edition](https://github.com/facebookresearch/atlas-lean/blob/80de01e6e54dd59556ce1e37960ff140876e5524/MathlibExt/MeasureTheory/Integral/CurveIntegral/StarConvexPoincare.lean), The actual real-differentiable/symmetric hypotheses of StarConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric, lines131–141.
- Mathlib at fixed revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Bilinear.lean), ContinuousLinearMap.smulRightL, lines516–517; bilinearRestrictScalars, lines527–544. HasFDerivAt.restrictScalars is in FDeriv/RestrictScalars.lean54–56.
