# An analytic projection family on a real interval has global real-unitary transport

Let I⊂R be a connected open interval containing t0, H a complex Hilbert space, O⊂C an open neighborhood of I, and P:O→L(H) operator-norm holomorphic with P(z)^2=P(z). Assume P(t)*=P(t) for every t∈I. There exists a real-analytic U:I→L(H), locally extending holomorphically at each real point, with U(t0)=I, U(t)*U(t)=U(t)U(t)*=I and P(t)U(t)=U(t)P(t0). It satisfies U_prime(t)=K(t)U(t), K=P_prime P-P P_prime. Unitarity is asserted for real t∈I.

## Proof sketch

The operator space L(H) is complete. Locally, the Cauchy power-series theorem and coefficient bound for P give convergent differentiated series: P_prime has n-weighted coefficients and its derivative series has n(n-1)-weighted geometric majorants on every smaller disk. The exact derivative-limit theorem therefore proves P_prime holomorphic, hence K=P_prime P-P P_prime holomorphic by bounded bilinear composition. Construct local fundamental solutions for K and patch them along the real interval by uniqueness. K is norm bounded on every compact real interval. Differentiating U*U with K*=-K gives U*U=I, and the local inverse supplies UU*=I. Thus ||U||<=1, including the zero Hilbert space, and ||U_prime|| is bounded on compact intervals. At a purported finite interior endpoint, the direct real ordered-interval FTC makes U(t) norm-Cauchy. Its norm limit is unitary by continuity of adjoint and multiplication, hence invertible; the local holomorphic equation restarts from that limit. The argument works in both time directions. Locally differentiating V P U with P_prime=[K,P] gives zero, proving the transport identity. Holomorphy is local at each real point; no global complex primitive is required for real continuation.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [A local holomorphic fundamental operator has two holomorphic inverse products](local-holomorphic-fundamental-operator.md)
- [The derivative of a holomorphic projection is its commutator with the transport generator](projection-commutator-generator.md)
- [A primitive integrates to endpoint values on a finite-piece curve](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-curve-primitive-telescoping.md)
- [Integral of a derivative on an ordered interval](../../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.2, (4.9)–(4.15) and the infinite-dimensional footnote, pp. 100–102 (the complex operator ODE and its two inverse products).
- Barry Simon, *Tosio Kato’s work on non-relativistic quantum mechanics, Part 2*, Bulletin of Mathematical Sciences 9 (2019), 1950005, [Theorem 17.3](https://par.nsf.gov/servlets/purl/10093266), pp. 1950005-57–58, (17.12)–(17.23), for unitary transport on a Hilbert space. Affine rescaling gives the transport on each compact subinterval; uniqueness glues them, including the backward solution from the reference point.
- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CauchyIntegral.lean), DifferentiableOn.deriv, lines 742–745 with standing CompleteSpace E at 385; existing Cauchy power-series and coefficient-bound statements support the explicit differentiated-series route.
