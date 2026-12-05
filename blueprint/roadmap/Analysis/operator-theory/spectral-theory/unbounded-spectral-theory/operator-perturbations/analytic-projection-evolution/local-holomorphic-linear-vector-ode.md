# A bounded holomorphic linear vector equation has a unique local holomorphic solution

Let E be a complex Banach space, O⊂C open, z0∈O, Q:O→L(E) operator-norm holomorphic, and x0∈E. There exists r>0 with B(z0,r)⊂O and a unique holomorphic y:B(z0,r)→E satisfying y(z0)=x0 and y_prime(z)=Q(z)y(z) throughout that disk.

## Proof sketch

Choose a closed disk inside the parameter domain on which ||Q||<=M. Set h0=x0. Using the exact native disk-primitive theorem, let h_(n+1) be a primitive of f_n(z)=Q(z)h_n(z), normalized to vanish at z0. Its complex HasDerivAt gives HasFDerivAt over C; restricting scalars to R identifies its real differential with ω_n(z)(v)=v•f_n(z). The complex-function/real-one-form dictionary and finite-segment primitive FTC represent h_(n+1) along every radial segment. Induction gives ||h_n(z)||<=||x0|| M^n|z-z0|^n/n!. The existing real exponential series therefore bounds the value series uniformly on smaller disks. For S_N=sum_(n≤N)h_n, finite linearity gives S_N_prime=Q S_(N-1), N≥1. Uniform value convergence and the local bound for Q give uniform derivative convergence Q S_(N-1)→Qy. The exact derivative-limit theorem yields holomorphic y=sum h_n with y_prime=Qy. For uniqueness restrict two solutions to a radial segment; the difference satisfies a real integral norm inequality with coefficient |z-z0|M and zero initial value. Gronwall gives zero. No infinite product/sum interchange or finite-dimensional hypothesis is used.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)

## Proof depends on

- [A holomorphic function on a disk has a complex primitive](../../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/holomorphic-function-has-primitive-on-disc.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)
- [A primitive integrates to endpoint values on a finite-piece curve](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/finite-curve-primitive-telescoping.md)
- [Gronwall inequality in integral form](../../../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [A complex vector function defines the corresponding real1-form integral](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/complex-function-one-form-integral-dictionary.md)
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.2 equation (4.9) and its full successive-approximation footnote, printed p. 100; explicit vector-valued norm-series version.
