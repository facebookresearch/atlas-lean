# M-sectorial operators generate analytic evolution with the negative sign

If T is m-sectorial with vertex gamma and semi-angle theta<pi/2, -T generates a holomorphic C0 semigroup on |arg z|<pi/2-theta. The weighted semigroup exp(gamma z)exp(-zT) is bounded on every smaller sector, and ||exp(-tT)||≤exp(-gamma t) for real t≥0.

## Proof sketch

For H=0 the identity semigroup is the unique zero-space operator family and all bounds are immediate. For nonzero H, for every pi/2<phi<pi-theta, the exterior-sector bound makes -(T-gamma) right-sectorial on Sigma_phi, with bound csc(pi-phi-theta)/|lambda|. Its dense domain gives the contour construction of the analytic semigroup. The scalar shift gives the asserted semigroup for -T. On initial vectors in D(T), differentiate its squared H norm and use Re⟨u,Tu⟩≥gamma||u||²; integrate the scalar differential inequality and extend by density to prove the real-time contraction bound.

## Depends on

- [M-sectorial Hilbert-space operators](../sectorial-form-foundations/m-sectorial-hilbert-operator.md)
- [Analytic C0 semigroups](../../../../strongly-continuous-semigroups/analytic-semigroups/generator-characterizations/analytic-c0-semigroup.md)

## Proof depends on

- [Exterior-sector resolvents of every m-sectorial operator](../sectorial-form-foundations/m-sectorial-exterior-sector-resolvent.md)
- [Sectorial bounds in the generator convention](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/right-sectorial-generator-convention.md)
- [A dense sectorial domain gives the generator](../../../../strongly-continuous-semigroups/analytic-semigroups/generator-characterizations/sectorial-dense-generator.md)
- [Characterization of bounded analytic generators](../../../../strongly-continuous-semigroups/analytic-semigroups/generator-characterizations/bounded-analytic-generator-characterization.md)
- [Strict derivative of the squared norm](../../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), IX Theorem 1.24 and full rotated-semigroup proof, printed pp. 492–493; explicit generator-convention and real-energy comparison.
