# Type(B) eigenvalues obey a two-sided shifted exponential estimate

Let c,C≥0 and a real-normalized form-holomorphic eigenbranch satisfy lambda+c≥0 and |lambda_prime|≤C(lambda+c) on a neighborhood of a real closed interval [s,t]. For any a,b∈[s,t], e^(−C|b−a|)(lambda(a)+c)≤lambda(b)+c≤e^(C|b−a|)(lambda(a)+c), and |lambda(b)−lambda(a)|≤(lambda(a)+c)(e^(C|b−a|)−1). If C=0 the branch is constant on the comparison interval [s,t]. In particular the preceding uniform form-energy constants yield these bounds for every such branch in J.

## Proof sketch

Put w=lambda+c≥0. Integrate w_prime≤Cw from a to b when a≤b; affine translation to [0,b−a] and the existing integral Gronwall theorem give w(b)≤e^(C(b−a))w(a). Apply the same argument to the reflected path when b≤a. Applying this upper bound with a,b interchanged gives the lower bound. If w(b)≥w(a), the difference is bounded by w(a)(e^d−1); otherwise use the lower bound and 1−e^(−d)≤e^d−1 for d=C|b−a|≥0. This proves the absolute difference estimate without integrating an exponential or dividing by C. For C=0 the two bounds make w constant.

## Depends on

- [Type(B) form-holomorphic eigenbranches satisfy a uniform relative growth bound](type-b-relative-eigenvalue-growth.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Gronwall inequality in integral form](../../../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Affine scaling of an oriented interval integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)
- [Power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [checked source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII Theorem4.21 and (4.55), printed p.408; the printed formula assumes a positive denominator b_prime.
