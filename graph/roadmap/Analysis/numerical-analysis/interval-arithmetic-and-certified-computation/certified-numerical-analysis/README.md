# Certified numerical analysis

## A. Rational interval certificates

- [Rational interval](rat-interval.md)
- [Interval enclosure](encloses.md)
- [Interval addition](add.md)
- [Interval negation](neg.md)
- [Interval subtraction](sub.md)
- [Outward rounding of a rational interval](round-out.md)
- [Width](width.md)
- [Mid](mid.md)
- [Of Rat](of-rat.md)
- [Of Center](of-center.md)
- [An enclosing interval has nonnegative width](width-nonneg.md)
- [The midpoint approximates an enclosed value](abs-sub-mid-le.md)
- [Encloses of Rat](encloses-of-rat.md)
- [Widening an interval keeps an enclosure](widen.md)
- [Interval negation is sound](neg-2.md)
- [Interval subtraction is sound](sub-2.md)
- [A nonnegative lower endpoint certifies nonnegativity](nonneg.md)
- [A nonpositive upper endpoint certifies nonpositivity](nonpos.md)
- [Exp Partial Sum](exp-partial-sum.md)
- [Rational remainder bound for the exponential](exp-remainder-bound.md)
- [Taylor enclosure of the exponential](exp-interval.md)
- [Exp Interval width](exp-interval-width.md)
- [Certified interval for e](exp-one-interval.md)
- [Endpoints of the certified interval for e](exp-one-interval-eq.md)

## B. Root bracketing and uniqueness

- [Root bracketing](exists-root-of-nonneg-of-nonpos.md)
- [Root uniqueness](root-unique-of-strict-mono-on.md)
- [Unique root of a decreasing function](exists-unique-root-of-strict-anti-on.md)

## C. Certified bisection

- [One bisection step](bisect-step.md)
- [Bisection run](bisect-run.md)
- [Bisect Step width](bisect-step-width.md)
- [Bisect Run width](bisect-run-width.md)
- [A bisection step keeps the bracket ordered and nested](bisect-step-le.md)
- [Bisection brackets stay ordered and nested](bisect-run-le.md)
- [Certified bisection keeps the sign bracket](bisect-run-sign.md)
- [Exists sign Certified](exists-sign-certified.md)

## D. Quadrature and Taylor truncation bounds

- [Taylor truncation bound](abs-sub-taylor-sum-le.md)

## F. Provenance records

- [Certified Root](certified-root.md)
- [Certified root from bisection](of-bisection.md)
- [Provenance record of a numerical capstone](provenance.md)
- [Enclosure](enclosure.md)
- [Root mem](root-mem.md)
- [Every root in the bracket is the certified root](eq-root.md)
- [The midpoint of a certified root enclosure is within half the tolerance](abs-sub-mid-le-2.md)

## G. Capstone: `x + exp x = 2`

- [Recorded bisection decisions for x + e^x = 2](equilibrium-decisions.md)
- [Equilibrium strict Mono](equilibrium-strict-mono.md)
- [Sign Certified equilibrium](sign-certified-equilibrium.md)
- [Certified enclosure of the equilibrium root](bisect-run-equilibrium-decisions.md)

## H. Fixed-point bounds for the exponential

- [Fixed-point upper bound for the exponential](exp-le-to-real-exp-ub.md)
- [Fixed-point lower bound for the exponential](to-real-exp-lb-le-exp.md)
- [Fixed-point upper bound for (exp x − 1)/x](expm1-div-le-to-real-expm1-div-ub.md)
