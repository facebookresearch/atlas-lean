# Algebraic-function reduction in the Risch algorithm

Let $(F,\delta)$ be a differential field of characteristic $0$, given as an effective tower over its constant field, and let $t$ be transcendental over $F$ with a derivation that the algorithm supports: $t$ is a primitive or logarithmic generator ($\delta t\in F$, for example $\delta t=1$ when algebraic functions of $t$ over constants are integrated) or an exponential one ($\delta t/t=\delta u$ with $u\in F$). Let $E=F(t,y)$ be a finite algebraic extension of $F(t)$ with $y$ algebraic over $F(t)$. The derivation extends uniquely from $F(t)$ to $E$, and we assume that $E$ has no constants beyond those of $F$. The value of $\delta t$ is part of the data: on the same curve over $\mathbb Q(t)$, $\delta t=0$ and $\delta t=1$ give different integration problems.

The algebraic-function step of the Risch algorithm reduces elementary integration in $E$ to Hermite reduction, residue computation, a divisor problem, and integration in $F$: the required logarithmic factors exist only when suitable nonzero integer multiples of the candidate degree-zero divisors are principal.

This reduction is decidable when integration in the lower field $F$ and the residue operations are effective, arithmetic and principality testing for divisors are effective, and the constant field admits a decision procedure for whether a candidate divisor class has finite order. In Risch's original setting, the constant field is algebraically closed, has finite transcendence degree over $\mathbb Q$ with an explicit transcendence basis, and good reductions of the curve provide the required finite bounds.

## Expansion

This algebraic part should be expanded into:

1. Hermite reduction, Puiseux expansions, and residue extraction on an algebraic function field;
2. construction of the candidate degree-zero divisors and the relation between logarithmic factors and principal integer multiples; and
3. divisor-class order testing, the finite-field bounds used under Risch's hypotheses, and reconstruction of the logarithmic factors.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Liouville's structure theorem for elementary antiderivatives](liouville-theorem-elementary-antiderivatives.md)

## Proof depends on

- [Risch decision procedure for a purely transcendental elementary tower](risch-decision-purely-transcendental-tower.md)

## Sources

- R. H. Risch, "The problem of integration in finite terms," *Trans. Amer. Math. Soc.* 139 (1969), 167–189, <https://doi.org/10.1090/S0002-9947-1969-0237477-8>.
- R. H. Risch, "The solution of the problem of integration in finite terms," *Bull. Amer. Math. Soc.* 76 (1970), 605–608 (pp. 606–607), <https://doi.org/10.1090/S0002-9904-1970-12454-5>.
- B. M. Trager, *Integration of Algebraic Functions*, PhD thesis, Massachusetts Institute of Technology (1984).
- M. Bronstein, "Integration of elementary functions," *J. Symbolic Comput.* 9 (1990), 117–173.
- M. Bronstein, "Integration and differential equations in computer algebra," *Programming and Computer Software* 18 (1992), 201–217 (§2.2.4).
