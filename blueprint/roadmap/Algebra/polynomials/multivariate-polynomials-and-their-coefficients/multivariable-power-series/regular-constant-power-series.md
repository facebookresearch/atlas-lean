# A regular scalar remains regular in multivariable power series

Let $A$ be a commutative ring, $a\in A$, and $\sigma$ any type of variables. If multiplication by $a$ is injective on $A$, then multiplication by the constant series $C(a)$ is injective on $A[[\sigma]]$. The variables need not form a finite set.

## Proof sketch

If $C(a)f=0$, the coefficient formula gives $a\operatorname{coeff}_n(f)=0$ for every finite multi-index $n$. Injectivity on $A$ makes each coefficient zero, so coefficient extensionality gives $f=0$. Applying this zero-kernel argument to a difference proves injectivity.

## Depends on

- [multivariable power series](multivariable-power-series.md)

## Proof depends on

- [constant series multiplication coefficient](constant-series-multiplication-coefficient.md)

## Sources

- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean), coeff_C_mul and coeff_mul_C, lines419–425; series equality is coefficientwise. The proof is the direct coefficient calculation, not a formal-group assumption.
