# Joint and iterated coefficients of a formal series

Let $R$ be a commutative semiring with identity. Let $w=(w_i)_{i\in I}$ be indeterminates indexed by an arbitrary set $I$, possibly empty, and let $z$ be a distinct indeterminate. Write $\Phi$ for the isomorphism that groups terms by the power of $z$, with coefficients in $R[[w]]$. For $F\in R[[z,w]]$, $n\in\mathbb N$ and a finitely supported exponent vector $\alpha:I\to\mathbb N$,

$$
[w^\alpha]\bigl([z^n]\Phi(F)\bigr)=[z^n w^\alpha]F.
$$

Brackets mean coefficient extraction. The monomial $w^\alpha$ is the product of $w_i^{\alpha(i)}$ over the support of $\alpha$, with empty product $1$.

## Related results

- [Regrouping a formal series by a distinguished variable](series-in-one-distinguished-variable.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_coeff_optionEquivLeft](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Equiv.lean#L129 "MvPowerSeries.coeff_coeff_optionEquivLeft").
