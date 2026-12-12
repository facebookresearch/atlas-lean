# Two-sided sustainability tests in a small open economy with one consumption good

The source notes a case in which its one-sided tests become two-sided. Take the economy of [one-sided unsustainability tests](one-sided-unsustainability-tests.md) with a single consumption good $C$, used as numeraire ($P = 1$), so that green NNP is $Y = C^\ast + Q\cdot I^\ast$. Suppose the economy is small and open, so that investment prices $Q$ are exogenous world prices, and the interest rate $R$ is constant. Let $C^m(t)$ be maximum sustainable consumption at $t$, defined like $U^m$ with consumption in place of utility. Call the economy *sustainable in consumption at $t$* if $C^\ast(t) \le C^m(t)$.

**Theorem.** Suppose that at a time $t$, $C^m(t) = Y(t)$. Then:

1. $Q(t)\cdot I^\ast(t) \ge 0$ if and only if $C^\ast(t) \le C^m(t)$, and the same holds with strict inequalities;
2. if moreover $\dot Y = R\,Q\cdot I^\ast$ at $t$ with $R > 0$, then $\dot Y(t) \ge 0$ if and only if $C^\ast(t) \le C^m(t)$.

**Proof.** *Part 1.* $C^m(t) - C^\ast(t) = Y(t) - C^\ast(t) = Q(t)\cdot I^\ast(t)$.

*Part 2.* With $R > 0$, $\dot Y(t)$ and $Q(t)\cdot I^\ast(t)$ have the same sign. Apply part 1.

The hypothesis $C^m = Y$ is the source's: it derives it from the present-value equivalence (16) of [green NNP](green-nnp-equals-the-interest-weighted-present-value-of-consumption.md) and the exogeneity of prices, which make green NNP the largest constant consumption the economy can finance. That derivation is not proved here, so $C^m = Y$ is a hypothesis. The source also states two negative claims, which are held:

- with multiple consumption goods the deduction fails unless utility is linear, because the Divisia price index differs between the optimal and the maximum sustainable paths;
- it cannot apply to the world economy, where prices are not exogenous.

## Depends on

- [One-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md)

## Proof depends on

None.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 2.3, the paragraph after Proposition 2 on small open economies with one consumption good, printed p. 619.
