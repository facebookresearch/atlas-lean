# Allingham-Sandmo comparative statics of tax evasion

In the expected-utility evasion model, more audits or stiffer penalties raise declared income, decreasing absolute risk aversion makes undeclared income grow with true income, and the response to the tax rate splits into opposing substitution and income effects.

**Setting.** Use the expected-utility tax evasion problem with parameters $0<\theta<\pi<1$, $0<p<1$, $W>0$, and assume the optimum $X^*$ is interior. Write $Y=W-\theta X^*$, $Z=W-\theta X^*-\pi(W-X^*)$, so $Z<Y$, and $R_A=-U^{\prime\prime}/U^{\prime}$.

**Theorem (Allingham and Sandmo 1972).** The optimum is differentiable in the parameters and:

1. $\partial X^*/\partial p>0$ and $\partial X^*/\partial\pi>0$;
2. if $R_A$ is strictly decreasing, then undeclared income $W-X^*$ is strictly increasing in $W$; under constant $R_A$, $\partial X^*/\partial W=1$;
3. the sign of $\partial X^*/\partial\theta$ equals the sign of

    $$
    -\big[(1-p)U^{\prime}(Y)+pU^{\prime}(Z)\big]+X^*\theta(1-p)U^{\prime}(Y)\big[R_A(Z)-R_A(Y)\big],
    $$

    so $\partial X^*/\partial\theta<0$ under constant $R_A$, while under decreasing $R_A$ the two terms have opposite signs.

## Depends on

- [Expected-utility income tax evasion problem](tax-evasion-portfolio-problem.md)

## Proof depends on

- [Expected-utility income tax evasion problem](tax-evasion-portfolio-problem.md)

## Sources

- Allingham and Sandmo (1972), Income tax evasion: a theoretical analysis, Journal of Public Economics: [doi:10.1016/0047-2727(72)90010-2](https://doi.org/10.1016/0047-2727(72)90010-2)
