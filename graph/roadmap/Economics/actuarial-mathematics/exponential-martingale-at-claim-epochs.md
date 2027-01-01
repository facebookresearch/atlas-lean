# Exponential martingale at claim epochs

In the [classical risk process](classical-risk-process-from-claim-epochs.md), let $R>0$ satisfy $\lambda(M_X(R)-1)=cR$, with $M_X(R)=\mathbb E[e^{R X_1}]<\infty$. For $n\ge 0$, let

$$\mathcal F_n=\sigma(T_0,\ldots,T_{n-1},X_1,\ldots,X_n),\qquad M_n=\exp\!\left(-R\left(u+cS_n-\sum_{i=1}^n X_i\right)\right).$$

This version, used throughout, equals $\exp(-R U_{S_n})$ almost surely.

The empty history gives the trivial $\sigma$-field. Then $(M_n)_{n\ge 0}$ is a nonnegative martingale under $(\mathcal F_n)_{n\ge 0}$, with $M_0=e^{-Ru}$ and $\mathbb E[M_n]=e^{-Ru}$ for all $n$. Its increment ratio $M_{n+1}/M_n$ is the integrable random variable $e^{R(X_{n+1}-cT_n)}$, independent of $\mathcal F_n$ and of mean one. No claim in step $n+1$ is included in $\mathcal F_n$.

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): reserves and the information at each claim epoch.
- [The adjustment gap](the-adjustment-coefficient/adjustment-gap.md): the equation for $R$.

## Proof depends on

- [Strict ruin occurs at a claim epoch](strict-ruin-occurs-at-a-claim-epoch.md): the post-claim reserve formula, giving $U_{S_{n+1}}-U_{S_n}=cT_n-X_{n+1}$.
- [Mean-one exponential multiplier for a claim step](mean-one-exponential-multiplier-for-a-claim-step.md): the normalizing expectation of each independent multiplier.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), adjustment coefficient and classical ruin process.
- R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019, [author copy dated January 11, 2019](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), Example 4.2.3, product of independent mean-one factors.
