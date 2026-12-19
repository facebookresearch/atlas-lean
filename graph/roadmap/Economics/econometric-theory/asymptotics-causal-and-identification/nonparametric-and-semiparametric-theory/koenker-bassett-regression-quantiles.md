# Koenker-Bassett asymptotic normality and equivariance of regression quantiles

Regression quantiles are equivariant under rescaling, regression shifts and reparameterization of the design, and in the linear model with i.i.d. errors they are jointly asymptotically normal across quantile levels.

**Setting.** Let $y_i=x_i^\top\beta+u_i$, $i=1,\dots,n$, with nonstochastic $x_i\in\mathbb{R}^k$ whose first component is $1$, $n^{-1}\sum_ix_ix_i^\top\to D$ positive definite and $\max_i\lVert x_i\rVert/\sqrt{n}\to 0$; the $u_i$ are i.i.d. with distribution $F$ whose density $f$ is continuous and positive at $F^{-1}(\tau_j)$ for fixed $0<\tau_1<\dots<\tau_m<1$. Set $\beta(\tau)=\beta+F^{-1}(\tau)e_1$.

**Theorem (Koenker and Bassett 1978).** (i) As sets of minimizers, for $a>0$, $\gamma\in\mathbb{R}^k$ and nonsingular $A$: $\hat\beta(\tau;ay,X)=a\hat\beta(\tau;y,X)$, $\hat\beta(\tau;-y,X)=-\hat\beta(1-\tau;y,X)$, $\hat\beta(\tau;y+X\gamma,X)=\hat\beta(\tau;y,X)+\gamma$ and $\hat\beta(\tau;y,XA)=A^{-1}\hat\beta(\tau;y,X)$. (ii) Jointly in $j$,

$$
\big(\sqrt{n}(\hat\beta(\tau_j)-\beta(\tau_j))\big)_{j=1}^m\xrightarrow{d}N(0,\Omega\otimes D^{-1}),\qquad \omega_{jl}=\frac{\min(\tau_j,\tau_l)-\tau_j\tau_l}{f(F^{-1}(\tau_j))f(F^{-1}(\tau_l))}.
$$

## Depends on

- [Linear quantile regression estimator](linear-quantile-regression-estimator.md)

## Proof depends on

None.

## Expansion

- Verify the equivariance identities directly from the check-function objective.
- Derive the Bahadur representation $\sqrt{n}(\hat\beta(\tau)-\beta(\tau))=D^{-1}f(F^{-1}(\tau))^{-1}n^{-1/2}\sum_ix_i(\tau-\mathbf{1}\{u_i<F^{-1}(\tau)\})+o_p(1)$ from convexity.
- Apply the multivariate Lindeberg central limit theorem across quantile levels.

## Sources

- R. Koenker and G. Bassett (1978), [Regression Quantiles](https://doi.org/10.2307/1913643), Econometrica 46(1), 33-50.
