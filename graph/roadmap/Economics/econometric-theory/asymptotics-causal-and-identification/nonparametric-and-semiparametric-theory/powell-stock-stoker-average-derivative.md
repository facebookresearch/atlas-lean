# Powell-Stock-Stoker density-weighted average derivative

The density-weighted average derivative of a regression function is proportional to the index coefficients of a single-index model, and its kernel U-statistic estimator is root-n consistent and asymptotically normal despite using a nonparametric density derivative.

**Setting.** Let $(Y_i,X_i)$ be i.i.d., $E Y^2<\infty$, $X\in\mathbb{R}^k$ continuously distributed with density $f$ vanishing on the boundary of its support, and $g(x)=E[Y\mid X=x]$ differentiable. Define

$$
\delta=E[f(X)\nabla g(X)]=-2E[Y\nabla f(X)],
$$

the equality following from integration by parts. Let $K$ be a symmetric kernel of order $P$ with $2P>k+2$, and $h\to 0$ with $nh^{k+2}\to\infty$ and $nh^{2P}\to 0$, under the smoothness and moment conditions of Powell, Stock and Stoker (1989).

**Theorem (Powell, Stock and Stoker 1989).** If $g(x)=G(x^\top\beta)$ with $G$ differentiable, then $\delta=E[f(X)G'(X^\top\beta)]\beta$ is proportional to $\beta$. The estimator

$$
\hat\delta=-\binom{n}{2}^{-1}\sum_{i<j}h^{-(k+1)}\nabla K\Big(\frac{X_i-X_j}{h}\Big)(Y_i-Y_j)
$$

satisfies $\sqrt{n}(\hat\delta-\delta)\xrightarrow{d}N(0,\Sigma_\delta)$ with $\Sigma_\delta=4E[r(Y,X)r(Y,X)^\top]-4\delta\delta^\top$ and $r(y,x)=f(x)\nabla g(x)-(y-g(x))\nabla f(x)$.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Derive the integration-by-parts identity and proportionality to the index coefficients.
- Write $\hat\delta$ as a second-order U-statistic and apply the Hoeffding projection.
- Show the degenerate part is negligible when $nh^{k+2}\to\infty$ and the bias is $o(n^{-1/2})$ when $nh^{2P}\to 0$.

## Sources

- J. L. Powell, J. H. Stock and T. M. Stoker (1989), [Semiparametric Estimation of Index Coefficients](https://doi.org/10.2307/1913713), Econometrica 57(6), 1403-1430.
