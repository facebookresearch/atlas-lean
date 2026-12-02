# The equilibrium price index in Chaney's model

In [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md), fix one differentiated sector and drop its index ($\mu$, $\sigma$, $\gamma$, $\tau_{ij}$, $f_{ij}$ are that sector's). Let the dividend per share be some $\pi \ge 0$, so that incomes are $Y_k = (1 + \pi)w_kL_k$, with world output $Y = \sum_k Y_k$, and normalize the mass of potential entrants of country $k$ to $w_kL_k$. For a destination $j$, a number $P_j > 0$ is a *price index consistent with selection* if

$$P_j^{1-\sigma} = \sum_{k=1}^{N} w_kL_k\int_{\bar\varphi_{kj}}^{\infty}\Bigl(\frac{\sigma}{\sigma-1}\frac{w_k\tau_{kj}}{\varphi}\Bigr)^{1-\sigma}dG(\varphi), \qquad G(\varphi) = 1 - \varphi^{-\gamma}\ (\varphi \ge 1),$$

where

$$\bar\varphi_{kj} = \lambda_1(f_{kj}/Y_j)^{1/(\sigma-1)}w_k\tau_{kj}/P_j$$

are the [export productivity thresholds](export-productivity-threshold.md) at $(Y_j, P_j)$, and these thresholds all satisfy $\bar\varphi_{kj} \ge 1$ (the model's assumption that trade barriers are high).

**Theorem.** Define the remoteness index $\theta_j > 0$ of $j$ by

$$\theta_j^{-\gamma} = \sum_{k=1}^{N}\frac{Y_k}{Y}(w_k\tau_{kj})^{-\gamma}f_{kj}^{-[\gamma/(\sigma-1) - 1]}.$$

Any price index consistent with selection equals

$$P_j = \lambda_2\,Y_j^{1/\gamma - 1/(\sigma-1)}\,\theta_j, \qquad \lambda_2^{\gamma} = \Bigl(\frac{\gamma - (\sigma - 1)}{\gamma}\Bigr)\Bigl(\frac{\sigma}{\mu}\Bigr)^{\gamma/(\sigma-1) - 1}\Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{\gamma}\frac{1 + \pi}{Y},$$

and this $P_j$ is one exactly when the thresholds $\lambda_1(f_{kj}/Y_j)^{1/(\sigma-1)}w_k\tau_{kj}/P_j$ at it are all at least $1$.

**Proof.** For $a \ge 1$ and $\gamma > \sigma - 1$, the function $\varphi \mapsto \gamma\varphi^{\sigma-2-\gamma}$ has antiderivative $\gamma\varphi^{\sigma-1-\gamma}/(\sigma - 1 - \gamma)$, which tends to $0$ at $\infty$ because $\sigma - 1 - \gamma < 0$, so

$$\int_a^{\infty}\varphi^{\sigma-1}\,dG(\varphi) = \int_a^\infty\gamma\varphi^{\sigma-2-\gamma}\,d\varphi = \frac{\gamma}{\gamma - \sigma + 1}a^{-(\gamma-\sigma+1)}.$$

Applying this with $a = \bar\varphi_{kj} \ge 1$, the defining equation becomes

$$P_j^{1-\sigma} = \Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{1-\sigma}\frac{\gamma}{\gamma-\sigma+1}\sum_k w_kL_k(w_k\tau_{kj})^{1-\sigma}\bar\varphi_{kj}^{-(\gamma-\sigma+1)}.$$

Substituting

$$\bar\varphi_{kj}^{-(\gamma-\sigma+1)} = \lambda_1^{-(\gamma-\sigma+1)}(f_{kj}/Y_j)^{-(\gamma-\sigma+1)/(\sigma-1)}(w_k\tau_{kj})^{-(\gamma-\sigma+1)}P_j^{\gamma-\sigma+1}$$

and $w_kL_k = Y_k/(1 + \pi)$, and using $(\gamma - \sigma + 1)/(\sigma - 1) = \gamma/(\sigma-1) - 1$, gives

$$P_j^{1-\sigma} = C\,P_j^{\gamma-\sigma+1}\,Y_j^{\gamma/(\sigma-1) - 1}\,\frac{Y}{1+\pi}\,\theta_j^{-\gamma}, \qquad C = \Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{1-\sigma}\frac{\gamma}{\gamma-\sigma+1}\lambda_1^{-(\gamma-\sigma+1)}.$$

For $P_j > 0$ this is equivalent to

$$P_j^{-\gamma} = C\,Y_j^{\gamma/(\sigma-1)-1}\,Y\theta_j^{-\gamma}/(1 + \pi),$$

whose right side is a positive constant. So a price index consistent with selection solves this equation, which has exactly one positive solution,

$$P_j = \Bigl(\frac{1+\pi}{CY}\Bigr)^{1/\gamma}Y_j^{-(\gamma-\sigma+1)/(\gamma(\sigma-1))}\theta_j,$$

and $-(\gamma-\sigma+1)/(\gamma(\sigma-1)) = 1/\gamma - 1/(\sigma-1)$. Conversely, if the thresholds at this $P_j$ are all at least $1$, the computation above applies to it and runs backwards, so it satisfies the defining equation and is consistent with selection; if some threshold is below $1$, it is not one, by definition. Finally, with

$$\lambda_1^{\gamma-\sigma+1} = (\sigma/\mu)^{(\gamma-\sigma+1)/(\sigma-1)}(\sigma/(\sigma-1))^{\gamma-\sigma+1},$$

$$\frac{1+\pi}{CY} = \Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{\sigma-1}\frac{\gamma-\sigma+1}{\gamma}\Bigl(\frac{\sigma}{\mu}\Bigr)^{\gamma/(\sigma-1)-1}\Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{\gamma-\sigma+1}\frac{1+\pi}{Y} = \lambda_2^{\gamma}.$$

## Depends on

- [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md)
- [The export productivity threshold in Chaney's model](export-productivity-threshold.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, the price index (5), and Section II, "Equilibrium Price Indices", equation (8) with the remoteness index $\theta_j$ and $\lambda_2$ from footnote 9 (which treats $\pi$ and $Y$ as given, as this page does). The source states (8) as the result of plugging (7) into (5); the page carries out the integration and the solution. (Read in the published version.)
