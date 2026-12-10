# The equilibrium price index in Chaney's model

In [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md), fix one differentiated sector and drop its index ($\mu$, $\sigma$, $\gamma$, $\tau_{ij}$, $f_{ij}$ are that sector's). Let the dividend per share be some $\pi \ge 0$, so that incomes are $Y_k = (1 + \pi)w_kL_k$, with world output $Y = \sum_k Y_k$, and normalize the mass of potential entrants of country $k$ to $w_kL_k$. For a destination $j$, a number $P_j > 0$ is a *price index consistent with selection* if

$$P_j^{1-\sigma} = \sum_{k=1}^{N} w_kL_k\int_{\bar\varphi_{kj}}^{\infty}\Bigl(\frac{\sigma}{\sigma-1}\frac{w_k\tau_{kj}}{\varphi}\Bigr)^{1-\sigma}dG(\varphi), \qquad G(\varphi) = 1 - \varphi^{-\gamma}\ (\varphi \ge 1),$$

where

$$\bar\varphi_{kj} = \lambda_1(f_{kj}/Y_j)^{1/(\sigma-1)}w_k\tau_{kj}/P_j$$

are the [export productivity thresholds](export-productivity-threshold.md) at $(Y_j, P_j)$, and these thresholds all satisfy $\bar\varphi_{kj} > 1$ (the model's assumption that trade barriers are high).

**Theorem.** Define the remoteness index $\theta_j > 0$ of $j$ by

$$\theta_j^{-\gamma} = \sum_{k=1}^{N}\frac{Y_k}{Y}(w_k\tau_{kj})^{-\gamma}f_{kj}^{-[\gamma/(\sigma-1) - 1]}.$$

Any price index consistent with selection equals

$$P_j = \lambda_2\,Y_j^{1/\gamma - 1/(\sigma-1)}\,\theta_j, \qquad \lambda_2^{\gamma} = \Bigl(\frac{\gamma - (\sigma - 1)}{\gamma}\Bigr)\Bigl(\frac{\sigma}{\mu}\Bigr)^{\gamma/(\sigma-1) - 1}\Bigl(\frac{\sigma}{\sigma-1}\Bigr)^{\gamma}\frac{1 + \pi}{Y}.$$


## Depends on

- [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md)
- [The export productivity threshold in Chaney's model](export-productivity-threshold.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, the price index (5), and Section II, "Equilibrium Price Indices", equation (8) with the remoteness index $\theta_j$ and $\lambda_2$ from footnote 9 (which treats $\pi$ and $Y$ as given, as this page does). (Read in the published version.)
