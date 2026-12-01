# Moments of conditionally resampled chain-ladder factors

In the setting of the [conditional-resampling estimator](conditional-resampling-msep-estimator-for-the-chain-ladder.md), the resampled factors $\hat f^{\mathcal D_K}_0, \dots, \hat f^{\mathcal D_K}_{J-1}$ are conditionally independent given $\mathcal D_K$, and for $1 \le j \le J$

$$\mathbb E\bigl[\hat f^{\mathcal D_K}_{j-1} \bigm| \mathcal D_K\bigr] = f_{j-1}, \qquad \mathbb E\bigl[(\hat f^{\mathcal D_K}_{j-1})^2 \bigm| \mathcal D_K\bigr] = f_{j-1}^2 + \frac{\sigma_{j-1}^2}{S_{j-1}}.$$

Hence

$$\mathbb E\bigl[(\prod_{l=k^*}^{j-1} \hat f^{\mathcal D_K}_l - \prod_{l=k^*}^{j-1} f_l)^2 \bigm| \mathcal D_K\bigr] = \prod_{l=k^*}^{j-1}\bigl(f_l^2 + \sigma_l^2/S_l\bigr) - \prod_{l=k^*}^{j-1} f_l^2.$$

Multiplied by $X_{k,k^*}^2$, with $f_l$ and $\sigma_l^2$ replaced by their estimates $\hat f_l$ and $\hat\sigma_l^2$, the right-hand side is the second term of the conditional-resampling estimator.

## Depends on

- [Conditional-resampling estimator of the chain-ladder prediction error](conditional-resampling-msep-estimator-for-the-chain-ladder.md): the resampled factors.

## Proof depends on

- [Conditional expectation](../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): given $\mathcal D_K$ the $X_{k,j-1}$ are fixed and the $\tilde\varepsilon_{k,j}$ are independent of $\mathcal D_K$ and of each other, so $\hat f^{\mathcal D_K}_{j-1} = f_{j-1} + \sigma_{j-1} S_{j-1}^{-1}\sum_k \sqrt{X_{k,j-1}}\,\tilde\varepsilon_{k,j}$ has conditional mean $f_{j-1}$ and conditional second moment $f_{j-1}^2 + \sigma_{j-1}^2 S_{j-1}^{-2}\sum_k X_{k,j-1} = f_{j-1}^2 + \sigma_{j-1}^2/S_{j-1}$; conditional independence across $j$ gives the product formula.

## Sources

- M. Buchwalder, H. Bühlmann, M. Merz and M. V. Wüthrich, "The mean square error of prediction in the chain ladder reserving method (Mack and Murphy revisited)", *ASTIN Bulletin* 36(2):521–542, 2006, <https://doi.org/10.2143/AST.36.2.2017933>, (4.19)–(4.20), printed pp. 531–532.
