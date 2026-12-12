# Double/debiased machine learning root-n theorem

With a Neyman-orthogonal score and cross-fitting, any nuisance estimators whose errors are small enough in product yield a root-n consistent, asymptotically normal estimator of the target, uniformly over a class of data-generating processes.

**Setting.** Let $W_1,\dots,W_n$ be i.i.d. with law $P\in\mathcal{P}_n$, and let $\psi(W;\theta,\eta)=\psi^a(W;\eta)\theta+\psi^b(W;\eta)$ be a linear Neyman-orthogonal score with $J_0=E_P[\psi^a(W;\eta_0)]$ having singular values bounded away from zero. Let $\tilde\theta$ be the cross-fitted estimator, and suppose that with probability $1-\Delta_n$ each $\hat\eta_k$ lies in a set $\mathcal{T}_n$ such that, for $\delta_n\to 0$, $\Delta_n\to 0$,

$$
\sup_{\eta\in\mathcal{T}_n}\Big\lVert\partial_r^2E_P[\psi(W;\theta_0,\eta_0+r(\eta-\eta_0))]\Big\rVert\le\delta_n/\sqrt{n}\quad\text{for }r\in(0,1),
$$

along with the first-order rate and moment conditions of Chernozhukov et al. (2018, Assumptions 3.1 and 3.2).

**Theorem (Chernozhukov et al. 2018).** Uniformly over $P\in\mathcal{P}_n$,

$$
\sqrt{n}\,\sigma^{-1}(\tilde\theta-\theta_0)=\frac{1}{\sqrt{n}}\sum_{i=1}^n\bar\psi(W_i)+o_P(1)\rightsquigarrow N(0,I_d),
$$

with $\bar\psi=-\sigma^{-1}J_0^{-1}\psi(W;\theta_0,\eta_0)$ and $\sigma^2=J_0^{-1}E_P[\psi\psi^\top](J_0^{-1})^\top$. In the partially linear model the second-order condition holds when, in each fold, $\lVert\hat m-m_0\rVert_{P,2}(\lVert\hat\ell-\ell_0\rVert_{P,2}+\lVert\hat m-m_0\rVert_{P,2})=o_P(n^{-1/2})$ for bounded $\theta_0$, for example when each error is $o_P(n^{-1/4})$.

## Depends on

- [Neyman-orthogonal score and cross-fitting](neyman-orthogonal-score.md)

## Proof depends on

None.

## Expansion

- Decompose the cross-fitted empirical score into the oracle average plus first- and second-order nuisance terms.
- Kill the first-order term by Neyman orthogonality and bound the second-order term by the curvature condition.
- Control the empirical-process remainder fold by fold using independence of $\hat\eta_k$ from the evaluation sample.

## Sources

- V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins (2018), [Double/debiased machine learning for treatment and structural parameters](https://doi.org/10.1111/ectj.12097), The Econometrics Journal 21, C1-C68.
