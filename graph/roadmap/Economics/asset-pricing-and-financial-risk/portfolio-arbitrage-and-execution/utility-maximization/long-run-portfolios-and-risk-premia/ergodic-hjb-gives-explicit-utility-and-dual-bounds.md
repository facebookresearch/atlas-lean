# Ergodic HJB equation gives explicit utility and dual bounds

In the [long-run portfolio choice with power utility](long-run-portfolio-choice-with-power-utility.md), suppose $v \in C^2(E)$ and $\lambda \in \mathbb R$ solve the ergodic Hamilton–Jacobi–Bellman equation

$$pr - \frac q2\mu'\Sigma^{-1}\mu + \frac12\nabla v'(A - q\Upsilon'\Sigma^{-1}\Upsilon)\nabla v + \nabla v'(b - q\Upsilon'\Sigma^{-1}\mu) + \frac12\operatorname{tr}(AD^2v) = \lambda,$$

and that the martingale problem for the generator with the same diffusion matrix and drift

$$\hat b = \Big(\frac{1}{1 - p}(\mu + \Upsilon\nabla v),\ b - q\Upsilon'\Sigma^{-1}\mu + (A - q\Upsilon'\Sigma^{-1}\Upsilon)\nabla v\Big)$$

has a unique solution $(\hat P^{(r, y)})$. Then $\pi = \frac{1}{1 - p}\Sigma^{-1}(\mu + \Upsilon\nabla v)$ and $\eta = \nabla v$ satisfy

$$E^y_P[(X^\pi_T)^p] = e^{\lambda T + v(y)}E^y_{\hat P}[e^{-v(Y_T)}], \qquad E^y_P[(M^\eta_T)^q]^{1-p} = e^{\lambda T + v(y)}E^y_{\hat P}[e^{-v(Y_T)/(1-p)}]^{1-p}.$$

## Depends on

- [Long-run portfolio choice with power utility](long-run-portfolio-choice-with-power-utility.md)

## Proof route

Decompose $Z = \rho W + \bar\rho B$ with $B$ independent of $W$, and let $D$ be the stochastic exponential that changes the drift of $(R, Y)$ from $(\mu, b)$ to $\hat b$; by uniqueness of both martingale problems, $P^y$ and $\hat P^y$ are equivalent on each $\mathcal F_t$ with density $D_t$. Itô's formula applied to $v(Y_t)$, together with the HJB equation, writes $(X^\pi_T)^p$ as $e^{\lambda T + v(y) - v(Y_T)}D_T$, and $(M^\eta_T)^q$ as $e^{(\lambda T + v(y) - v(Y_T))/(1-p)}$ times the same density, which gives both identities.

## Sources

- P. Guasoni and S. Robertson, "Portfolios and risk premia for the long run", *The Annals of Applied Probability* 22(1):239–284, 2012, <https://doi.org/10.1214/11-AAP767>, read from the IMS electronic reprint arXiv:1203.1399v1, which differs from the original only in pagination and typographic detail: Section 2.1, Theorem 7 and Remark 8; Appendix B, the proof of Theorem 7.
