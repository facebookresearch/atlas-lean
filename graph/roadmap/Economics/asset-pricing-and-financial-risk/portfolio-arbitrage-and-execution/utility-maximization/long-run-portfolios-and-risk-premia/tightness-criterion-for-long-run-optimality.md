# Tightness criterion for long-run optimality

In the [long-run portfolio choice with power utility](long-run-portfolio-choice-with-power-utility.md), under the assumptions of the [HJB bounds](ergodic-hjb-gives-explicit-utility-and-dual-bounds.md), suppose further that the random variables $(Y_t)_{t \ge 0}$ are tight in $E$ under $\hat P^y$ for each $y \in E$, and that $\sup_E F < \infty$, where

$$F = \Big(pr - \lambda - \frac q2\mu'\Sigma^{-1}\mu + \frac q2\nabla v'\Upsilon'\Sigma^{-1}\Upsilon\nabla v\Big)e^{-v} \quad \text{if } p < 0,$$

$$F = \Big(pr - \lambda - \frac q2\mu'\Sigma^{-1}\mu - \frac q2\nabla v'(A - \Upsilon'\Sigma^{-1}\Upsilon)\nabla v\Big)e^{-v/(1-p)} \quad \text{if } 0 < p < 1.$$

Then $\pi = \frac{1}{1 - p}\Sigma^{-1}(\mu + \Upsilon\nabla v)$ and $\eta = \nabla v$ form a long-run optimal pair.

## Depends on

- [Long-run portfolio choice with power utility](long-run-portfolio-choice-with-power-utility.md)

## Proof depends on

- [Ergodic HJB equation gives explicit utility and dual bounds](ergodic-hjb-gives-explicit-utility-and-dual-bounds.md)
- [Power-utility duality bound by Hölder's inequality](power-utility-duality-bound-by-hoelder.md)

## Proof route

By the HJB identities, the long-run optimality gap equals

$$\frac1p\big(\frac1T\log E^y_{\hat P}[e^{-v(Y_T)/(1-p)}]^{1-p} - \frac1T\log E^y_{\hat P}[e^{-v(Y_T)}]\big).$$

Tightness gives $\liminf_T \frac1T\log E^y_{\hat P}[\varphi(Y_T)] \ge 0$ for positive continuous $\varphi$, which controls one of the two terms, and the bound on $F$, through Itô's formula for $e^{-v(Y)}$ or $e^{-v(Y)/(1-p)}$ under $\hat P^y$, bounds the growth of the other, so the gap tends to zero.

## Sources

- P. Guasoni and S. Robertson, "Portfolios and risk premia for the long run", *The Annals of Applied Probability* 22(1):239–284, 2012, <https://doi.org/10.1214/11-AAP767>, read from the IMS electronic reprint arXiv:1203.1399v1, which differs from the original only in pagination and typographic detail: Section 2.1, Theorem 9; Appendix B, the proof of Theorem 9 with Lemmas 28 and 29.
