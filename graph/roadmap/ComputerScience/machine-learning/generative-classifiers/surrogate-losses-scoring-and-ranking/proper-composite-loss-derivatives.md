# Reid-Williamson derivative criterion for proper composite losses

Let $\psi:[0,1]\to V=\psi([0,1])\subseteq\mathbb R$ be an invertible link, differentiable on $[0,1]$ (one-sidedly at $0$ and $1$), with $\psi'(t)>0$ for $0<t<1$. Let $\lambda=\ell^\psi$ be a composite loss whose partial losses are differentiable on $V$ (one-sidedly at its ends), so the probability-scale losses are $\ell_y(t)=\lambda_y(\psi(t))$ for $y\in\{-1,1\}$ and $t\in[0,1]$.

Then $\lambda$ is proper composite if and only if there is a function $w:(0,1)\to[0,\infty)$ satisfying the following pointwise identities:

$$
-\frac{\lambda_1'(\psi(t))}{1-t}
=\frac{\lambda_{-1}'(\psi(t))}{t}
=\frac{w(t)}{\psi'(t)}=:\rho(t)\ge 0\qquad(0<t<1).
$$

Primes on $\lambda_y$ denote ordinary derivatives with respect to the prediction $v$.

## Depends on

- [Conditional risk of a binary loss](conditional-risk-of-a-binary-loss.md)
- [Proper and strictly proper losses for binary probability estimates](proper-binary-probability-loss.md)
- [Link for binary probability estimates](binary-probability-link.md)
- [Proper composite binary loss](binary-composite-loss.md)
- [Fréchet differentiability at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative criterion for proper binary probability losses](properness-by-binary-loss-derivatives.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §4.1, Theorem 10, equation (9) and proof, and Corollary 11, equation (10), p. 2397 (pointwise derivative criterion with positive link derivative as in the proof); §3.2, equation (2), p. 2391 (weight).
