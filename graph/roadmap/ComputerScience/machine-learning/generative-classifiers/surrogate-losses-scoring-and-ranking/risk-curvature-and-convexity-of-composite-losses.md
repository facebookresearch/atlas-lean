# Risk derivatives, curvature and convexity of proper composite losses

Let $\ell$ be a differentiable proper binary probability loss with conditional risk $L$, Bayes risk $\underline L$ and weight $w(t)=\ell_{-1}'(t)/t$ on $I=(0,1)$. For an invertible link $\psi:[0,1]\to V=\psi([0,1])\subseteq\mathbb R$, differentiable with $\psi'>0$ on $I$, write $\lambda=\ell^\psi$ and let $L^\psi$ be its conditional risk. The weight and link determine the partial losses up to constants and give a criterion for their convexity.

## Expansion

- State Corollary 2: for $\eta\in[0,1]$ and $t\in I$, the derivative of $L(\eta,t)$ in $t$ is $(t-\eta)w(t)$.
- Identify $w=-\underline L''$ distributionally on $I$, and pointwise for twice differentiable partial losses as in Corollary 3.
- State Corollary 11: for $\eta\in[0,1]$ and $v=\psi(t)$ with $t\in I$, the derivative of $L^\psi(\eta,v)$ in $v$ is $(t-\eta)w(t)/\psi'(t)$.
- For two such composite losses with the same $w$ and $\psi$, state that their partial losses differ on $V$ by a constant for each label.
- State Lemma 22 for a nonnegative binary loss on a convex prediction set and a nonempty input set: convexity of both partial losses is equivalent to convexity of the conditional risk for every class probability and to convexity of empirical risk on predictors for every finite nonempty sample.
- State Theorem 24 for strictly proper $\ell$, differentiable $w>0$ and twice differentiable $\psi$ with $(\psi^{-1})'>0$: both partial losses of $\lambda$ are convex on $V$ if and only if the following holds throughout $I$.

    $$
    -\frac{1}{t}\le\frac{w'(t)}{w(t)}-\frac{\psi''(t)}{\psi'(t)}\le\frac{1}{1-t}.
    $$

## Depends on

- [Conditional risk of a binary loss](conditional-risk-of-a-binary-loss.md)
- [Proper and strictly proper losses for binary probability estimates](proper-binary-probability-loss.md)
- [Link for binary probability estimates](binary-probability-link.md)
- [Proper composite binary loss](binary-composite-loss.md)
- [Fréchet differentiability at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Weak derivative of order `m` on a set](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Convex and strictly convex functions](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

- [Derivative criterion for proper binary probability losses](properness-by-binary-loss-derivatives.md)
- [Reid-Williamson derivative criterion for proper composite losses](proper-composite-loss-derivatives.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Finite sums of convex functions are convex](../../../../Analysis/convex-analysis-and-variations/convex-on-finset-sum.md)
- [Second-order characterization of convexity](../../../../Analysis/convex-analysis-and-variations/second-order-condition-for-convexity/convex-on-iff-hessian-nonneg.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §3.2, Corollaries 2–3, pp. 2391–2392; §§4.1–4.2, Theorem 10, Corollary 11, the discussion after Corollary 12 and the two label derivatives, pp. 2397–2398; §6, Lemma 22 and Theorem 24, equations (17)–(27), pp. 2402–2404.
- M. D. Reid and R. C. Williamson, [*Information, Divergence and Risk for Binary Experiments*](https://jmlr.org/papers/volume12/reid11a/reid11a.pdf), Journal of Machine Learning Research 12 (2011), §2.4, pp. 739–740, §4.3, proof of Theorem 7, p. 748 and §5.3, equation (32), footnote 18 and proof of Theorem 16 through (34), pp. 756–757 (distributional curvature before fair normalization, with $0$ in place of $-1$).
