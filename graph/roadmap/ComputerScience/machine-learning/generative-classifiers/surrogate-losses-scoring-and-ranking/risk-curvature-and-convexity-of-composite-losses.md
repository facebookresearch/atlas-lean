# Risk derivatives, curvature and convexity of proper composite losses

Let $\ell$ be a proper binary probability loss with conditional risk $L$ and Bayes risk $\underline L$. Assume both partial losses are differentiable on $I=(0,1)$ and write $w(t)=\ell_{-1}'(t)/t$ there. Let $\psi:[0,1]\to V=\psi([0,1])\subseteq\mathbb R$ be an invertible link with $\psi'>0$ on $I$. Write $\lambda=\ell^\psi$ and let $L^\psi$ be its conditional risk.

The score derivatives concern only $J=\psi(I)$. For $q=\psi^{-1}$ the reciprocal derivative condition is $q'(\psi(t))=1/\psi'(t)>0$ for $t\in I$, with no derivative required at either end of $V$. For uniqueness and convexity on the closed interval $V$, assume each composite partial loss is continuous at both endpoints relative to $V$.

## Expansion

- For the probability and composite criteria (Theorems 1 and 10), establish local integrability of $w$ and the weak identities $\ell_1'=-(1-t)w$ and $\ell_{-1}'=tw$ on $I$, with $\ell_y=\lambda_y\circ\psi$ in the composite case.
- Supply the passage from the pointwise identities to the weak ones, including monotonicity of the partial losses and absolute continuity on every compact subinterval of $I$.
- State Corollary 2: for $\eta\in[0,1]$ and $t\in I$, the derivative of $L(\eta,t)$ in $t$ is $(t-\eta)w(t)$.
- Identify $w=-\underline L''$ distributionally on $I$, and pointwise for twice differentiable partial losses as in Corollary 3.
- State Corollary 11: for $\eta\in[0,1]$ and $v=\psi(t)$ with $t\in I$, the derivative of $L^\psi(\eta,v)$ in $v$ is $(t-\eta)w(t)/\psi'(t)$.
- For two such proper composite losses with the same $w$ and $\psi$, state uniqueness up to one additive constant per label on $J$, and on $V$ when both losses have continuous partial losses at the endpoints.
- State Lemma 22 for a nonnegative binary loss on a convex prediction set and a nonempty input set: convexity of both partial losses is equivalent to convexity of the conditional risk for every class probability and to convexity of empirical risk on predictors for every finite nonempty sample.
- State Theorem 24 for strictly proper $\ell$, differentiable $w>0$ and twice differentiable $\psi$ on $I$, with $q'>0$ on $J$: both partial losses of $\lambda$ are convex on $J$ (on $V$ under the endpoint continuity assumption) if and only if the following holds throughout $I$.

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
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Convex and strictly convex functions](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)

## Proof depends on

- [Derivative criterion for proper binary probability losses](properness-by-binary-loss-derivatives.md)
- [Reid-Williamson derivative criterion for proper composite losses](proper-composite-loss-derivatives.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Finite sums of convex functions are convex](../../../../Analysis/convex-analysis-and-variations/convex-functions/convex-on-finset-sum.md)
- [Second-order characterization of convexity](../../../../Analysis/convex-analysis-and-variations/convex-functions/second-order-condition-for-convexity/convex-on-iff-hessian-nonneg.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §3.2, Theorem 1, equation (2), and Corollaries 2–3, pp. 2391–2392; §§4.1–4.2, Theorem 10, Corollary 11, the discussion after Corollary 12 and the two label derivatives, pp. 2397–2398; §6, Lemma 22 and Theorem 24, equations (17)–(27), pp. 2402–2404.
- M. D. Reid and R. C. Williamson, [*Information, Divergence and Risk for Binary Experiments*](https://jmlr.org/papers/volume12/reid11a/reid11a.pdf), Journal of Machine Learning Research 12 (2011), §2.4, pp. 739–740, §4.3, proof of Theorem 7, p. 748 and §5.3, equation (32), footnote 18 and proof of Theorem 16 through (34), pp. 756–757 (distributional curvature before fair normalization, with $0$ in place of $-1$).
