# Local PL condition for overparameterized nonlinear systems

If an overparameterized smooth map $F : \mathbb{R}^m \to \mathbb{R}^n$ ($m \ge n$) has tangent kernel $DF(w)DF(w)^\top \succeq \mu I_n$ on a ball around $w_0$, then $\mathcal{L}(w) = \frac{1}{2}\|F(w) - y\|_2^2$ satisfies the $\mu$-PL condition there and gradient descent converges linearly to an exact interpolator.

Let $m \ge n \ge 1$ be integers, let $F : \mathbb{R}^m \to \mathbb{R}^n$ be $C^2$, let $y \in \mathbb{R}^n$, and consider the squared-error objective

$$
\mathcal{L}(w) = \frac{1}{2} \|F(w) - y\|_2^2.
$$

Define the empirical tangent kernel $K(w) = DF(w) DF(w)^\top \in \mathbb{R}^{n \times n}$. Let $w_0 \in \mathbb{R}^m$ and $R > 0$, and suppose that:

1. the loss $\mathcal{L}$ has $\beta$-Lipschitz gradient on all of $\mathbb{R}^m$ ($\beta > 0$), so that $\|\nabla \mathcal{L}(w)\|_2^2 \le 2 \beta \mathcal{L}(w)$ for every $w$;
2. the tangent kernel is uniformly well-conditioned on the closed ball $B(w_0, R)$: $\lambda_{\min}(K(w)) \ge \mu > 0$ for every $w \in B(w_0, R)$ (with the first condition this forces $\mu \le \beta$);
3. the radius satisfies $R \ge \frac{2 \sqrt{2 \beta \mathcal{L}(w_0)}}{\mu}$.

Then:

- $\mathcal{L}$ satisfies the $\mu$-Polyak–Łojasiewicz inequality $\|\nabla \mathcal{L}(w)\|_2^2 \ge 2 \mu \mathcal{L}(w)$ for every $w \in B(w_0, R)$;
- there exists a global interpolating solution $w^* \in B(w_0, R)$ with $F(w^*) = y$ (hence $\mathcal{L}(w^*) = 0$);
- gradient descent $w_{t+1} = w_t - \eta \nabla \mathcal{L}(w_t)$ with step size $0 < \eta \le 1 / \beta$ stays inside $B(w_0, R)$ for all $t \ge 0$ and satisfies

$$
\mathcal{L}(w_t) \le (1 - \eta \mu)^t \mathcal{L}(w_0).
$$

The PL inequality follows directly from

$$
\|\nabla \mathcal{L}(w)\|_2^2 = (F(w) - y)^\top K(w) (F(w) - y) \ge \mu \|F(w) - y\|_2^2 = 2 \mu \mathcal{L}(w).
$$

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Empirical neural tangent kernel](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk.md)
- [Square loss of a parametrized map](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/sq-loss.md)
- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-descent-lemma.md)
- [Sufficient decrease of a gradient step](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/gradient-descent-sufficient-decrease.md)
- [Linear convergence of gradient descent under the Polyak–Łojasiewicz inequality](../../../../../Analysis/convex-analysis-and-variations/gradient-descent/linear-convergence-under-the-polyak-lojasiewicz-inequality.md)
- [Empirical neural tangent kernel](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk.md)
- [Square loss of a parametrized map](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/sq-loss.md)
- [Polyak–Łojasiewicz and quadratic-growth conditions](polyak-lojasiewicz-condition.md)

## Sources

- C. Liu, L. Zhu, and M. Belkin, *Loss landscapes and optimization in over-parameterized non-linear systems and neural networks*, Applied and Computational Harmonic Analysis 59 (2022), 85–116, Section 2 (local $\mu$-PL convergence for overparameterized nonlinear systems). <https://doi.org/10.1016/j.acha.2021.12.009>
