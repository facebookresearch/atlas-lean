# Gradient clipping is provably faster under relaxed smoothness

Under the relaxed smoothness condition that the Hessian norm is at most L0 + L1 times the gradient norm, clipped gradient descent has an iteration bound free of the gradient bound M, while fixed-step gradient descent needs a number of steps growing with M.

**Theorem (gradient clipping under $(L_0, L_1)$-smoothness).** Let $f : \mathbb{R}^d \to \mathbb{R}$ be twice differentiable and bounded below by $f^*$, and let $\mathcal{S} = \{ x : \exists y, \ f(y) \le f(x_0), \ \|x - y\| \le 1 \}$. Say $f$ is $(L_0, L_1)$-smooth on a set if $\|\nabla^2 f(x)\| \le L_0 + L_1 \|\nabla f(x)\|$ there, with $L_0, L_1 > 0$. Let $\varepsilon > 0$. For a deterministic sequence the complexity is $\inf\{ t : \|\nabla f(x_t)\| \le \varepsilon \}$; for a random sequence it is $\inf\{ t : \Pr(\|\nabla f(x_k)\| \ge \varepsilon \text{ for all } k \le t) \le \frac12 \}$; and the iteration complexity of a family of methods over a class of functions is the infimum over its parameters of the supremum of this complexity over the class and the starting points.

1. (Clipped descent.) If $f$ is $(L_0, L_1)$-smooth on $\mathcal{S}$, then clipped gradient descent $x_{k+1} = x_k - h_k \nabla f(x_k)$ with $h_k = \min\bigl\{ \eta_c, \gamma \eta_c / \|\nabla f(x_k)\| \bigr\}$, where $\eta_c = 1/(10 L_0)$, $\gamma = \min\{ 1/\eta_c, 1/(10 L_1 \eta_c) \}$ and $\gamma\eta_c / 0 = +\infty$, finds a point with $\|\nabla f(x_k)\| \le \varepsilon$ within

$$
\frac{20 L_0 (f(x_0) - f^*)}{\varepsilon^2} + \frac{20 \max\{1, L_1^2\} (f(x_0) - f^*)}{L_0}
$$

iterations.
2. (Fixed-step lower bound.) For fixed constants $L_0 \ge 1$, $L_1 \ge 1$ and $M > 1$, consider the class of functions with one fixed initial gap $f(x_0) - f^*$, large enough for these constants that the class is not empty, that are $(L_0, L_1)$-smooth on $\mathcal{S}$ and have $M = \sup\{ \|\nabla f(x)\| : f(x) \le f(x_0) \}$. For all sufficiently small $\varepsilon > 0$, as in the source's construction, the iteration complexity over this class of gradient descent $x_{k+1} = x_k - h \nabla f(x_k)$ with a fixed step size $h$ is at least

$$
\frac{L_1 M \bigl( f(x_0) - f^* - 5\varepsilon/8 \bigr)}{8 \, \varepsilon^2 \, (\log M + 1)} ,
$$

a bound that grows with $M$. Separately, the classical lower bound for first-order methods on functions with Lipschitz gradient gives order $L_0 (f(x_0) - f^*) \varepsilon^{-2}$; the two bounds hold individually, and their product is not claimed.
3. (Clipped stochastic descent.) Let $f$ be $(L_0, L_1)$-smooth on all of $\mathbb{R}^d$. At step $k$ let the stochastic gradient $\hat g_k$ be drawn with fresh randomness, so that $\mathbb{E}[\hat g_k \mid x_0, \dots, x_k] = \nabla f(x_k)$, and let $\|\hat g_k - \nabla f(x_k)\| \le \tau$ almost surely for some $\tau > 0$. Fix a horizon $T$ and run clipped SGD $x_{k+1} = x_k - h_k \hat g_k$ with

$$
h_k = \min\Bigl\{ \frac{1}{16 L_1 (\|\hat g_k\| + \tau)}, \ \eta \Bigr\}, \qquad \eta = \min\Bigl\{ \frac{1}{20 L_0}, \ \frac{1}{128 L_1 \tau}, \ \frac{1}{\sqrt T} \Bigr\} .
$$

There is an absolute constant $C$ such that the complexity, in the random sense above, is at most $T$ whenever

$$
T \ge C \Delta \max\Bigl\{ \frac{L_1}{\varepsilon}, \ \frac{\Delta}{\varepsilon^4}, \ \frac{L_0 + L_1 \tau}{\varepsilon^2} \Bigr\}, \qquad \Delta = f(x_0) - f^* + (5 L_0 + 2 L_1 \tau) \tau^2 + \frac{9 \tau L_0^2}{L_1} ,
$$

a bound with no dependence on $M$. The source prints the terms $128 L_1 / \varepsilon$, $4 \Delta / \varepsilon^4$ and $(80 L_0 + 512 L_1 \tau) / \varepsilon^2$ in place of the common constant $C$, and the step with $16 \eta L_1$ in place of $16 L_1$; its proof uses the step above, which never moves farther than $1/(16 L_1)$.

## Expansion

Relaxed smoothness implies a local descent lemma in which the effective smoothness constant along a step of length at most $1/L_1$ is $O(L_0 + L_1 \|\nabla f(x)\|)$; clipping keeps the step length below that threshold, so before the tolerance is reached each deterministic clipped step decreases $f$ by either order $\varepsilon^2/L_0$ or order $L_0/\max(1,L_1^2)$. The fixed-step lower bound builds functions with a steep region that forces small fixed steps. For stochastic steps one bounds the conditional expected change of $f$ by a step-dependent descent term and an additive noise error, using the almost-sure noise bound $\tau$ to control the clipping, and sums that estimate over the horizon. It is not a claim that each step decreases $f$ in expectation: for $f(x) = x^2/2$, $L_0 = L_1 = \tau = 1$ and noise $\pm1$ with equal probability, the expected change at $x = 0$ is $\eta^2/2 > 0$. Pages needed: $(L_0, L_1)$-smoothness and its local Lipschitz-gradient consequence, the clipped descent lemma, the two-regime decrease count, the fixed-step lower-bound construction, and the stochastic clipped descent lemma.

## Depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)

## Proof depends on

- [Descent lemma](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)

## Sources

- J. Zhang, T. He, S. Sra and A. Jadbabaie, *Why gradient clipping accelerates training: a theoretical justification for adaptivity*, International Conference on Learning Representations (ICLR 2020), 2020; numbering of arXiv:1905.11881v2, Theorems 3, 4 and 7. <https://arxiv.org/abs/1905.11881v2>
