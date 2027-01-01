# Local SGD versus minibatch SGD

On convex quadratics, local SGD with periodic averaging inherits the guarantee of K R sequential steps with variance divided by M; on general smooth convex objectives it has an upper bound and an explicit lower bound, whose powers of K differ.

**Theorem (local SGD versus minibatch SGD).** Let $\mathcal{F}(H, \lambda, B, \sigma^2)$ be the pairs $(f, \mathcal{D})$ for which $F(x) = \mathbb{E}_{z \sim \mathcal{D}} f(x; z)$ is $H$-smooth and $\lambda$-strongly convex ($\lambda = 0$ meaning convex), has a minimizer with $\|x^*\| \le B$, and has unbiased stochastic gradients $\nabla f(x; z)$ with $\sup_x \mathbb{E}_z \|\nabla f(x; z) - \nabla F(x)\|^2 \le \sigma^2$. Consider $M$ machines that all start at $0$ and draw from the same $\mathcal{D}$, independently across machines and steps, $R$ communication rounds and $K$ stochastic gradients per machine per round. Local SGD runs $K$ local SGD steps on each machine and averages the iterates at each round; minibatch SGD takes one step per round with the $K M$ gradients of that round.

1. Let $\mathcal{A}$ be a linear update algorithm that, for every $\sigma^2 \ge 0$ and on every quadratic pair in $\mathcal{F}(H, \lambda, B, \sigma^2)$, guarantees $\mathbb{E}F(x_T) - F^* \le \epsilon(T, \sigma^2)$ after $T$ iterations from $x_0 = 0$. Then local-$\mathcal{A}$ with averaging, run for $R$ rounds of $K$ steps, satisfies $\mathbb{E}F(\bar x_{KR}) - F^* \le \epsilon(KR, \sigma^2/M)$ on every such quadratic. For comparison, minibatch-$\mathcal{A}$, which takes one step of $\mathcal{A}$ per round with the average of the $KM$ gradients of that round, performs $R$ steps with variance at most $\sigma^2 / (KM)$, so it inherits the guarantee $\epsilon(R, \sigma^2/(KM))$ of $\mathcal{A}$; which of the two guarantees is smaller depends on $\epsilon$.
2. For $\lambda = 0$, a suitable average $\hat x$ of the local SGD iterates with an optimally tuned constant step size satisfies, for a universal constant $c$,

$$
\mathbb{E} F(\hat x) - F^* \le c \cdot \min\Bigl\{ \frac{H B^2}{K R} + \frac{\sigma B}{\sqrt{M K R}} + \frac{(H \sigma^2 B^4)^{1/3}}{K^{1/3} R^{2/3}}, \; \frac{H B^2}{K R} + \frac{\sigma B}{\sqrt{K R}} \Bigr\} .
$$

3. For $0 \le \lambda \le H/16$ there is a pair $(f, \mathcal{D}) \in \mathcal{F}(H, \lambda, B, \sigma^2)$ such that for all $K \ge 2$ and $M, R \ge 1$ with $\sigma \le H B \sqrt{M K R} / 2$, local SGD initialized at $0$ with any fixed step size outputs $\hat x$ with

$$
\mathbb{E} F(\hat x) - \min_x F(x) \ge c \cdot \min\Bigl\{ \frac{(H \sigma^2 B^4)^{1/3}}{K^{2/3} R^{2/3}}, \ \frac{H \sigma^2}{\lambda^2 K^2 R^2}, \ H B^2 \Bigr\} + c \cdot \min\Bigl\{ \frac{\sigma B}{\sqrt{M K R}}, \ \frac{\sigma^2}{\lambda M K R} \Bigr\},
$$

with $\sigma^2 / 0 = +\infty$. The restriction on $\sigma$ keeps the nominal noise term $\sigma B / \sqrt{M K R}$ at most $H B^2 / 2$.

## Expansion

For quadratics the averaged local iterates follow exactly the same mean recursion as a single run of the base method, and averaging the $M$ noises of a step, which are conditionally independent across machines given the past, divides their variance by $M$. For general objectives, the analysis bounds the deviation of local iterates from their average, a consensus error of order $\eta^2 K \sigma^2$, and the lower bound constructs an objective with a nonquadratic component on which this consensus error biases the averaged iterate. Pages needed: local SGD and minibatch SGD protocols, the quadratic mean-recursion identity, the consensus-error bound, and the lower-bound construction.

## Depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](../../../../../Probability/statistical-estimation/minimax-lower-bounds/federated-and-multi-site-inference/fedavg-local-sgd-algorithm.md)

## Proof depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](../../../../../Probability/statistical-estimation/minimax-lower-bounds/federated-and-multi-site-inference/fedavg-local-sgd-algorithm.md)

## Sources

- B. Woodworth, K. K. Patel, S. U. Stich, Z. Dai, B. Bullins, H. B. McMahan, O. Shamir and N. Srebro, *Is local SGD better than minibatch SGD?*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 10334-10343, 2020; numbering of arXiv:2002.07839v2, Theorems 1, 2 and 3. <https://arxiv.org/abs/2002.07839v2>
