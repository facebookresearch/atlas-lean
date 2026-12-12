# Localization: efficient learning of halfspaces with malicious and adversarial noise

Awasthi, Balcan and Long showed that localization yields polynomial-time algorithms learning origin-centered halfspaces under isotropic log-concave distributions despite malicious noise or adversarial label noise at a rate proportional to the target error.

**Theorem (Awasthi–Balcan–Long, 2017).** Let $w^* \in \mathbb{R}^d$ be a unit vector and $f(x) = \mathrm{sign}(\langle w^*, x \rangle)$. Let $D$ be an isotropic log-concave distribution on $\mathbb{R}^d$ (the clean marginal). There are absolute constants $c_1, c_2 > 0$ and polynomial-time algorithms with the following guarantees for every $0 < \varepsilon, \delta < 1$:

1. (Malicious noise) Each example is, independently with probability $1 - \eta$, a clean pair $(x, f(x))$ with $x \sim D$, and with probability $\eta$ an arbitrary pair chosen by an adversary. If $\eta \le c_1\varepsilon$, the algorithm uses $\mathrm{poly}(d, 1/\varepsilon, \log(1/\delta))$ examples and outputs with probability $1 - \delta$ a halfspace $h$ with $\Pr_{x \sim D}[h(x) \ne f(x)] \le \varepsilon$.
2. (Adversarial label noise) Examples are drawn from a distribution on $\mathbb{R}^d \times \{-1, 1\}$ with marginal $D$ in which $\Pr[y \ne f(x)] \le \eta$. If $\eta \le c_2\varepsilon$, the algorithm uses $\mathrm{poly}(d, 1/\varepsilon, \log(1/\delta))$ examples and outputs with probability $1 - \delta$ a halfspace $h$ with $\Pr_{x \sim D}[h(x) \ne f(x)] \le \varepsilon$. In the active version for this noise model, the number of label requests is $\mathrm{poly}(d, \log(1/\varepsilon), \log(1/\delta))$, while the number of unlabeled examples remains $\mathrm{poly}(d, 1/\varepsilon, \log(1/\delta))$.

## Expansion

The algorithm runs in rounds $k = 1, \ldots, O(\log(1/\varepsilon))$, maintaining $w_k$ with angle at most $2^{-k}$ to $w^*$. In round $k$ it restricts attention to the band $\{x : |\langle w_k, x \rangle| \le b_k\}$ with $b_k \approx 2^{-k}$, where log-concavity guarantees that $w_{k+1}$ only needs to be accurate within the band; it then minimizes a hinge loss over vectors in a ball of radius $\approx 2^{-k}$ around $w_k$. Malicious points are handled by a soft outlier removal step that downweights points with large variance in some direction, which does not require the corrupted points to follow $D$; the analysis uses that the band has $D$-mass $\Theta(b_k)$ and that the noise rate inside the band is at most $O(\eta/b_k)$, which the condition $\eta \le c\varepsilon$ keeps below a small constant in every round.

Key unstated prerequisites needed before this node is ready for formalization:

- Isotropic log-concave distributions and their band and angle concentration properties.
- Localization: iterative restriction to bands around the current hypothesis.
- Soft outlier removal and hinge-loss minimization within a localized ball.

## Depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)

## Proof depends on

- [Learners and agnostic PAC learnability](learners-and-agnostic-pac-learnability.md)
- [The perceptron converges](../../online-learning-and-boosting/perceptron/train-converges.md)

## Sources

- P. Awasthi, M.-F. Balcan and P. M. Long, "The power of localization for efficiently learning linear separators with noise", Journal of the ACM 63(6) (2017), Article 50, [doi:10.1145/3006384](https://doi.org/10.1145/3006384) (main theorems for malicious noise and adversarial label noise, including the active-learning label bound).
