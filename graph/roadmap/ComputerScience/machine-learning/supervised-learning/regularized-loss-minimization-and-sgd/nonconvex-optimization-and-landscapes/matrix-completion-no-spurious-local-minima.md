# Matrix completion has no spurious local minimum

Ge, Lee and Ma proved that the regularized nonconvex objective for symmetric positive semidefinite matrix completion has no spurious local minima, so perturbed gradient methods from arbitrary initialization recover the matrix in polynomial time.

**Theorem (Ge–Lee–Ma, 2016).** Let $M = ZZ^{\mathsf T} \in \mathbb{R}^{d \times d}$ with $Z \in \mathbb{R}^{d \times r}$ of rank $r$, normalized so that $\|Z\|_F^2 = r$, satisfying the incoherence condition $\|Z_i\| \le \frac{\mu}{\sqrt d}\|Z\|_F$ for every row $Z_i$, and let $\kappa = \sigma_{\max}(Z)/\sigma_{\min}(Z)$ (so the condition number of $M$ is $\kappa^2$). Let $\Omega \subseteq [d] \times [d]$ be symmetric, each unordered pair $\{i, j\}$ (including $i = j$) being observed independently with probability $p$, and for $X \in \mathbb{R}^{d \times r}$ let

$$
f(X) = \frac12\bigl\|P_\Omega(M - XX^{\mathsf T})\bigr\|_F^2 + \lambda\sum_{i=1}^d\bigl(\|X_i\|_2 - \alpha\bigr)_+^4 ,
$$

where $P_\Omega$ keeps the entries in $\Omega$ and zeroes the others. There is an absolute constant $C$ such that if

$$
p \ge C\max\{\mu^6\kappa^{16}r^4,\ \mu^4\kappa^4r^6\}\,\frac{\log^2 d}{d}, \qquad \alpha = \frac{32\mu\kappa r}{\sqrt d}, \qquad \lambda \ge \frac{\mu^2rp}{\alpha^2},
$$

then with high probability over $\Omega$: (1) every local minimum $X$ of $f$ satisfies $f(X) = 0$, hence $XX^{\mathsf T} = M$; (2) every $X$ with $\|\nabla f(X)\|_F \le \delta \le p\,\sigma_{\min}(Z)^3/C$ and $\nabla^2f(X) \succeq -\frac{1}{C}\mu^2\kappa r^2p^{1/2}d^{-1/2}\,I$ satisfies $\|XX^{\mathsf T} - M\|_F^2 \le O(\delta/p)$. Consequently, algorithms that find approximate second-order stationary points, such as noisy stochastic gradient descent, trust-region methods or cubic regularization, started from an arbitrary point, output $X$ with $\|XX^{\mathsf T} - M\|_F \le \varepsilon$ in time polynomial in $d$, $1/\varepsilon$, $1/p$, $\mu$, $\kappa$ and $r$.

## Expansion

Analyze first-order and second-order optimality conditions of $f$. Using concentration of the sampling operator on incoherent low-rank matrices, the first-order condition implies that $XX^{\mathsf T}$ is close to $M$ on the observed pattern; the regularizer keeps rows of $X$ incoherent, so that this closeness transfers to the full matrix. At a point that is not a global minimum, the second-order condition is violated along the direction $X - UR$ for the optimal rotation $R$, which gives a negative Hessian eigenvalue of quantitative size. The strict saddle property then implies that perturbed gradient methods escape saddle points (in particular the origin, where unperturbed gradient methods remain stuck because the gradient vanishes) and converge to a global minimum in polynomial time.

Key unstated prerequisites needed before this node is ready for formalization:

- Incoherence and concentration of the random sampling operator on low-rank matrices.
- First- and second-order optimality conditions and the strict saddle property.
- Polynomial-time convergence of perturbed or noisy gradient methods on strict saddle functions.

## Depends on

- [Strict saddle points and the strict saddle property](strict-saddle-property.md)

## Proof depends on

- [Strict saddle points and the strict saddle property](strict-saddle-property.md)
- [Gradient descent avoids strict saddle points almost surely](gradient-descent-avoids-strict-saddles.md)

## Sources

- R. Ge, J. D. Lee and T. Ma, "Matrix completion has no spurious local minimum", Advances in Neural Information Processing Systems 29 (2016), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2016/hash/7fb8ceb3bd59c7956b1df66729296a4c-Abstract.html) (main theorem on local minima and the strict saddle property, and its algorithmic corollary).
