# Oja-Karhunen almost-sure convergence of the normalized Hebbian recursion to eigenvectors

A normalized Hebbian stochastic recursion driven by bounded i.i.d. random symmetric matrices with small Robbins-Monro steps is well defined and converges almost surely to a unit eigenvector of their mean; for a deterministic matrix it converges to the leading eigenvector from any start not orthogonal to it.

Let $A_k$ be i.i.d. random symmetric $n \times n$ matrices with $\|A_k\| \le K$ almost surely and mean $A$ with simple eigenvalues $\lambda_1 > \lambda_2 > \dots > \lambda_n$ and unit eigenvectors $e_1, \dots, e_n$. Let $w_{k+1} = (w_k + \gamma_k A_k w_k)/\|w_k + \gamma_k A_k w_k\|$ with $\|w_0\| = 1$ and deterministic steps $0 < \gamma_k \le 1/(2K)$, $\sum_k \gamma_k = \infty$, $\sum_k \gamma_k^2 < \infty$.

**Theorem (Oja and Karhunen, 1985).** Under the hypotheses above, $\|w_k + \gamma_k A_k w_k\| \ge 1/2$, so the recursion is well defined, and with probability one there is a random index $J \in \{1, \dots, n\}$ with

$$
\lim_{k \to \infty} \min\big(\|w_k - e_J\|, \|w_k + e_J\|\big) = 0 .
$$

The points $\pm e_j$ are the equilibria of the averaged flow $\dot w = A w - (w^\top A w) w$ on the sphere, along which the Rayleigh quotient $w^\top A w$ increases, and only $\pm e_1$ are asymptotically stable. If $A_k = A$ is deterministic and $\langle w_0, e_1 \rangle \ne 0$, then $J = 1$: indeed $w_k$ is proportional to $\prod_{l < k}(I + \gamma_l A) w_0$, and the ratio of its $e_j$- and $e_1$-components is multiplied at each step by $(1 + \gamma_l \lambda_j)/(1 + \gamma_l \lambda_1) \le \exp\big(-\gamma_l(\lambda_1 - \lambda_j)/2\big)$, whose product tends to zero. For random $A_k$, whether $J = 1$ almost surely depends on further excitation conditions of the noise that are not stated here.

## Depends on

None.

## Proof depends on

- [Convergence of the averaged Oja rule](../../convergence-of-oja-s-principal-component-rule/tendsto-oja.md)
- [Asynchronous stochastic approximation: convergence by box shrinking](../../../../ComputerScience/machine-learning/reinforcement-learning/temporal-difference-learning/asynchronous-stochastic-approximation-convergence-by-box-shr.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Well-posedness of the normalized recursion under the step bound gamma_k K <= 1/2.
2. Stochastic-approximation comparison with the averaged flow on the sphere, a gradient-like flow for the Rayleigh quotient with finitely many equilibria, giving almost-sure convergence to one equilibrium pair.
3. The deterministic case: convergence to the leading eigenvector by comparison of eigencomponent ratios.

## Sources

- [E. Oja and J. Karhunen, *On stochastic approximation of the eigenvectors and eigenvalues of the expectation of a random matrix*, J. Math. Anal. Appl. 106 (1985), 69-84](<https://doi.org/10.1016/0022-247X(85)90131-3>)
