# Wu's convergence theorem for the EM algorithm

Under compactness, continuity, agreement of the derivative of the EM surrogate on the diagonal with the score of the likelihood, and an interior condition on the likelihood level set, every limit point of an EM sequence is a stationary point of the likelihood, and EM converges to the maximum likelihood estimate when that stationary point is unique.

**Theorem (Wu).** Let $L(\psi)$ be the observed-data log-likelihood on a parameter set $\Omega\subseteq\mathbb R^r$ and $Q(\psi\mid\phi)$ the EM surrogate, and let $\psi_{p+1}\in M(\psi_p)=\arg\max_{\psi\in\Omega}Q(\psi\mid\psi_p)$ be an EM sequence. Assume (i) $\Omega_{\psi_0}=\{\psi\in\Omega:L(\psi)\ge L(\psi_0)\}$ is compact for $L(\psi_0)>-\infty$; (ii) $\Omega_{\psi_0}$ is contained in the interior of $\Omega$; (iii) $L$ is continuous on $\Omega$ and differentiable in its interior; (iv) $Q(\psi\mid\phi)$ is continuous in both arguments; and (v) at every $\phi$ in the interior of $\Omega$ the function $Q(\cdot\mid\phi)$ is differentiable at $\phi$ with gradient $\nabla L(\phi)$ there. Then:

1. $L(\psi_p)$ increases monotonically to $L(\psi^*)$ for some stationary point $\psi^*$, and all limit points of $(\psi_p)$ are stationary points of $L$, with the same value of $L$;
2. if, moreover, $L$ has a unique stationary point in $\Omega_{\psi_0}$, then $\psi_p$ converges to it, and it is the unique maximum likelihood estimate in $\Omega_{\psi_0}$;
3. if the complete-data model is a curved exponential family, condition (iv) holds automatically.

Without (ii) the conclusion can fail: for a fully observed Bernoulli model constrained to $[1/4,3/4]$ with an observed success, EM moves to the boundary point $3/4$, which is not a stationary point. Without (v) it can fail too: a surrogate that is only continuous can have a kink on the diagonal, and EM can then stay at a point where $\nabla L\ne0$.

## Expansion

Recast EM as a point-to-set map and verify its closedness from the continuity of $Q$. Use the monotonicity $L(\psi_{p+1})\ge L(\psi_p)$, with equality only at fixed points, to show $L$ is a strict Lyapunov function outside the set of fixed points; the interior condition (ii) and the first-order condition for the maximizer of $Q$, with (v), make every fixed point in $\Omega_{\psi_0}$ a stationary point of $L$. Apply Zangwill's global convergence theorem for part 1. A unique stationary point forces all limit points to coincide. Check continuity of $Q$ for curved exponential families.

## Depends on

- [EM iterates have monotone likelihood](../../bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-iterate-monotone.md)

## Proof depends on

- [EM iterates have monotone likelihood](../../bayesian-inference-and-sampling/expectation-maximization-algorithm/log-lik-iterate-monotone.md)

## Sources

- C. F. J. Wu, *On the convergence properties of the EM algorithm*, Annals of Statistics 11(1) (1983), main convergence theorems (Sections 2–3) and the standing assumptions. <https://doi.org/10.1214/aos/1176346060>
