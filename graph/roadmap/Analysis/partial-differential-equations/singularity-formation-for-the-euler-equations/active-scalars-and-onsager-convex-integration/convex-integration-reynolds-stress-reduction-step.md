# Convex-integration Reynolds-stress reduction step and 1/3 regularity scaling

In the convex-integration proof of Onsager's conjecture, each inductive step adds a localized high-frequency Mikado perturbation to an Euler–Reynolds triple at frequency $\lambda_q$ to produce a new triple at frequency $\lambda_{q+1}$ with smaller Reynolds stress and controlled $C^0$/$C^1$ increments.

**Proposition (Buckmaster–De Lellis–Székelyhidi–Vicol, Proposition 2.1).** There exists a universal constant $M > 0$ with the following property. Assume $0 < \beta < 1/3$ and

$$
1 < b < \frac{1 - \beta}{2\beta}.
$$

Then there exists $\alpha_0 = \alpha_0(\beta, b) > 0$ such that for every $0 < \alpha < \alpha_0$ there exists $a_0 = a_0(\beta, b, \alpha, M) > 1$ such that for every $a \ge a_0$ the following holds. Define $\lambda_q := 2\pi \lceil a^{b^q} \rceil$ and $\delta_q := \lambda_q^{-2\beta}$ for integers $q \ge 0$. Let $e : [0, T] \to (0, \infty)$ be a smooth strictly positive energy function satisfying $\sup_{t \in [0, T]} |e'(t)| \le 1$, and suppose $(v_q, p_q, \mathring{R}_q)$ is a smooth solution of the Euler–Reynolds system on $\mathbb{T}^3 \times [0, T]$ with $\operatorname{tr} \mathring{R}_q = 0$, $\int_{\mathbb{T}^3} p_q(x, t) \, dx = 0$, and the inductive spatial Hölder estimates

$$
\|\mathring{R}_q\|_0 \le \delta_{q+1} \lambda_q^{-3\alpha}, \qquad \|v_q\|_1 \le M \delta_q^{1/2} \lambda_q, \qquad \|v_q\|_0 \le 1 - \delta_q^{1/2},
$$

$$
\delta_{q+1} \lambda_q^{-\alpha} \le e(t) - \int_{\mathbb{T}^3} |v_q(x, t)|^2 \, dx \le \delta_{q+1} \qquad (t \in [0, T]).
$$

Then there exists a smooth solution $(v_{q+1}, p_{q+1}, \mathring{R}_{q+1})$ of the Euler–Reynolds system on $\mathbb{T}^3 \times [0, T]$ with $\operatorname{tr} \mathring{R}_{q+1} = 0$ and $\int_{\mathbb{T}^3} p_{q+1}(x, t) \, dx = 0$ satisfying all four inductive estimates with $q$ replaced by $q + 1$, together with the velocity increment bound

$$
\|v_{q+1} - v_q\|_0 + \frac{1}{\lambda_{q+1}} \|v_{q+1} - v_q\|_1 \le M \delta_{q+1}^{1/2}.
$$

## Depends on

- [De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions](de-lellis-szekelyhidi-reynolds-stress-subsolutions.md)

## Proof depends on


- [De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions](de-lellis-szekelyhidi-reynolds-stress-subsolutions.md)
- [Hölder bound on the mollified Euler–Reynolds stress](mollified-reynolds-stress-bound.md)
- [Momentum residual on an Euler gluing interval](euler-gluing-transition-residual.md)
- [Phase cancellation in the transported Mikado stress](transported-mikado-phase-cancellation.md)
- [Parameter inequality for the next Reynolds-stress scale](onsager-stress-scale-inequality.md)

## Expansion

1. **Mollification.** The mollified-stress Hölder bound is isolated. The mollified Euler–Reynolds equation and pressure adjustment, the scale comparisons for $\ell$, the quadratic commutator estimate used to bound the stress, and the velocity approximation, higher-derivative, and energy estimates in (2.22), (2.23), and (2.25) remain to be accounted for.
2. **Gluing.** The transition residual for two exact Euler solutions is isolated. The construction and stability of the exact local solutions on the $\tau_q$ scale, the vector-potential estimates, the time partition of unity, and the construction and estimates of a smooth trace-free glued stress supported in pairwise disjoint time intervals remain to be accounted for, including the glued velocity and energy bounds.
3. **Mikado perturbation.** The principal quadratic stress has a transported Fourier cancellation conditional on the Mikado family. The geometric construction of the pipes for positive-definite matrices, the spacetime cutoffs and normalization of the localized stresses, and the backward-flow transport and amplitude estimates remain to be accounted for.
4. **Correction and errors.** The phase cancellation is only the algebraic part of the principal oscillation estimate. The construction of the correction $w_c$, chosen as in (5.20) so that the total perturbation $w_o+w_c$ is a curl (the correction alone need not be divergence-free), the final stress and pressure identities, and the antidivergence estimates for the transport, oscillation (including corrector interactions), and Nash errors remain to be accounted for.
5. **Inductive closure.** The scale inequality (2.38) is isolated. The quantitative perturbation and energy estimates and their use to verify all four bounds (2.7)–(2.10) at level $q+1$ and the increment bound (2.12) remain to be accounted for.

## Sources

- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Section 2.1, Proposition 2.1, Eqs. (2.1)–(2.12), [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).
