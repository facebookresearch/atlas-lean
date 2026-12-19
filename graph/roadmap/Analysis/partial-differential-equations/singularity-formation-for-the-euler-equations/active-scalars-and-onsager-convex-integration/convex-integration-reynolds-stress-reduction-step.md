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

- [Euler equations as a differential inclusion](euler-equations-as-a-differential-inclusion.md)
- [Euler subsolutions and the relaxation set](euler-subsolutions-and-the-relaxation-set.md)
- [Euler–Reynolds system](euler-reynolds-system.md)

## Proof depends on

- [Euler equations as a differential inclusion](euler-equations-as-a-differential-inclusion.md)
- [Euler subsolutions and the relaxation set](euler-subsolutions-and-the-relaxation-set.md)
- [Euler–Reynolds system](euler-reynolds-system.md)

## Expansion

A complete expansion splits Proposition 2.1 into: (1) mollification of $(v_q, \mathring{R}_q)$ to scale $\ell$ eliminating derivative loss; (2) glueing exact local Euler solutions on time intervals of length $\tau_q$ so the glued Reynolds stress $\mathring{\bar{R}}_q$ has pairwise disjoint time supports; (3) geometric decomposition of symmetric matrices into Mikado flow pipes transported along the coarse flow; (4) divergence-free correction $w_c$ and antidivergence estimates for the transport, oscillation, and Nash errors; and (5) verification of the $q+1$ bounds (2.7)–(2.10) and increment bound (2.12).

## Sources

- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Section 2.1, Proposition 2.1, Eqs. (2.1)–(2.12), [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).
