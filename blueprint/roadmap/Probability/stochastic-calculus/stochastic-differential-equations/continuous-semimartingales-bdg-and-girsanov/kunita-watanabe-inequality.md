# Kunita–Watanabe inequality for continuous local martingales

For continuous local martingales $M, N$ and measurable processes $H, K$, the total variation integral of $|HK|$ against $d|\langle M, N \rangle|$ is bounded by the product of the $L^2(d\langle M \rangle)$ and $L^2(d\langle N \rangle)$ norms.

Let $M$ and $N$ be continuous local martingales on a filtered probability space satisfying the usual conditions, and let $H, K : [0, \infty) \times \Omega \to \mathbb{R}$ be measurable processes. Let $|\langle M, N \rangle|$ denote the total variation process of the covariation $\langle M, N \rangle$ defined by polarization from $\langle M \pm N \rangle$. Then almost surely, for every $t \in [0, \infty]$,

$$
\int_0^t |H_s K_s|\, d|\langle M, N \rangle|_s \le \left(\int_0^t H_s^2\, d\langle M \rangle_s\right)^{1/2} \left(\int_0^t K_s^2\, d\langle N \rangle_s\right)^{1/2},
$$

with the convention $0 \cdot \infty = 0$ on the right-hand side. In particular (taking $H = K = \mathbf{1}_{(s, t]}$), on any interval $[s, t]$,

$$
|\langle M, N \rangle_t - \langle M, N \rangle_s| \le (\langle M \rangle_t - \langle M \rangle_s)^{1/2} (\langle N \rangle_t - \langle N \rangle_s)^{1/2}.
$$

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Expansion

Derived here, not stated in the cited sources: the inequality implies that the signed measure $d\langle M, N \rangle$ is almost surely absolutely continuous with respect to $d\langle M \rangle + d\langle N \rangle$.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter IV, Proposition 1.15.
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.2, Proposition 3.2.14.
