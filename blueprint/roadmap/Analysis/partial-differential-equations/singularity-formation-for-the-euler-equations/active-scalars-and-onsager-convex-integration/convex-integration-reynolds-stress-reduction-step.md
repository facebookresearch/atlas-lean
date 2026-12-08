# Convex-integration Reynolds-stress reduction step and $1/3$ regularity scaling

Each convex-integration stage cancels the existing Reynolds stress $\mathring{R}_q$ by adding high-frequency shear building blocks (Beltrami or Mikado flows) advected by the coarse flow, trading a frequency jump $\lambda_{q+1} \gg \lambda_q$ for a strictly smaller stress $\mathring{R}_{q+1}$ whose optimal transport-gluing balance hits the Hölder exponent $1/3$.

**Lemma (De Lellis–Székelyhidi; Isett; Buckmaster–De Lellis–Székelyhidi–Vicol).** Fix a target Hölder exponent $0 < \beta < 1/3$, a superexponential frequency sequence $\lambda_q = \lceil a^{b^q} \rceil$ ($a \gg 1$, $1 < b < \frac{1}{2\beta}(1 - \beta)$ close to $1$), and an amplitude sequence $\delta_q = \lambda_q^{-2\beta'}$ with $\beta < \beta' < 1/3$. Given a smooth solution $(v_q, p_q, \mathring{R}_q)$ of the 3D periodic Euler–Reynolds system on $\mathbb{T}^3 \times [0, T]$ satisfying the inductive bounds

$$
\|\mathring{R}_q\|_{C^0} \le \delta_{q+1}, \qquad \|v_q\|_{C^1} \le M \delta_q^{1/2} \lambda_q,
$$

there exists a high-frequency perturbation $w_{q+1} = w_{q+1}^{(p)} + w_{q+1}^{(c)}$ built from disjointly supported transported Mikado flows at frequency $\lambda_{q+1}$ (after temporal gluing to localize $\mathring{R}_q$ onto disjoint short time intervals of length $\tau_q \sim (\delta_q^{1/2} \lambda_q)^{-1}$) together with a new pressure $p_{q+1}$ and Reynolds stress $\mathring{R}_{q+1}$ such that $v_{q+1} := v_q + w_{q+1}$ solves the Euler–Reynolds system with

$$
\|\mathring{R}_{q+1}\|_{C^0} \le \delta_{q+2}, \qquad \|w_{q+1}\|_{C^0} \le C \delta_{q+1}^{1/2}, \qquad \|w_{q+1}\|_{C^1} \le C \delta_{q+1}^{1/2} \lambda_{q+1}.
$$

By interpolation, $\|v_{q+1} - v_q\|_{C^\beta} \lesssim \delta_{q+1}^{1/2} \lambda_{q+1}^\beta = \lambda_{q+1}^{\beta - \beta'}$ is summable over $q \ge 0$, while the dominant transport error $\delta_{q+1}^{1/2} \delta_q^{1/2} \lambda_q / \lambda_{q+1} \ll \delta_{q+2}$ requires $3\beta' < 1$, pinpointing the exact $1/3$ barrier.

## Depends on

- [Euler–Reynolds system and De Lellis–Székelyhidi subsolutions](de-lellis-szekelyhidi-reynolds-stress-subsolutions.md)
- [Hölder continuity](../holder.md)

## Proof depends on

- [Euler–Reynolds system and De Lellis–Székelyhidi subsolutions](de-lellis-szekelyhidi-reynolds-stress-subsolutions.md)
- [Hölder continuity](../holder.md)

## Sources

- P. Isett, *A proof of Onsager's conjecture*, Ann. of Math. (2) 188(3) (2018), 871–963, Main Lemma (Section 2), [DOI:10.4007/annals.2018.188.3.4](https://doi.org/10.4007/annals.2018.188.3.4).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Proposition 2.1, [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).
