# Projection onto a ball does not increase the Wasserstein distance of order 2

For $R_0 > 0$ let $\Pi_{R_0} \colon \mathbb{R}^d \to \mathbb{R}^d$ be the projection onto the closed ball $B(0, R_0)$, $\Pi_{R_0}(x) = x$ for $\|x\| \le R_0$ and $\Pi_{R_0}(x) = R_0\, x/\|x\|$ otherwise. For all probability measures $\mu$ and $\nu$ on $\mathbb{R}^d$, the image measures satisfy

$$
W_2\bigl((\Pi_{R_0})_\# \mu, (\Pi_{R_0})_\# \nu\bigr) \le W_2(\mu, \nu),
$$

where $W_2$ is the [Wasserstein distance of order $2$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md), with values in $[0, \infty]$.

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Every coupling bounds the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-le-of-is-coupling.md)

## Expansion

The projection $\Pi_{R_0}$ is $1$-Lipschitz. For a coupling $\pi$ of $\mu$ and $\nu$, the image of $\pi$ under $(x, y) \mapsto (\Pi_{R_0}(x), \Pi_{R_0}(y))$ is a coupling of the image measures whose cost $\int \|\Pi_{R_0}(x) - \Pi_{R_0}(y)\|^2 \, d\pi$ is at most that of $\pi$; taking the infimum over $\pi$ gives the bound. That the image of a coupling is a coupling has no page in the graph; a good expansion adds one.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, *Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions*, ICLR 2023, Appendix B.5, the proof of Corollary 6, p. 19: "Since $\Pi_{R_0}$ is 1-Lipschitz, we have $W_2((\Pi_{R_0})_\# q_t, q) = W_2((\Pi_{R_0})_\# q_t, (\Pi_{R_0})_\# q) \le W_2(q_t, q)$". <https://par.nsf.gov/servlets/purl/10502932>
