# Second-moment bound for the forward Ornstein–Uhlenbeck score

Let $d$ be a positive integer and $q$ a probability law on $\mathbb R^d$ with a smooth positive density and $\int \|x\|^{2+\eta}\,q(dx)<\infty$ for some $\eta>0$. For each $t\ge 0$, let $q_t$ be its forward Ornstein–Uhlenbeck marginal and let $\rho_t$ denote the density of $q_t$. Assume that for some $L\ge 1$ the score $\nabla\log \rho_t$ is globally $L$-Lipschitz in the Euclidean norm for every $t\ge 0$. Then for every $t\ge 0$,

$$
\int \|\nabla\log \rho_t(x)\|^2\,q_t(dx)\le Ld.
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)
- [Score of a density](log-density-score.md)

## Proof depends on

None.

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions, ICLR 2023 conference version, Appendix B.4, Lemma 11(2) and its proof, p. 18. https://par.nsf.gov/servlets/purl/10502932
