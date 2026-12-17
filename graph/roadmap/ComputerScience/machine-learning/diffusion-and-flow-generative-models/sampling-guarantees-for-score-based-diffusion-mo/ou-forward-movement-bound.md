# Mean-square movement of the forward Ornstein–Uhlenbeck process

Let $d$ be a positive integer and $q$ a Borel probability measure on $\mathbb R^d$ with $\int \|x\|^{2+\eta}\,q(dx)<\infty$ for some $\eta>0$, where $\|\cdot\|$ is the Euclidean norm. Set $m_2^2=\int \|x\|^2\,q(dx)$. Let $\bar X$ be the forward Ornstein–Uhlenbeck process with marginals $q_r$, given by $d\bar X_r=-\bar X_r\,dr+\sqrt{2}\,dB_r$ for $r\ge 0$, with $\bar X_0$ of law $q$ independent of the standard $d$-dimensional Brownian motion $B$. There is a universal constant $C>0$ such that, for all $0\le s<t$ with $\delta=t-s\le 1$,

$$
\mathbb E\bigl[\|\bar X_t-\bar X_s\|^2\bigr]\le C\bigl(\delta^2m_2^2+\delta d\bigr).
$$

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](ou-marginal.md)

## Proof depends on

- [Second-moment bound for the forward Ornstein–Uhlenbeck marginal](ou-forward-second-moment.md)

## Sources

- S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. R. Zhang, Sampling is as easy as learning the score: theory for diffusion models with minimal data assumptions, ICLR 2023 conference version, Appendix B.4, Lemma 12 and its proof, p. 18. https://par.nsf.gov/servlets/purl/10502932
