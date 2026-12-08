# Nonnegative two-species Simpson drift

This page is about the instantaneous trend of the Simpson index for a community of two species with no immigration, in the large-population diffusion limit of a Moran process with time-varying selection. It asks for which selection strengths the drift of the index has a fixed sign.

Two species have proportions $X_t$ (species 1) and $1-X_t$ (species 2) in the large-population limit of a Moran process with immigration and selection. Let $m_t$ be the immigration rate, $p_t$ the proportion of species 1 in the metacommunity, and $s_t$ the selective advantage of species 1 relative to species 2. These are functions of time, or a fixed realization of a random environment. Then $X$ solves
$$ dX_t=m_t(p_t-X_t)dt+s_tX_t(1-X_t)dt+\sqrt{2X_t(1-X_t)}\,dB_t, $$
with $B$ a standard Brownian motion. The Simpson index $\mathscr S_t=X_t^2+(1-X_t)^2$ is the probability that two randomly chosen individuals belong to the same species. By Itô's formula, $d\mathscr S_t=D_t\,dt+dM_t$, with $M$ a martingale and with drift
$$ D_t=4X_t(1-X_t)\Big(1+s_t\big(X_t-\tfrac12\big)\Big)+2m_t(p_t-X_t)(2X_t-1). $$
Without immigration ($m\equiv0$) the drift is $D_t=4X_t(1-X_t)\big(1+s_t(X_t-\tfrac12)\big)$.

**Proposition.** Let $m\equiv0$. For two species without immigration and with $|s_t|<2$ the drift of $\mathscr S_t$ is nonnegative at time $t$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Comment 1 (Section 3). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
