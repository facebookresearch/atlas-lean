# Monotone expected two-species Simpson index

This page is about how the mean Simpson index of a two-species community with no immigration changes in time, in the large-population diffusion limit of a Moran process with a given time-varying selection. It asks whether selection alone can make the mean index decrease.

The environment is deterministic. Equivalently, it is quenched: the immigration rate $m_t$, the selective advantage $s_t$ of species 1 relative to species 2, and the metacommunity proportion $p_t$ of species 1 are a fixed realization, and expectations are taken over the demographic noise only. The proportion $X_t$ of species 1 solves
$$ dX_t=m_t(p_t-X_t)dt+s_tX_t(1-X_t)dt+\sqrt{2X_t(1-X_t)}\,dB_t, $$
with $B$ a standard Brownian motion. The Simpson index $\mathscr S_t=X_t^2+(1-X_t)^2$ is the probability that two randomly chosen individuals belong to the same species. Here $\|s\|_\infty=\sup_t|s_t|$.

**Proposition.** For a deterministic environment, in the two-species case with $m=0$ and $\|s\|_\infty<2$, $E[\mathscr S_t]$ is increasing in $t$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 11 (Section 3.2). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
