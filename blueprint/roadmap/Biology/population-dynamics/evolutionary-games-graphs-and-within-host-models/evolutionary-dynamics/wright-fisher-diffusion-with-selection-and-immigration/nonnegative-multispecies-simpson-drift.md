# Nonnegative multispecies Simpson drift

This page is about the instantaneous trend of the Simpson index for a community of $S+1$ species with no immigration, in the large-population diffusion limit of a Moran process with time-varying selection. It asks for which selection strengths the drift of the index has a fixed sign.

The proportions $X_t=(X^1_t,\dots,X^{S+1}_t)$ of $S+1$ species, with $\sum_iX^i_t=1$, solve
$$ dX^i_t=\Big[m_t(p^i_t-X^i_t)+X^i_t\Big(s^i_t-\sum_k s^k_tX^k_t\Big)\Big]dt+\big(\sigma(X_t)\,dB_t\big)_i,\qquad (\sigma\sigma^{\top})_{ij}=2x^i(\delta_{ij}-x^j), $$
where $m_t$ is the immigration rate, $p_t=(p^1_t,\dots,p^{S+1}_t)$ are the species proportions of the metacommunity, $s^i_t$ is the selective advantage of species $i$, $B$ is a standard Brownian motion and $\delta_{ij}$ is the Kronecker delta ($1$ if $i=j$ and $0$ otherwise). This is the large-population limit of a Moran process with immigration and weak, randomly varying selection. The Simpson index $\mathscr S_t=\sum_{i=1}^{S+1}(X^i_t)^2$ is the probability that two randomly chosen individuals belong to the same species. It satisfies $d\mathscr S_t=D_t\,dt+dM_t$, with $M$ a martingale and with drift
$$ D_t=2(1-\mathscr S_t)-2\sum_i s^i_tX^i_t(\mathscr S_t-X^i_t)+2m_t\Big(\sum_i p^i_tX^i_t-\mathscr S_t\Big), $$
as shown on the page [Semimartingale equation for the Simpson index](semimartingale-equation-for-the-simpson-index.md). Without immigration ($m\equiv0$) the last term of the drift vanishes.

**Proposition.** Let $m\equiv0$. The drift $D_t$ of $\mathscr S_t$ is nonnegative at time $t$ under a bound on selection: for $S+1$ species without immigration this holds when all $|s^i_t|<1/2$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 19 (Section 4). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
