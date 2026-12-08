# Boundary accessibility with immigration

With immigration, the two-species Wright–Fisher diffusion with selection is pushed away from the boundaries $0$ and $1$. This page asks when the process can still reach each boundary in finite time, in terms of the immigration rate and the metacommunity proportion.

Consider the two-species Wright–Fisher diffusion with constant selection $s$, immigration rate $m>0$ and metacommunity proportion $p\in(0,1)$,

$$ dX_t=\big[m(p-X_t)+sX_t(1-X_t)\big]dt+\sqrt{2X_t(1-X_t)}\,dB_t,\qquad X_t\in[0,1], $$

where $B$ is a standard Brownian motion, with generator $\mathscr Lf=x(1-x)f''+[m(p-x)+sx(1-x)]f'$. A boundary point is accessible when the process can reach it in finite time.

**Proposition.** With immigration, the boundary $1$ is accessible if and only if $m(1-p)<1$, and $0$ is accessible if and only if $mp<1$; otherwise the boundary is not reached.

## Expansion

Feller's boundary classification for the scale function $x^{-mp}(1-x)^{-m(1-p)}e^{-sx}$ gives the accessibility criteria.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 15. Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
