# Absorption and fixation without immigration

Without immigration, the two-species Wright–Fisher diffusion with constant selection receives no new individuals from outside the community. This page asks whether one species takes over the whole community, and with which probability the species whose proportion is followed is the one that does.

The proportion $X_t\in[0,1]$ of one of two species solves, for a constant selection $s\in\mathbb R$ and no immigration ($m=0$),

$$ dX_t=sX_t(1-X_t)\,dt+\sqrt{2X_t(1-X_t)}\,dB_t, $$

where $B$ is a standard Brownian motion. Let $T_1$ and $T_0$ be the first hitting times of $1$ and $0$ by $X_t$, let $T_{1,0}=T_1\wedge T_0$, and let $P_x$ be the law of the process started at $X_0=x\in[0,1]$. The fixation probability of the species is $P_x(T_1<T_0)$.

**Proposition.** Without immigration ($m=0$) the boundaries are absorbing and reached in finite time almost surely: for constant $s$, $T_{1,0}<\infty$ $P_x$-almost surely for every $x\in[0,1]$. For constant $s\neq0$ the fixation probability is $P_x(T_1<T_0)=(e^{-sx}-1)/(e^{-s}-1)$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 12. Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
