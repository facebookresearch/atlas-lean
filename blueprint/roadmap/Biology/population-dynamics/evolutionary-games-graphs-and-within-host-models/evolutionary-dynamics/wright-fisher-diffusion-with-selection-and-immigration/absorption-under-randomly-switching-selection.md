# Absorption under randomly switching selection

Without immigration, the selection coefficient of the two-species Wright–Fisher diffusion may change sign over time. This page asks whether one species still takes over the community in finite time when the selection switches at random between two opposite values on time intervals of fixed length.

Let $s_0>0$ and $T>0$, and let $s_t$ be constant on each interval $[kT,(k+1)T]$, $k\in\mathbb N$, where it takes the value $s_0$ or $-s_0$ at random. Without immigration ($m=0$), the proportion $X_t\in[0,1]$ of one of two species solves

$$ dX_t=s_tX_t(1-X_t)\,dt+\sqrt{2X_t(1-X_t)}\,dB_t, $$

where $B$ is a standard Brownian motion. Let $T_{1,0}=\inf\{t:X_t=0\text{ or }X_t=1\}$ be the first time the process reaches a boundary, and let $P_x$ be the law of the process started at $X_0=x\in[0,1]$.

**Proposition.** Without immigration ($m=0$) the boundaries are absorbing and reached in finite time almost surely also when $s_t$ switches randomly between $\pm s_0$ on intervals of fixed length: $P_x(T_{1,0}<\infty)=1$ for every $x\in[0,1]$.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 14. Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
