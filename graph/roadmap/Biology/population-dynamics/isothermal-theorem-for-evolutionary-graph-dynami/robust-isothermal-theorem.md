# Robust isothermal theorem

Let $N\ge1$, let $V$ be a set of $N$ vertices, and let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$. In one step of the Moran process on $W$, a vertex $i$ is chosen with probability proportional to its fitness, $r>0$ for a mutant and $1$ for a resident, and then a vertex $j$, which takes the type of $i$, with probability $w_{ij}$. For $S\subseteq V$ let $w_O(S)$ be the [weight of the edges leaving](out-weight.md) $S$ and $w_I(S)$ the [weight of the edges entering](in-weight.md) $S$. Let $\rho_N(r)$ be the [fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant in a well-mixed population of size $N$, so $\rho_N(r)=(1-r^{-1})/(1-r^{-N})$ for $r\ne1$ and $\rho_N(1)=1/N$.

**Theorem.** Let $0\le\varepsilon<1$ and suppose that $|w_O(S)/w_I(S)-1|\le\varepsilon$ for every $S\subseteq V$ other than $\emptyset$ and $V$, where a quotient by $0$ is read as $0$. Then for every $r>0$ the [absorption equations](is-fixation-function.md) of $W$ with fitness $r$ have a solution, and every solution $\varphi$ satisfies

$$
|\varphi(\{v\})-\rho_N(r)|\le\varepsilon\quad\text{for every }v\in V,\qquad\Big|\frac1N\sum_{v\in V}\varphi(\{v\})-\rho_N(r)\Big|\le\varepsilon.
$$

So the bound holds for a mutant placed at any vertex, and for one placed at a uniformly random vertex. Since $\varepsilon<1$, the hypothesis makes $w_O(S)$ and $w_I(S)$ positive for all these sets $S$, so strong connectivity need not be assumed. For $\varepsilon=0$, see also the [isothermal theorem for every set of mutants](isothermal-theorem-for-every-set-of-mutants.md).

## Remarks

The source states the bound for a connected graph and a mutant placed at a uniformly random vertex (Supplementary Information, Theorem 1.2), and remarks that it holds for a mutant started at any vertex (end of Section 1). That the absorption equations have a solution is proved here.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402).
