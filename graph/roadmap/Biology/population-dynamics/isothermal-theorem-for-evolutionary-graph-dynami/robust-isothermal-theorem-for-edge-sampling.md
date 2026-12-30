# Robust isothermal theorem for edge sampling

Let $N\ge1$, let $V$ be a set of $N$ vertices, and let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries. Its row sums need not be $1$. When at least one edge has positive weight, one step of the Moran process with edge sampling chooses an edge $(i,j)$ with probability proportional to $f_iw_{ij}$, where $f_i$ is the fitness of $i$, $r>0$ for a mutant and $1$ for a resident, and then $j$ takes the type of $i$. If all weights vanish, the coefficients in the absorption equations are zero by convention and do not define a probability distribution on edges. For $S\subseteq V$ let $w_O(S)$ be the [weight of the edges leaving](out-weight.md) $S$ and $w_I(S)$ the [weight of the edges entering](in-weight.md) $S$. Let $\rho_N(r)$ be the [fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant in a well-mixed population of size $N$, so $\rho_N(r)=(1-r^{-1})/(1-r^{-N})$ for $r\ne1$ and $\rho_N(1)=1/N$.

**Theorem.** Let $0\le\varepsilon<1$ and suppose that $|w_O(S)/w_I(S)-1|\le\varepsilon$ for every $S\subseteq V$ other than $\emptyset$ and $V$, where a quotient by $0$ is read as $0$. Then for every $r>0$ the [absorption equations with edge sampling](is-edge-fixation-function.md) of $W$ with fitness $r$ have a solution, and every solution $\varphi$ satisfies

$$
|\varphi(\{v\})-\rho_N(r)|\le\varepsilon\quad\text{for every }v\in V,\qquad\Big|\frac1N\sum_{v\in V}\varphi(\{v\})-\rho_N(r)\Big|\le\varepsilon.
$$

When all row sums of $W$ are $1$, this is the [robust isothermal theorem](robust-isothermal-theorem.md) for the process that first chooses the vertex $i$.

## Remarks

The source states the bound for a connected weighted directed graph and a mutant placed at a uniformly random vertex (Supplementary Information, Theorem 3.1). That the absorption equations have a solution is proved here.

## Sources

- B. Adlam, M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Scientific Reports (2014), <https://doi.org/10.1038/srep06692> (PMC4209402).
