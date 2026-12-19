# Rank-order tournament

A compensation scheme in which agents' noisy outputs are ranked and each agent receives a prize fixed in advance for its rank, so pay depends on ordinal comparisons only and not on output levels.

**Setting.** There are $N\ge2$ agents. Agent $i$ chooses effort $e_i\in E\subseteq\mathbb{R}_+$ at cost $c(e_i)$ and produces output $q_i=e_i+\varepsilon_i$, where the noise vector $(\varepsilon_1,\dots,\varepsilon_N)$ has a joint density, so ties $q_i=q_j$ with $i\ne j$ have probability zero.

**Definition (rank-order tournament).** A tournament is a prize vector $W_1\ge W_2\ge\dots\ge W_N$. Agent $i$'s rank is

$$
r_i=1+\#\{j\ne i:q_j>q_i\},
$$

and agent $i$ is paid $W_{r_i}$, receiving utility $u(W_{r_i})-c(e_i)$. For $N=2$, agent $i$ wins $W_1$ with probability

$$
\Pr(q_i>q_j)=G(e_i-e_j),\qquad G(z)=\Pr(\varepsilon_j-\varepsilon_i<z),
$$

where $G$ is the distribution function of $\xi=\varepsilon_j-\varepsilon_i$. The prize spread is $W_1-W_2$.

**Conventions.** Ties, a null event, are broken uniformly at random. An independent contract instead pays each agent a function of its own output alone.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Lazear and Rosen (1981), Rank-Order Tournaments as Optimum Labor Contracts, Journal of Political Economy 89](https://doi.org/10.1086/261010)
- [Green and Stokey (1983), A Comparison of Tournaments and Contracts, Journal of Political Economy 91](https://doi.org/10.1086/261153)
- Principal–agent background: [Grossman and Hart (1983), Econometrica 51](https://doi.org/10.2307/1912246)
