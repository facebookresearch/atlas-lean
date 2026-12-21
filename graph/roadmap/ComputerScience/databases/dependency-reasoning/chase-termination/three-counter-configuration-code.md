# Prime-exponent coding of three-counter configurations

List the states of a three-counter machine as $s_1,\ldots,s_m$ without repetition, with its initial state first and $m\ge 1$. For $1\le j\le m+3$, let $p_j$ be the $j$th prime in increasing order. For $1\le i\le m$ and $v_1,v_2,t\in\mathbb N$, the code of the configuration $(s_i,v_1,v_2,t)$ is

$$
\operatorname{enc}(s_i,v_1,v_2,t)=p_i\,p_{m+1}^{v_1}\,p_{m+2}^{v_2}\,p_{m+3}^{t}.
$$

In particular, the initial configuration has code $2$.

## Depends on

- [Three-counter machines with a time counter](three-counter-machine.md)

## Proof depends on

None.

## Sources

- Lucas Larroque and Quentin Manière, “Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This”, Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, doi:10.24963/ijcai.2026/438; arXiv:2605.12349v1, §3, configuration encoding preceding Proposition 10.
