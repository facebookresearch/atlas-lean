# Factored decision processes with a planted path

For an integer $d>2$ put $H=d+2$. A path $p\in\{-1,1\}^d$ indexes a deterministic Markov decision process $P^p$. Its states at levels $1\le h\le H$ are $(h,x)$ with $x\in\{-1,0,1,2\}^d$. Start with every coordinate zero at level $1$.

At levels $1$ through $d$, either action $a\in\{-1,1\}$ advances the level by one and overwrites just $x_h$ with $a$. At level $H-1$ either action takes the resulting sign vector $x$ to level $H$ with coordinates

$$
y_i=\begin{cases}p_i & x_i=p_i,\\ 2 & x_i\ne p_i.\end{cases}
$$

Each coordinate has only itself as a parent. At levels $H-1$ and $H$ the transition and the reward do not depend on the action. The common reward is zero before $H$ and at $H$ is $1$ if no coordinate is $2$, otherwise $0$. This ends the episode. Write $\mathcal M=\{P^p:p\in\{-1,1\}^d\}$.

The comparison family $\widetilde{\mathcal M}$ replaces only the transition into level $H$: in $\widetilde P^p$ the new vector is $x$ if $x=p$ and the all-$2$ vector otherwise.

## Depends on

- [Model of a finite-horizon contextual decision process](../../contextual-decision-process.md)

## Proof depends on

None.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §2.1, Eq. (1), and Appendix C.2.1–C.2.2, Figure 1 and Eq. (16).
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), Appendix C.2.1–C.2.2, Figure 1 and Eq. (16).
