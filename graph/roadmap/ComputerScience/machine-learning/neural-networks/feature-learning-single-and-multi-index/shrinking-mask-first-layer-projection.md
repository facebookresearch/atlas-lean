# First-layer projection with a shrinking spherical mask

Let $d$ be a positive integer, let $0<r<\Delta$, and initialize the mask at $S_0=\{1,\ldots,d\}$. Given the current mask $S_t$ and a trial vector $v\in\mathbb R^d$ at step $t+1$, retain precisely the indices $S_{t+1}=\{i\in S_t:|v_i|<r\}$. If $S_{t+1}$ is nonempty, assume $\sum_{i\in S_{t+1}}v_i^2>0$. The projected vector $w$ has coordinates

$$
w_i=\begin{cases}
\displaystyle\frac{v_i}{\sqrt{\sum_{m\in S_{t+1}}v_m^2}}, & i\in S_{t+1},\\
\max\{-\Delta,\min\{v_i,\Delta\}\}, & i\notin S_{t+1}.
\end{cases}
$$

When $S_{t+1}$ is empty, every coordinate is clipped and no normalization is performed. The mask is updated using the trial vector, not the projected vector.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics, COLT 2023, PMLR 195, published proceedings version, Section 3.1, Equations (8) and (10). https://proceedings.mlr.press/v195/abbe23a/abbe23a.pdf
