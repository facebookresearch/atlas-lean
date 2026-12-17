# Signed radial shell sums as differences of ball indicators

Let $d\ge 2$ and $n\ge 1$ be integers. For $1\le i\le n$, let $[a_i,b_i]$ be pairwise disjoint intervals with $0<a_i<b_i$, and let $s_i\in\{-1,1\}$. For $t>0$, write $B_t(x)=\mathbf{1}\{\|x\|_2\le t\}$, where $\|\cdot\|_2$ is the Euclidean norm and $\mathbf{1}\{P\}$ is the indicator of the condition $P$. Then for Lebesgue-almost every $x\in\mathbb R^d$,

$$
\sum_{i=1}^{n}s_i\mathbf{1}\{a_i\le\|x\|_2\le b_i\}
=\sum_{i=1}^{n}s_i\bigl(B_{b_i}(x)-B_{a_i}(x)\bigr).
$$

The almost-everywhere convention accounts for the spheres $\|x\|_2=a_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Safran and O. Shamir, Depth-width tradeoffs in approximating natural functions with neural networks, Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, 2979–2987, https://proceedings.mlr.press/v70/safran17a.html, Section 3, proof of Theorem 1, signed-shell decomposition following equation (4).
