# Z-valued trees for sequential prediction

For a nonempty set $Z$ and a positive integer $T$, a $Z$-valued tree of depth $T$ assigns a label in $Z$ to each sign history of length less than $T$. Its level maps are

$$
\mathbf z_t : \{-1,1\}^{t-1} \longrightarrow Z, \qquad 1\le t\le T.
$$

The empty history indexes the root. A path $\varepsilon\in\{-1,1\}^T$ takes the left branch for $-1$ and the right branch for $1$. Write $\mathbf z_t(\varepsilon)$ for the label at the prefix $(\varepsilon_1,\ldots,\varepsilon_{t-1})$, before taking branch $\varepsilon_t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Rakhlin, K. Sridharan and A. Tewari, [*Online Learning via Sequential Complexities*](https://jmlr.org/papers/volume16/rakhlin15a/rakhlin15a.pdf), Journal of Machine Learning Research 16 (2015), §3, p. 158 (trees and paths).
