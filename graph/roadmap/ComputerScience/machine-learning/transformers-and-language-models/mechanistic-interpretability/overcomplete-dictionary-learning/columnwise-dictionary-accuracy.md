# Columnwise accuracy up to signs and permutation

Let $A,B\in\mathbb R^{n\times m}$ be dictionaries with columns $A_i,B_i$, where $n,m$ are positive integers. For $\varepsilon\ge 0$, the dictionaries are **columnwise $\varepsilon$-close** if there is a permutation $\pi$ of $\{1,\ldots,m\}$ and a choice of signs $\theta_i\in\{-1,1\}$ such that

$$
\|A_i-\theta_i B_{\pi(i)}\|_2\le\varepsilon
\qquad (1\le i\le m).
$$

## Depends on

- [Overcomplete sparse dictionary and sparse autoencoder model](../sparse-autoencoder-and-dictionary-model.md)

## Proof depends on

None.

## Sources

- S. Arora, R. Ge and A. Moitra, [*New Algorithms for Learning Incoherent and Overcomplete Dictionaries*](https://proceedings.mlr.press/v35/arora14.pdf), COLT 2014, PMLR 35, 779–806, §1.2, Definition 3.
