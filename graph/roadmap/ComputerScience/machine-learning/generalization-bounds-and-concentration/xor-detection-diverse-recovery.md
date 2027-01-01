# Exact recovery and filter alignment from a diverse XOR pair

Fix any [diverse](xor-detection-data.md) positive input $x^+$ and diverse negative input $x^-$ in $\{-1,1\}^{2d}$, $d\ge4$. The positive input contains all four patterns and the negative one contains exactly $p_2$ and $p_4$. Run [gradient descent on this pair](xor-detection-training.md) with $k\ge120$ filters per bank, positive margin $\gamma$, step size $c_\eta/k$, Gaussian initialization $W_0$ and iteration budget $T$, all as specified there.

For the numerical constant $c\le 10^{-10}$ of Brutzkus and Globerson, the following hold together with probability at least $1-c-16e^{-8}$ over the initialization:

- $W_T$ is a global minimizer of the training loss $\ell$ and the [network](xor-detection-network.md) recovers the target on **every** input:

    $$
    \operatorname{sign}(N_{W_T}(x))=f^*(x)\qquad (x\in\{-1,1\}^{2d}).
    $$

- For each $i\in\{1,3\}$ and each $1\le j\le k$ for which $p_i$ maximizes $w_0^{(j)}\cdot p_r$ over $1\le r\le4$, the final filter satisfies

    $$
    \angle(w_T^{(j)},p_i)\le
    \arccos\left(\frac{\gamma-1-2c_\eta}{\gamma-1+c_\eta}\right).
    $$

## Depends on

- [XOR detection data and diversity](xor-detection-data.md)
- [Max-pooling network for XOR detection](xor-detection-network.md)
- [Training the XOR detector on one example per class](xor-detection-training.md)

## Proof depends on

- [Initial filter counts for XOR detection](xor-detection-initial-exploration.md)

## Expansion

Separate the remaining initialization estimates (supplement, Lemmas E.3, E.15 and E.19) from the filter dynamics and score estimates (§§E.0.2–E.0.5). Link the optimization bound (Proposition E.14), the positive and negative classification arguments (Propositions E.18 and E.22), and the final angle estimate (§E.0.9). Keep track of the common initialization events used in §E.0.9.

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §6 (diverse pair, filter groups and $c$), §6.1, Theorem 6.3 and footnote 7; [supplement](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b-supp.pdf), §E, Theorem E.1 and proof, especially §E.0.9.
