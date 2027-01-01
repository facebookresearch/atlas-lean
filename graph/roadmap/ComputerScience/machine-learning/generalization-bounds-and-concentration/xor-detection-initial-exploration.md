# Initial filter counts for XOR detection

Use the [Gaussian initialization](xor-detection-training.md) $W_0$ of the [XOR detection network](xor-detection-network.md) with $k\ge120$ filters per bank. For each bank $v=w,u$ and each $1\le j\le k$, compare the four inner products of $v_0^{(j)}$ with the [patterns](xor-detection-data.md) $p_1,\ldots,p_4$. Let $C_v$ count the indices $j$ for which a positive pattern ($p_1$ or $p_3$) attains the maximum.

With probability at least $1-4e^{-8}$ over $W_0$, both counts satisfy

$$
\left|C_w-\frac{k}{2}\right|\le 2\sqrt{k},\qquad
\left|C_u-\frac{k}{2}\right|\le 2\sqrt{k}.
$$

## Depends on

- [XOR detection data and diversity](xor-detection-data.md)
- [Max-pooling network for XOR detection](xor-detection-network.md)
- [Training the XOR detector on one example per class](xor-detection-training.md)

## Proof depends on

- [Two-sided Hoeffding inequality for Bernoulli sums](../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md)

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §§6–6.1 (filter groups and Lemma 6.1); [supplement](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b-supp.pdf), §E.0.1, Lemma E.2 (joint bound for both banks).
