# Training the XOR detector on one example per class

Take a positive input $x^+$ and a negative input $x^-$ for the [XOR detection target](xor-detection-data.md). In the random training experiment these are independent draws from $D_+$ and $D_-$, respectively. For the [max-pooling network](xor-detection-network.md) with $k\ge 120$, use the two hinge terms

$$
\ell(W)=\max\{\gamma-N_W(x^+),0\}+\max\{1+N_W(x^-),0\}.
$$

In the large-network regime of Brutzkus and Globerson, the positive margin $\gamma$, step size $\eta$ and initialization standard deviation $\sigma_g$ satisfy

$$
\gamma\ge 8,\qquad \eta=\frac{c_\eta}{k},\qquad
0<c_\eta\le\frac{1}{410},\qquad
0<\sigma_g\le\frac{c_\eta}{16k^{3/2}}.
$$

Independently of the training pair, draw the entries of $W_0$ independently from $\mathcal N(0,\sigma_g^2)$. Update only the convolutional filters, using both examples at every step:

$$
W_{t+1}=W_t-\eta\nabla_W\ell(W_t),\qquad 0\le t<T.
$$

A hinge contributes to the update only on a strict margin violation: $N_{W_t}(x^+)<\gamma$ for the positive example and $-N_{W_t}(x^-)<1$ for the negative one. For a diverse pair, the source writes the almost-sure filter updates using the maximizing pattern among the four patterns for $x^+$ and among $p_2,p_4$ for $x^-$. For the finite training budget in Theorem 6.3, take an integer $T$ with

$$
T\ge\frac{28(\gamma+1+8c_\eta)}{c_\eta}.
$$

## Depends on

- [XOR detection data and diversity](xor-detection-data.md)
- [Max-pooling network for XOR detection](xor-detection-network.md)

## Proof depends on

None.

## Sources

- A. Brutzkus and A. Globerson, [*Why do Larger Models Generalize Better? A Theoretical Perspective via the XOR Problem*](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b.pdf), ICML 2019, PMLR 97, §4, equation (4) with one example per class and the update following it; §6.1, parameters and Theorem 6.3; [supplement](https://proceedings.mlr.press/v97/brutzkus19b/brutzkus19b-supp.pdf), §E, p. 7 (maximizing pattern sets and footnote 1), §E.0.4, Lemma E.10 and §E.0.6, proof of Proposition E.14 (margin tests), and §G (sampling).
