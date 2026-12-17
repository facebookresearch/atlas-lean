# Normalized ReLU self-attention

Let $D$, $n$, and $M$ be positive integers, and let $h_1,\ldots,h_n\in\mathbb R^D$ be the input columns. For each head $m\in\{1,\ldots,M\}$, choose matrices $Q_m,K_m,V_m\in\mathbb R^{D\times D}$. With $\sigma(t)=\max\{t,0\}$ and the Euclidean inner product, the normalized ReLU self-attention layer outputs the columns

$$h_i'=h_i+\frac1n\sum_{m=1}^M\sum_{j=1}^n\sigma(\langle Q_m h_i,K_m h_j\rangle)V_mh_j,\qquad 1\le i\le n.$$

The inner sum includes every input column, including column $i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Bai, F. Chen, H. Wang, C. Xiong, and S. Mei, "Transformers as Statisticians: Provable In-Context Learning with In-Context Algorithm Selection", Advances in Neural Information Processing Systems 36 (2023), arXiv:2306.04637v2, Section 2.1, Definition 1, p. 5.
