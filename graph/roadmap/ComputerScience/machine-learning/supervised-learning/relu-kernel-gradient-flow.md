# Tangent Gram identity for two-layer ReLU gradient flow

Use the fixed-output two-layer ReLU model and the features $g_{ir}$ of its empirical tangent Gram matrix $H$. For labels $y=(y_1,\ldots,y_n)\in\mathbb R^n$, write $u_i(t)=f_{W(t)}(x_i)$ for $1\le i\le n$ and let $u(t)$ be the vector of these predictions. Suppose that on $[0,T]$, with $T>0$, the weight path $W(t)$ is absolutely continuous and obeys the squared-loss flow $\dot w_r(t)=\sum_{j=1}^n(y_j-u_j(t))g_{jr}(W(t))$ for every $1\le r\le m$ at almost every time. Then at almost every time,

$$
\dot u(t)=H(W(t))(y-u(t)).
$$

## Depends on

- [Two-layer ReLU network](two-layer-neural-networks-and-barron-space/two-layer-re-lu.md)
- [Empirical tangent Gram matrix for a two-layer ReLU network](empirical-relu-tangent-gram.md)

## Proof depends on

None.

## Sources

- Simon S. Du, Xiyu Zhai, Barnabás Póczos, and Aarti Singh, "Gradient Descent Provably Optimizes Over-parameterized Neural Networks," ICLR (2019), arXiv:1810.02054v2, Section 3 and footnote 6, p. 4; Section 3.1, Equations (5)–(7), p. 5.
