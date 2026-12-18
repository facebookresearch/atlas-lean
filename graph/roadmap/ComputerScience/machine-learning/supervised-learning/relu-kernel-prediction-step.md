# Tangent Gram decomposition of a two-layer ReLU gradient step

Use the fixed-output two-layer ReLU model and its empirical tangent Gram matrix $H$, with features $g_{ir}$. For $y\in\mathbb R^n$, let $u_i(W)=f_W(x_i)$ for $1\le i\le n$, and let $u(W)$ be the prediction vector. Take one squared-loss gradient step of size $\eta>0$, so $w_r^+=w_r+\eta\sum_{j=1}^n(y_j-u_j(W))g_{jr}(W)$ for $1\le r\le m$. Suppose that $w_r$ and $w_r^+$ both lie in the closed Euclidean ball of radius $R>0$ about a reference weight $w_r^0\in\mathbb R^d$, for every $r$. Let $S_i\subseteq\{1,\ldots,m\}$ consist of the indices for which $\mathbf{1}_{\{\langle v,x_i\rangle\ge 0\}}$ is constant on that ball. Define $H^\perp_{ij}=\sum_{r\notin S_i}\langle g_{ir}(W),g_{jr}(W)\rangle$ for $1\le i,j\le n$, with the sum over unit indices, and define $e\in\mathbb R^n$ by

$$
e_i=\frac{1}{\sqrt m}\sum_{r\notin S_i}a_r\bigl(\sigma(\langle w_r^+,x_i\rangle)-\sigma(\langle w_r,x_i\rangle)\bigr).
$$

Then the prediction increment is

$$
u(W^+)-u(W)=\eta\bigl(H(W)-H^\perp\bigr)(y-u(W))+e.
$$

## Depends on

- [Two-layer ReLU network](two-layer-neural-networks-and-barron-space/two-layer-re-lu.md)
- [Empirical tangent Gram matrix for a two-layer ReLU network](empirical-relu-tangent-gram.md)

## Proof depends on

None.

## Sources

- Simon S. Du, Xiyu Zhai, Barnabás Póczos, and Aarti Singh, "Gradient Descent Provably Optimizes Over-parameterized Neural Networks," ICLR (2019), arXiv:1810.02054v2, Section 1, Equations (3)–(4), p. 2; Section 4.1, definition of the stable unit sets and decomposition into the two prediction increments, pp. 8–9.
