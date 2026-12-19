# Inner products of tangents under a complex derivative

Suppose $f$ is complex differentiable at $z$ with $f'(z)\ne0$. Let $\gamma_1,\gamma_2$ be differentiable plane curves with $\gamma_1(0)=\gamma_2(0)=z$, lying in the domain of $f$. Write $v_j=\gamma_j'(0)$ and $w_j=(f\circ\gamma_j)'(0)$. Their real Euclidean inner products satisfy

$$
\langle w_1,w_2\rangle_{\mathbb R}=|f'(z)|^2\langle v_1,v_2\rangle_{\mathbb R}.
$$

Here a complex vector is read as its pair of real coordinates, and $\langle x,y\rangle_{\mathbb R}$ is their ordinary dot product.

## Depends on

- [Complex derivative at a point](../complex-derivative.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): compose the real-parameter curve with the complex derivative to obtain $w_j=f'(z)v_j$.
- [Complex multiplication scales real inner products](complex-multiplication-scales-real-inner-products.md): apply the identity to $v_1,v_2$ with common multiplier $a=f'(z)$.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=9), MAT 205A, revision of May 14, 2020, §3.1, displayed calculation for the tangent vectors in the discussion after Definition 1, printed p. 6.
