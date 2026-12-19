# Sobolev capacity is an outer measure

**Theorem (Kinnunen, §4.1, Theorem 4.4).** Fix a positive integer $n$ and $1<p<\infty$. For $A\subseteq\mathbb R^n$, let $\operatorname{cap}_p(A)$ be the infimum of $\int_{\mathbb R^n} (|w|^p+|\nabla w|^p)\,dx$ over real $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $|\nabla w|$ is the Euclidean length of the weak gradient, and the empty infimum is $+\infty$.

Then $\operatorname{cap}_p(\varnothing)=0$, and $A\subseteq B$ implies $\operatorname{cap}_p(A)\le\operatorname{cap}_p(B)$. For every sequence $(A_j)_{j\ge 1}$ of arbitrary subsets of $\mathbb R^n$,

$$
\operatorname{cap}_p\!\left(\bigcup_{j=1}^{\infty} A_j\right)\le\sum_{j=1}^{\infty}\operatorname{cap}_p(A_j).
$$

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions and their weak gradients have finite Sobolev energy.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026, §4.1, [Definition 4.1, printed p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), and [Theorem 4.4, printed pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97).
