# Telescoping energy bound for running maxima of capacity test functions

Let $n$ be a positive integer, $1<p<\infty$, and $\varepsilon>0$. Let $E_0=\varnothing$ and let $E_1\subseteq E_2\subseteq\cdots$ be subsets of $\mathbb R^n$ of finite inhomogeneous Sobolev capacity. Write $\mathcal E_p$ for the full energy in the definition of $\operatorname{cap}_p$. For each integer $k\ge1$, let $v_k\in W^{1,p}(\mathbb R^n)$ be at least $1$ Lebesgue almost everywhere on an open set containing $E_k$, with $\mathcal E_p(v_k)\le\operatorname{cap}_p(E_k)+\varepsilon 2^{-k}$. Set $u_0=0$ and $u_k=\max\{u_{k-1},v_k\}$ pointwise for $k\ge1$. For every integer $m\ge1$, $u_m\in W^{1,p}(\mathbb R^n)$ and

$$
\begin{aligned}
\mathcal E_p(u_m)
&=\sum_{k=1}^{m}\bigl(\mathcal E_p(u_k)-\mathcal E_p(u_{k-1})\bigr)\\
&\le\sum_{k=1}^{m}\bigl(\operatorname{cap}_p(E_k)-\operatorname{cap}_p(E_{k-1})+\varepsilon 2^{-k}\bigr)\\
&=\operatorname{cap}_p(E_m)+\varepsilon(1-2^{-m})\\
&\le\operatorname{cap}_p(E_m)+\varepsilon.
\end{aligned}
$$

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md)

## Proof depends on

- [One-step energy bound for adjoining a capacity test function](running-max-energy-increment.md)
- [Sobolev capacity is an outer measure](sobolev-capacity-is-an-outer-measure.md)

## Sources

- Juha Kinnunen, "Sobolev Spaces", Department of Mathematics, Aalto University (2026 PDF edition, https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf), §4.1, proof of Theorem 4.6, pp. 96–97, with the running index restored in the finite sum on p. 97.
