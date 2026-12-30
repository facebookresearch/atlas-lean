# Monodromy matrices for two orders of transmission and removal

Let $T,P,Q,\delta>0$ and $\varepsilon=e^{-\delta}$. Let $\beta_1,\dots,\beta_4\colon\mathbb R\to[0,\infty)$ be continuous $T$-periodic functions such that on $[0,T]$ the function $\beta_j$ vanishes outside the $j$-th quarter $\bigl(\tfrac{(j-1)T}4,\tfrac{jT}4\bigr)$, with $\int_0^T\beta_j(t)\,dt=1$. An example is $\beta_j(t)=\tfrac8T\sin^2(4\pi t/T)$ on this quarter. Put

$$
F=\begin{pmatrix}0&P\beta_1\\Q\beta_3&0\end{pmatrix},\qquad
V_1=\delta\begin{pmatrix}\beta_4&0\\0&\beta_2\end{pmatrix},\qquad
V_2=\delta\begin{pmatrix}\beta_2&0\\0&\beta_4\end{pmatrix}.
$$

So class $2$ infects class $1$ in the first quarter, and class $1$ infects class $2$ in the third. With $V_1$ each class is removed in the quarter after it has transmitted the infection. With $V_2$ each class is removed in the quarter between being infected and transmitting.

1. For $k=1,2$ the pair $(F,V_k)$ satisfies the assumptions of the [next-generation operator in a periodic environment](next-generation-operator-in-a-periodic-environment.md), and the monodromy matrix of $\dot y=-V_k(t)y$ at time $0$ is $\varepsilon I$. The averages over one period are $\frac1T\begin{pmatrix}0&P\\Q&0\end{pmatrix}$ for $F$ and $\frac\delta T I$ for $V_k$.
2. Let $\lambda>0$, $p=P/\lambda$ and $q=Q/\lambda$. The monodromy matrix at time $0$ of $\dot y=\bigl(F(t)/\lambda-V_k(t)\bigr)y$ is

    $$
    M_1=\begin{pmatrix}\varepsilon&\varepsilon p\\q&\varepsilon+pq\end{pmatrix}\ \text{ for }k=1,\qquad
    M_2=\begin{pmatrix}\varepsilon&\varepsilon p\\\varepsilon^2q&\varepsilon+\varepsilon^2pq\end{pmatrix}\ \text{ for }k=2,
    $$

    and both have the determinant $\varepsilon^2$.
3. The number $1$ is an eigenvalue of $M_1$ if and only if $\lambda=\dfrac{\sqrt{PQ}}{1-e^{-\delta}}$, and of $M_2$ if and only if $\lambda=\dfrac{\sqrt{PQ}}{e^\delta-1}$. In both cases the other eigenvalue is $\varepsilon^2$, so the spectral radius is $1$.

## Depends on

- [Next-generation operator and reproduction number in a periodic environment](next-generation-operator-in-a-periodic-environment.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)

## Proof depends on

- [The state-transition matrix of a time-varying system is not the exponential of the integral](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/state-transition-matrix-of-a-time-varying-system-is-not-the-exponential-of-the-integral.md), item 1, for one quarter, where the coefficient matrices commute
- [Fundamental matrix of a linear system](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md), for the uniqueness of solutions, which gives the product of the four matrices
- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md)

## Expansion

The statement and its proof are derived here. It remains to look for an example of this kind in the literature on epidemic models in periodic environments.

## Sources

- The statement and its proof are derived here.
