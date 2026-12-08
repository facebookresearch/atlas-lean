# Centre-manifold reduction near a simple fold

Normal hyperbolicity fails near a fold of the critical manifold of a slow-fast physiological model. This page asks how the fast gating variables can then be eliminated near the fold. It also asks how that elimination compares with the quasi-steady-state reduction.

**Setting.** A dimensionless physiological model in slow-fast form

$$v'=f(v,m,n,\mu,\varepsilon),\qquad m'=h(v,m,n,\mu,\varepsilon),\qquad n'=\varepsilon\,g(v,m,n,\mu,\varepsilon),$$

has fast variables $(v,m)\in\mathbb R\times\mathbb R^j=\mathbb R^k$ (voltage or cytosolic calcium $v$, fast gates $m$), slow variables $n\in\mathbb R^l$, parameters $\mu$ and $0<\varepsilon\ll1$. Here $f$, $h$ and $g$ are order-one smooth vector-valued functions, and the prime denotes differentiation with respect to the fast time $t$. Its critical manifold is $S_0=\{f=h=0\}$ at $\varepsilon=0$. The matrix $J=\begin{bmatrix}\partial_vf&D_mf\\\partial_vh&D_mh\end{bmatrix}$ is the $k\times k$ layer-problem Jacobian on $S_0$. The fold set is $F=\{(v,m,n)\in S_0:\det J=0,\ \operatorname{rank}J=j=k-1\}$. The quasi-steady-state reduction replaces the gates by the solution $m=M(v,n,\mu,\varepsilon)$ of $h=0$ (in neural models $m_i=m_{i,\infty}(v)$). A centre manifold $W^c$ is an invariant manifold of the full system that is tangent at $F$ to the centre (zero-eigenvalue) directions together with the slow directions. The function $\hat M$ is the function whose graph is $W^c$.

**Proposition (fold case).** Suppose $J$ has a simple zero eigenvalue on an $(l-1)$-dimensional fold set $F\subset S_0$ (rank $j=k-1$, the other eigenvalues with negative real parts, generic fold non-degeneracy conditions) and $D_mh$ is invertible. Then near $F$ there is an $(l+1)$-dimensional centre manifold $W^c$ given as a graph $m=\hat M(v,n,\mu,\varepsilon)$, and the dynamics reduces to
$$v'=f(v,\hat M,n,\mu,\varepsilon),\qquad n'=\varepsilon\,g(v,\hat M,n,\mu,\varepsilon).$$
In general $\hat M\ne M$; the two agree on the critical manifold as $\varepsilon\to0$, so the quasi-steady-state reduction near a fold is qualitatively but not quantitatively faithful.

## Depends on

- [The Hodgkin–Huxley vector field](../../hodgkin-huxley-model/field.md)

## Proof depends on

None.

## Expansion

Invertibility of $D_mh$ makes $\det J=\det(D_mh)\,(\partial_vf-D_mf(D_mh)^{-1}\partial_vh)$. So the zero eigenvalue lives in the $v$-direction, and the one-dimensional centre direction of the layer problem is a graph over $v$. The change of variables $\hat m=m-\hat M$ aligns the centre manifold with $\hat m=0$. Rinzel's reduction of the Hodgkin–Huxley model, which sets the sodium activation gate to $m_\infty(V)$, is of this type.

## Sources

- W. Zhang, V. Kirk, J. Sneyd, M. Wechselberger, "Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales", Journal of Mathematical Neuroscience 1 (2011) 9, Section 2: Assumption 2 and Proposition 2, <https://doi.org/10.1186/2190-8567-1-9>, PMCID PMC3520151.
