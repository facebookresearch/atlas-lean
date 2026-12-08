# Error bound for truncated two-species moments

This page is about computing the mean Simpson index of a two-species community forward in time, in the large-population diffusion limit of a Moran process with a given time-varying environment. It asks how well a finite truncation of the moment equations approximates the moments of the species proportion.

The environment is deterministic. Equivalently, it is quenched: the immigration rate $m_t$, the selective advantage $s_t$ of species 1 relative to species 2, and the metacommunity proportion $p_t$ of species 1 are a fixed realization, and expectations are taken over the demographic noise only. The proportion $X=X^1$ of species 1 solves
$$ dX_t=m_t(p_t-X_t)dt+s_tX_t(1-X_t)dt+\sqrt{2X_t(1-X_t)}\,dB_t, $$
with $B$ a standard Brownian motion. The Simpson index is $\mathscr S=X^2+(1-X)^2$, so $E\mathscr S_t=1-2M_1(t)+2M_2(t)$ with $M_j(t)=E[X_t^j]$. Itô's formula gives the moment hierarchy
$$ \frac{d}{dt}M_j=j(j-1+m_tp_t)M_{j-1}+j(s_t-(j-1)-m_t)M_j-js_tM_{j+1},\qquad M_0=1. $$
Truncating at order $n$ means keeping the equations for $j=1,\dots,n$ and dropping the last selection term $-ns_tM_{n+1}$ in the equation for $j=n$. This gives a closed tridiagonal linear system for a vector $\tilde M^n_t=(\tilde M^n_t(1),\dots,\tilde M^n_t(n))$, with $\tilde M^n_t(0)=1$ and initial values $\tilde M^n_0(j)=E[X_0^j]$. Let $A^n_t$ be the $n\times n$ tridiagonal matrix of this truncated system. Fix a time interval $[0,T]$, and let $\|s\|_\infty=\sup_{t\le T}|s_t|$. The error vector has the coordinates $\Delta^n_t(j)=s_t^{j-1}\big(E[X^j_t]-\tilde M^n_t(j)\big)/(j-1)!$ for $j=1,\dots,n$, and $\|\cdot\|_2$ is the Euclidean norm.

**Theorem.** For each fixed $j$, the $j$-th coordinate of $\tilde M^n_t$ converges, as $n\to\infty$, to $E[X^j_t]$. On the time interval $[0,T]$ the error vector satisfies $\|\Delta^n_t\|_2\le C(T)\sqrt n\,\|s\|_\infty^{n-1}/(n-1)!$ for $t\le T$, with a constant $C(T)$ independent of $n$ that grows exponentially in $T$. So this approximates the expected Simpson index forward in time at a controlled rate on bounded time intervals.

The constant $C(T)$ carries a factor $t$ and the exponential of the integral over $[0,t]$ of the symmetrized truncated matrix $A^n_u+(A^n_u)^{\top}$. Without it the bound is false: for $n=2$, $m=0$, $s\equiv3$ and $X_0=\tfrac12$ the truncated first moment at $t=2$ is $(3e^2-1)/4\approx5.29$, while $E[X_2]\le1$, so the error exceeds $3\sqrt2\approx4.24$.

## Expansion

The moment equations are not closed because selection raises the degree by one. The truncation error is controlled by bounding the neglected term $ns\,E[X^n(1-X)]$, which is small for large $n$, propagated through the truncated system with uniformly bounded symmetrized eigenvalues.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Theorem 5 (Section 3.1). Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
