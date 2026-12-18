# Douglas-Kroll-Hess Arbitrary-Order Decoupling

After the free Foldy-Wouthuysen step, a product of $n$ unitary exponentials of odd operators, the $k$-th of order $k$ in the external potential, removes all block off-diagonal terms of the Dirac Hamiltonian through order $n$ in the potential.

Let $\mathcal{H}=\mathcal{H}_+\oplus\mathcal{H}_-$ with grading $\beta=\mathbf{1}\oplus(-\mathbf{1})$. A bounded operator is even if it commutes with $\beta$ and odd if it anticommutes with $\beta$; every bounded $X$ splits uniquely as $X=\mathcal{E}(X)+\mathcal{O}(X)$ with $\mathcal{E}(X)=\frac12(X+\beta X\beta)$ even and $\mathcal{O}(X)=\frac12(X-\beta X\beta)$ odd. Let $E_0$ be a self-adjoint operator commuting with $\beta$ with $E_0\ge\mu$ for some $\mu>0$. Consider a formal power series in a coupling parameter $\lambda$,

$$
H(\lambda)=\beta E_0+\sum_{j\ge 1}\lambda^j h_j,
$$

with each $h_j$ bounded and self-adjoint. For the Dirac operator $c\boldsymbol{\alpha}\cdot p+\beta mc^2+\lambda V$ with bounded scalar $V$, conjugation by the free Foldy-Wouthuysen unitary gives this form with $E_0=\sqrt{c^2p^2+m^2c^4}$, $\mu=mc^2$, $h_1$ linear in $V$ and $h_j=0$ for $j\ge 2$.

**Theorem.** For every $n\ge 1$ there are bounded, odd, skew-adjoint operators $W_1,\dots,W_n$, with $W_k$ determined by $h_1,\dots,h_k$, such that in the sense of formal power series in $\lambda$

$$
e^{\lambda^nW_n}\cdots e^{\lambda W_1}\,H(\lambda)\,e^{-\lambda W_1}\cdots e^{-\lambda^nW_n}=\beta E_0+\sum_{j\ge 1}\lambda^j h_j^{(n)}
$$

with $h_j^{(n)}$ bounded, self-adjoint, and $\mathcal{O}(h_j^{(n)})=0$ for $1\le j\le n$. Explicitly, $W_k$ is the unique bounded solution of $E_0W_k+W_kE_0=\beta\,\mathcal{O}(h_k^{(k-1)})$ (with $h^{(0)}_j=h_j$), namely

$$
W_k=\int_0^\infty e^{-tE_0}\,\beta\,\mathcal{O}\big(h_k^{(k-1)}\big)\,e^{-tE_0}\,dt,\qquad \|W_k\|\le\frac{\|h_k^{(k-1)}\|}{2\mu}.
$$

In momentum representation this is the familiar kernel $W_k(p,p')=\beta\,\mathcal{O}(h_k^{(k-1)})(p,p')/(E_0(p)+E_0(p'))$.

## Context

The Douglas-Kroll-Hess hierarchy is the most widely used scalar-relativistic and spin-orbit Hamiltonian family in quantum chemistry. This theorem is its algebraic core: each step is a well-posed Sylvester equation whose solution exists because the energy denominators $E_0(p)+E_0(p')$ are bounded below by $2mc^2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Conjugating by $e^{\lambda^kW}$ leaves all coefficients of order below $k$ unchanged and adds $[W,\beta E_0]$ to the order-$k$ coefficient. For odd $W$ one has $[W,\beta E_0]=-\beta(WE_0+E_0W)$, which is odd, so the order-$k$ odd part vanishes exactly when $E_0W+WE_0=\beta\mathcal{O}(h_k^{(k-1)})$. Because $E_0\ge\mu>0$, the integral formula converges in norm, solves this equation on $D(E_0)$, and is unique; skew-adjointness and oddness of $W$ follow since $\beta\mathcal{O}(h)$ is skew-adjoint and odd. Higher commutators with $W$ are bounded, so the transformed coefficients remain bounded and self-adjoint, and induction on $k$ completes the proof. Prerequisites are the Sylvester (Lyapunov) equation for positive self-adjoint operators, formal power series of operators with the Baker-Campbell-Hausdorff expansion, and boundedness of the free-particle Douglas-Kroll kinematic factors.

## Sources

- [M. Douglas and N. M. Kroll, Quantum electrodynamical corrections to the fine structure of helium, Ann. Phys. 82 (1974) 89-155](https://doi.org/10.1016/0003-4916%2874%2990333-9)
- [A. Wolf, M. Reiher and B. A. Hess, The generalized Douglas-Kroll transformation, J. Chem. Phys. 117 (2002) 9215-9226](https://doi.org/10.1063/1.1515314)
