# Local invariant manifolds and homoclinic intersection for the FitzHugh-Nagumo pulse

Fix $\epsilon=1/100$, $\gamma=5$, $a=1/10$, and $f(r)=r(r-a)(1-r)$. In the ordered coordinates $(\phi_1',\phi_1,\phi_2)$, the travelling-wave system on $\mathbb{R}$ is

$$
\partial_y\phi=DX(0)\phi+B(\phi_1),
\tag{2.15}
$$

where

$$
DX(0)=
\begin{pmatrix}
-c&a&1\\
1&0&0\\
0&-c^{-1}\epsilon&c^{-1}\epsilon\gamma
\end{pmatrix},
\qquad
B(\phi_1)=
\begin{pmatrix}
-f(\phi_1)-a\phi_1\\
0\\
0
\end{pmatrix},
\qquad DB(0)=0.
\tag{2.16}
$$

Set $\rho=2^{-5}$, $\varrho=2^{-96}$, and $R=1$. For $|c-c_0|\le\varrho$, the linearization has a negative real eigenvalue $\mu_0$ and a complex conjugate pair $\nu_0,\bar\nu_0$ with positive real part, with the numerical values

$$
c_0=0.4703362702\ldots,\qquad
\mu_0=-0.6628889605\ldots,\qquad
\nu_0=0.1494298049\ldots-i\cdot0.1605660907\ldots.
\tag{2.17}
$$

The eigenvalues and the parameterizations below depend on $c$. Let $\mathrm{U}_0$ be an eigenvector for $\mu_0$, with its second component equal to $1$. The local one-dimensional stable manifold $\mathcal{W}_c^s$ is parameterized by

$$
\phi^s(c,y)=\ell^s(c,r)+Z^s(c,r),
\qquad
r=e^{\mu_0(c)y},
\qquad
\ell^s(c,r)=r\mathrm{U}_0(c),
\qquad
\ell_1^s(c,r)=r,
\qquad
Z^s(c,r)=\mathcal{O}(r^2).
\tag{2.18}
$$

The subscript $1$ denotes the component corresponding to $\phi_1$. The nonlinear correction satisfies

$$
Z^s=[\partial_y-DX(0)]^{-1}B(\ell_1^s+Z_1^s),
\qquad
\partial_y=\mu_0r\partial_r.
\tag{2.19}
$$

Solve this equation order by order as $Z^s(c,r)=\sum_{k\ge2}Z_k(c)r^k$. Its analytic disk includes $r=e^{\mu_0(c)y_0}$ for $y_0=5/2$. Starting there, prolong $\phi^s(c,y)$ backward with a rigorous Taylor integrator through 27 steps to $y_{27}=-43$.

Let $\mathrm{V}_0$ be an eigenvector for $\nu_0$, also with its second component equal to $1$. The local two-dimensional unstable manifold $\mathcal{W}_c^u$ has the parameterization

$$
\phi^u(c,y)
=\Phi^u\bigl(c,Re^{\nu_0(c)y},Re^{\bar\nu_0(c)y}\bigr),
\tag{2.20}
$$

$$
\Phi^u(c,s_1,s_2)=\ell^u(c,s_1,s_2)+Z^u(c,s_1,s_2),
\qquad
\ell^u(c,s_1,s_2)=s_1\mathrm{V}_0(c)+s_2\bar{\mathrm{V}}_0(c),
\qquad
\ell_1^u(s_1,s_2)=s_1+s_2.
\tag{2.21}
$$

Its nonlinear correction satisfies

$$
Z^u=[\partial_y-DX(0)]^{-1}B(\ell_1^u+Z_1^u),
\qquad
\partial_y=\nu_0s_1\partial_{s_1}
+\bar\nu_0s_2\partial_{s_2}.
\tag{2.22}
$$

This equation has a unique formal expansion with no constant or linear terms,

$$
h(s_1,s_2)=\sum_{k,m\ge0}h_{k,m}s_1^ks_2^m,
\qquad h_{k,m}=0\quad\text{for }k+m\le1.
\tag{2.23}
$$

Let $\mathcal{B}$ be the Banach space of functions $g(c)=\sum_{n\ge0}g_n(c-c_0)^n$ analytic on $|c-c_0|<\varrho$, with finite norm $\lVert g\rVert=\sum_{n\ge0}|g_n|\varrho^n$. Let $\mathcal{A}_\rho^2$ be the Banach space of $\mathcal{B}$-valued analytic functions on the polydisk $\mathcal{D}_\rho^2=\{(s_1,s_2):|s_1|,|s_2|<\rho\}$ with finite coefficient norm

$$
\lVert h\rVert_\rho=\sum_{k,m\ge0}\lVert h_{k,m}\rVert\,\rho^{k+m}.
\tag{2.24}
$$

For real $c,\sigma,\tau$, define the intersection map

$$
\Upsilon(c,\sigma,\tau)
=\Phi^u(c,\sigma+i\tau,\sigma-i\tau)-\phi^s(c,-43).
\tag{2.25}
$$

A zero of $\Upsilon$ identifies a point on the local unstable manifold with the backward-prolonged stable orbit and hence gives a homoclinic intersection.

Lemma 2.2. For $c_0 - \varrho < c < c_0 + \varrho$ the eigenvalues of $DX(0)$ satisfy (2.17). The functions $Z_j^u$ defining the unstable manifold belong to $\mathcal{A}_\rho^2$, and $y \mapsto \phi^s(\cdot, y)$ is real analytic on $(-45, +\infty)$ with values in $\mathcal{B}$. In particular, $\Upsilon$ is well defined and differentiable on $|c - c_0| < \varrho$ and $|\sigma + i\tau| < \rho$, and in this domain there exists a cube where $\Upsilon$ has a unique zero, with $|c - c_0| < 2^{-172}$ on that cube.

## Expansion

- Verify the Section 5 computer-assisted bounds for the power series $Z^s$ and $Z^u$, the $27$-step Taylor prolongation to $y = -43$, and the unique zero of $\Upsilon$.

## Sources

- G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation, Nonlinear Anal. 113 (2015), 51–70, Section 2.2, Eqs. (2.15)–(2.25) and Lemma 2.2, PDF pp. 6–8. <https://doi.org/10.1016/j.na.2014.09.023>
- PDF p. 8 misprints $\mathcal{W}_c^s$ for $\mathcal{W}_c^u$ in the second manifold reference and “periodic pulse” for “homoclinic pulse”.
