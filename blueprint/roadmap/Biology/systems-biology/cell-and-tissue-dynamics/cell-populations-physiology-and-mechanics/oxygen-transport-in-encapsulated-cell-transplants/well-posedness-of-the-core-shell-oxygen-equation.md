# Well-posedness of the core–shell oxygen equation

This page concerns the time-dependent model of oxygen transport into transplanted cells enclosed in a protective shell. It asks whether the evolution problem with strong initial data has a solution, whether that solution is unique, and how it depends on the initial data.

**Setting.** Transplanted cells occupy a core $\Omega_1$ surrounded by a protective shell $\Omega_2$; $\Omega=\Omega_1\cup\Gamma\cup\Omega_2\subset\mathbb R^N$ ($N\ge2$, $N=3$ in applications) is bounded, $\Gamma=\partial\Omega_1$ is a closed connected $C^2$ hypersurface and $S=\partial\Omega$ is the outer boundary, of class $C^{1,1}$. (The source takes $\Gamma$ and $S$ piecewise $C^1$; the $H^2$ regularity up to $S$ required by $D(A)$ below, which its proof takes from standard elliptic regularity, needs more than a piecewise $C^1$ outer boundary, and $C^{1,1}$ suffices.) After a linear change of variables the non-dimensional oxygen variable $u$ satisfies

$$\partial_tu-b\,\Delta u=\mathbb 1_{\Omega_1}\varphi(u)\quad\text{in }(\Omega\setminus\Gamma)\times(0,T),\qquad u|_S=0,\qquad [u]_\Gamma=0,\qquad [b\,\nabla u\cdot\nu]_\Gamma=0,$$

with piecewise constant diffusivity $b=b_1$ in $\overline\Omega_1$, $b=b_2$ in $\Omega_2$ ($b_1,b_2>0$), a Dirichlet condition expressing a stable oxygen supply outside, continuity of concentration and flux across $\Gamma$, and Michaelis–Menten consumption only in the core. Here $\mathbb 1_{\Omega_1}$ is the indicator function of $\Omega_1$, $[\cdot]_\Gamma$ is the jump across $\Gamma$ (the trace from $\Omega_2$ minus the trace from $\Omega_1$), $\nu$ is the unit normal on $\Gamma$ pointing into $\Omega_2$, and

$$\varphi(z)=\begin{cases}\dfrac{c_0-z}{c_1-z},& z\le c_0,\\[4pt] 0,& z>c_0,\end{cases}\qquad 0<c_0<c_1,$$

where $z>c_0$ corresponds to zero oxygen (cells dying from hypoxia, no consumption). The function $\varphi$ is decreasing, takes values in $[0,1)$, is Lipschitz with constant $1/(c_1-c_0)$, and satisfies $z\varphi(z)\le c_0$.

Let $V=H^1_0(\Omega)$, $H=L^2(\Omega)$, $A(u)=-b\Delta u-\mathbb 1_{\Omega_1}\varphi(u)$ with domain $D(A)$ of $u\in V$ that are $H^2$ on each $\Omega_i$ and satisfy the flux condition.

The initial condition is $u(0)=u_0$. Here $\mathrm{Lip}(0,T;D(A))$ denotes the Lipschitz continuous maps from $[0,T]$ into $D(A)$, and $C_w(0,T;H)$ denotes the maps from $[0,T]$ into $H$ that are continuous for the weak topology of $H$.

**Theorem.** For $u_0\in D(A)$ the problem $u'+A(u)=0$ has a unique solution $u\in C^0([0,T];H)\cap\mathrm{Lip}(0,T;D(A))$ with $u'\in C_w(0,T;H)$ for every $T>0$, depending continuously on $u_0$ in $D(A)$.

## Expansion

Because $\varphi$ is decreasing, $-\mathbb 1_{\Omega_1}\varphi$ is monotone, so $A$ is a maximal monotone operator on $H$. The Kōmura–Kato theory of monotone evolution equations then gives the result.

## Sources

- T. G. de Jong, G. Prokert, A. E. Sterk, "Reaction-diffusion transport into core-shell geometry: Well-posedness and stability of stationary solutions", arXiv:2305.03397 (2023), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2305.03397>.
