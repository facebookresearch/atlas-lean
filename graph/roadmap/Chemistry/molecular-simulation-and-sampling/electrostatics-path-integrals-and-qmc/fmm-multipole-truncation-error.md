# Greengard-Rokhlin Multipole Truncation Error Bound in 3D

If charges lie in a ball of radius $a$ about the origin and a target lies at distance $r>a$, the order-$p$ multipole expansion of their Coulomb potential has error at most $\frac{A}{r-a}(a/r)^{p+1}$, where $A=\sum_i|q_i|$. Matching bounds hold for local expansions and for shifted multipole expansions.

Let $P_n$ denote the Legendre polynomial of degree $n$, and let $Y_n^m$, $-n\le m\le n$, be the spherical harmonics normalized as $Y_n^m(\theta,\phi)=\sqrt{\frac{(n-|m|)!}{(n+|m|)!}}P_n^{|m|}(\cos\theta)e^{\mathrm{i}m\phi}$. Let $q_1,\dots,q_N\in\mathbb{R}$ be charges at points $x_1,\dots,x_N\in\mathbb{R}^3$, put $A=\sum_{i=1}^N|q_i|$, and let $\Phi(x)=\sum_{i=1}^Nq_i/|x-x_i|$ for $x\notin\{x_1,\dots,x_N\}$. For $x\ne 0$ and $x_i\ne 0$, let $\gamma_i$ be the angle between $x$ and $x_i$ (with $P_n(\cos\gamma_i)$ read as $\delta_{n0}$ when $x_i=0$).

**Theorem.** (a) *Multipole expansion.* Let $a>0$, suppose $|x_i|\le a$ for all $i$, and let $|x|=r>a$. For every integer $p\ge 0$ define

$$
\Phi_p(x)=\sum_{n=0}^p\frac{1}{r^{n+1}}\sum_{i=1}^Nq_i|x_i|^nP_n(\cos\gamma_i)=\sum_{n=0}^p\sum_{m=-n}^n\frac{M_n^m}{r^{n+1}}Y_n^m(\theta,\phi),
$$

where $(r,\theta,\phi)$ are the spherical coordinates of $x$, $M_n^m=\sum_iq_i\rho_i^nY_n^{-m}(\alpha_i,\beta_i)$, and $(\rho_i,\alpha_i,\beta_i)$ are those of $x_i$. Then

$$
|\Phi(x)-\Phi_p(x)|\le\frac{A}{r-a}\Bigl(\frac{a}{r}\Bigr)^{p+1}.
$$

(b) *Local expansion.* Let $R>0$, suppose $|x_i|\ge R$ for all $i$, and let $|x|=r<R$. With $\Psi_p(x)=\sum_{n=0}^pr^n\sum_iq_i|x_i|^{-n-1}P_n(\cos\gamma_i)$,

$$
|\Phi(x)-\Psi_p(x)|\le\frac{A}{R-r}\Bigl(\frac{r}{R}\Bigr)^{p+1}.
$$

(c) *Shifted multipole expansion.* Suppose $|x_i-z_0|\le a$ for all $i$, and let $|x|=r>a+|z_0|$. Translating the multipole expansion about $z_0$ to the origin, the order-$\le p$ coefficients about the origin depend only on the order-$\le p$ coefficients about $z_0$. The resulting order-$p$ expansion $\Phi_p^{\mathrm{shift}}$ coincides with the order-$p$ expansion of (a) about the origin and satisfies

$$
|\Phi(x)-\Phi_p^{\mathrm{shift}}(x)|\le\frac{A}{r-(a+|z_0|)}\Bigl(\frac{a+|z_0|}{r}\Bigr)^{p+1}.
$$

## Context

These truncation bounds are what make the fast multipole method an algorithm with controlled error. They say that the order $p=O(\log(1/\epsilon))$ suffices for accuracy $\epsilon$ whenever source and target clusters are well separated.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $|x_i|<|x|$ the generating function of Legendre polynomials gives $1/|x-x_i|=\sum_{n\ge0}|x_i|^n|x|^{-n-1}P_n(\cos\gamma_i)$. Since $|P_n|\le 1$ on $[-1,1]$, the tail after order $p$ is bounded by the geometric series $\sum_{n>p}a^n/r^{n+1}=(a/r)^{p+1}/(r-a)$. The spherical-harmonic form follows from the addition theorem $P_n(\cos\gamma)=\sum_{m=-n}^nY_n^{-m}(\alpha,\beta)Y_n^m(\theta,\phi)$ in this normalization. Part (b) is the same argument with the roles of $|x|$ and $|x_i|$ exchanged. Part (c) uses uniqueness of the exterior harmonic expansion: since all charges lie in the ball of radius $a+|z_0|$ about the origin, the shifted expansion equals the expansion of (a) with that radius, and the translation formula is lower triangular in the order $n$. Prerequisites: the Legendre generating function and the bound $|P_n|\le1$, the spherical-harmonic addition theorem, and uniqueness of expansions of harmonic functions outside a ball.

## Sources

- L. Greengard, V. Rokhlin, A fast algorithm for particle simulations, J. Comput. Phys. 73 (1987) 325-348. [doi:10.1016/0021-9991(87)90140-9](https://doi.org/10.1016/0021-9991%2887%2990140-9)
- L. Greengard, V. Rokhlin, A new version of the fast multipole method for the Laplace equation in three dimensions, Acta Numerica 6 (1997) 229-269. [doi:10.1017/S0962492900002725](https://doi.org/10.1017/S0962492900002725)
