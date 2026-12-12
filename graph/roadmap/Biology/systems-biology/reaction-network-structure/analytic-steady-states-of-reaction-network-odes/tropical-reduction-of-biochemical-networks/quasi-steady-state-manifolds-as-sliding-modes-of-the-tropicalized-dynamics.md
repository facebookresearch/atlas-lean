# Quasi-steady-state manifolds as sliding modes of the tropicalized dynamics

Fix a binomial fast flux in direction $\nu\in\mathbb R^n$ over a common denominator: on $x\in\mathbb R^n_+$, $\dot x=\nu\,(c_1x^\alpha-c_2x^\beta)/Q(x)$ with $Q(x)=\sum_{k=0}^{m}b_kx^{\gamma_k}$ and $\alpha,\beta,\gamma_k\in\mathbb N^n$, slow contributions frozen. Assume $c_1,c_2>0$, $\alpha\ne\beta$, $\nu\ne0$, every $b_k>0$, and the $\gamma_k$ pairwise distinct. In logarithmic coordinates $u=\log x$ write $S_1(u)=\log c_1+\langle\alpha,u\rangle$, $S_2(u)=\log c_2+\langle\beta,u\rangle$, $S_Q(u)=\max_k\{\log b_k+\langle\gamma_k,u\rangle\}$ and $\mathbf n=\alpha-\beta$. The smooth fast field is $F(u)_i=\nu_i\,(c_1x^\alpha-c_2x^\beta)/(Q(x)\,x_i)$ at $x=e^u$; its tropical branches are $f_+(u)_i=\nu_i\,e^{S_1(u)-S_Q(u)-u_i}$ and $f_-(u)_i=-\nu_i\,e^{S_2(u)-S_Q(u)-u_i}$. Let $H=\{u:\langle\mathbf n,u\rangle=\log c_2-\log c_1\}$.

**Theorem.**

1. $\mathbf n\ne0$ and $H\ne\emptyset$; the zero set $\{u:F(u)=0\}$, the balance set $\{u:c_1e^{\langle\alpha,u\rangle}=c_2e^{\langle\beta,u\rangle}\}$, the maximum-tie tropical variety $\{u:S_1(u)=S_2(u)=\max(S_1(u),S_2(u))\}$ and $H$ are all equal.
2. If, for every $u\in H$, the map $t\mapsto\langle\mathbf n,F(u+t\mathbf n)\rangle$ has a negative derivative at $t=0$, then at every $u\in H$: $\langle\mathbf n,f_-(u)\rangle>0$, $\langle\mathbf n,f_+(u)\rangle<0$, and $\langle\mathbf n,(1-\theta)f_-(u)+\theta f_+(u)\rangle=0$ for some $\theta\in(0,1)$.
3. For $\dot x=1-x+y/4$, $\dot y=1$, let $D=\{(x,y):x>0,\ 0<y<2\}$, $g_+(u)=(e^{-u_1},e^{-u_2})$ and $g_-(u)=(-1,e^{-u_2})$ for $u=(u_1,u_2)$. Then $\log(y/4)+\log2<0$ on $D$, and for every $\delta\in(0,\log(5/4))$ there are $0<t_0<\tau<T<1$ such that: $z(t)=(1+t/4,\,1+t)$ lies in $D$ for $t\in[0,T]$ and solves the system on $(0,T)$; $w(t)=(0,\log(1+t))$ is continuous on $[0,T]$, has $w_1(t)=0$ there, and at each $t\in(0,T)$ has derivative $(1-\theta)g_+(w(t))+\theta g_-(w(t))$ for some $\theta\in(0,1)$; $g_+(w(t))_1>0>g_-(w(t))_1$ for $t\in[0,T]$; $\|\log z(t)-w(t)\|_\infty\le\delta$ for $t\in[0,t_0]$; and $\|\log z(\tau)-w(\tau)\|_\infty>\delta$.

## Remarks

The source's claims beyond the statement above. Noel, Grigoriev, Vakulenko and Radulescu (arXiv:1109.4085v2, Section 6, Theorem 1): "If the smooth dynamics obeys QE or QSS conditions and if the pruned polynomial $\tilde P$ defining the fast dynamics is a 2-nomial, then the QE or QSS equations define a hyperplane of the tropical variety of $\tilde P$. The stability of the QE of QSS manifold implies the existence of a sliding mode of the tropicalization along this hyperplane." After the theorem: "The converse result, i.e. deducing the stability of the QE/QSS manifold from the existence of a sliding mode on the tropical variety may be wrong."

## Proof sketch

For a binomial $\tilde P=M_1-M_2$, the QE/QSS condition $M_1=M_2$ is a hyperplane in log coordinates, namely where the two monomials tie, which is exactly the tropical variety. On each side one monomial dominates, so the tropicalized vector field points in the direction set by that monomial. Stability of the smooth slow manifold means the fields on both sides point toward it. The normal components then have opposite signs, which is Filippov's condition for a sliding mode.

## Sources

- Vincent Noel, Dima Grigoriev, Sergei Vakulenko and Ovidiu Radulescu, "Tropical Geometries and Dynamics of Biochemical Networks Application to Hybrid Cell Cycle Models", *Electronic Notes in Theoretical Computer Science* 284 (2012), 75–91, <https://doi.org/10.1016/j.entcs.2012.05.016>. Preprint version: arXiv:1109.4085 (2011), Sections 2–6 (Definitions 1–7, Theorem 1), <https://doi.org/10.48550/arXiv.1109.4085>. The example in item 3 of the theorem is not in the source.
