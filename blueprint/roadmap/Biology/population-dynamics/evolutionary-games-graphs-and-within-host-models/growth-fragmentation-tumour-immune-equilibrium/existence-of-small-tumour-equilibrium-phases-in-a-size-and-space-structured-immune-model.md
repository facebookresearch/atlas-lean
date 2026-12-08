# Existence of small-tumour equilibrium phases in a size- and space-structured immune model

**Model.** Tumour cells have size density $n(t,z)$ obeying a growth-fragmentation equation with growth rate $V(z)$, division operator $Q$ (mass-conserving, $\int_0^b zQ(n)\,dz=0$) and immune kill $n(t,z)\int_\Omega\delta(y)c(t,y)\,dy$. Antitumour immune cells $c(t,x)$ and protumour immune cells $c_r(t,x)$ move by diffusion and chemotaxis toward a potential $\phi$ solving $-\nabla\cdot(K\nabla\phi)=f(\mu_1)\sigma$, where $\mu_1=\int zn\,dz$ is total tumour mass; tumour-secreted cytokines satisfy $I'=\psi(\mu_1)-\tau I$. Effector cells are activated at rate $g(\mu_1)S$, suppressed by $k_cc\,c_r$ and converted to protumour cells at rate $k_rI\theta c$. Assume $f,g,\psi\ge 0$ nondecreasing, $f(0)=g(0)=\psi(0)=\psi'(0)=0$, $g'(0)S\not\equiv 0$, a kill weight $\delta\ge0$ with $\delta\not\equiv0$, and homogeneous Dirichlet conditions for $c,c_r$. The source's Theorem 1 states no condition on $\delta$; the page assumes $\delta\not\equiv0$.

**Equilibrium condition.** Let $(\lambda,N)$ be the principal eigenpair of the growth-fragmentation operator, $\partial_z(VN)-Q(N)+\lambda N=0$, $N(0)=0$, $N>0$, $\int N=1$. A tumour equilibrium with size profile proportional to $N$ requires the cytotoxic effector field $C$ to satisfy

$$
\int_\Omega \delta(x)C(x)\,dx=\lambda .
$$

**Statement.** Let $\Omega\subset\mathbb R^d$ ($d\ge1$) be a bounded connected open set with a locally $C^3$ boundary and outward unit normal $\nu$. Let $D,K,\chi,\theta,\delta,S,S_r,\sigma$ be $C^2$ on $\bar\Omega$, with $D,K\ge a$ on $\bar\Omega$ for some $a>0$ and $\chi,\theta,\delta,S,S_r\ge0$ in $\Omega$. Let $f,g,\psi$ be nonnegative and nondecreasing on $[0,\infty)$, $C^2$ on some $[0,\varepsilon]$ with $\varepsilon>0$, with $f(0)=g(0)=\psi(0)=0$ and $\psi'(0)=0$ (derivatives at $0$ from the right). Assume $g'(0)S(x)>0$ and $\delta(x')>0$ for some $x,x'\in\Omega$, $\gamma,\gamma_r,\tau>0$ and $k_r,k_c\ge0$. Let $\Phi\in C^3(\bar\Omega)$ solve $\nabla\cdot(K\nabla\Phi)=\sigma$ in $\Omega$ with $K\nabla\Phi\cdot\nu=0$ on $\partial\Omega$. Call $(C,C_r,I)$ a stationary solution at mass $\mu$ and level $\ell$ if $C,C_r\in C^2(\bar\Omega)$, $C>0$ and $C_r\ge0$ in $\Omega$, $I\ge0$, $C=C_r=0$ on $\partial\Omega$,

$$
\begin{aligned}
&\gamma C+k_rI\theta C+k_cCC_r-f(\mu)\nabla\cdot(C\chi\nabla\Phi)-\nabla\cdot(D\nabla C)=g(\mu)S,\\
&\gamma_rC_r-f(\mu)\nabla\cdot(C_r\chi\nabla\Phi)-\nabla\cdot(D\nabla C_r)=I(S_r+k_r\theta C)
\end{aligned}
$$

in $\Omega$, $I=\psi(\mu)/\tau$, and $\delta C$ is integrable on $\Omega$ with $\int_\Omega\delta C\,dx=\ell$. Then there are $\ell^\star>0$, $\mu^\star>0$ and a function $\bar\mu_1$, strictly increasing on $(0,\ell^\star)$, such that for every $0<\ell<\ell^\star$: $0<\bar\mu_1(\ell)<\mu^\star$; there is a stationary solution at mass $\bar\mu_1(\ell)$ and level $\ell$; and $\bar\mu_1(\ell)$ is the only $\mu\in(0,\mu^\star)$ at which a stationary solution at level $\ell$ exists.

Moreover, when protumour cells do not alter tumour growth ($b_1=0$): let $b>0$, let $V\ge0$ be a growth rate and $Q$ a linear division operator with $\int_0^b zQ(u)\,dz=0$ whenever $u$, $zu$ and $zQ(u)$ are integrable on $(0,b)$, and let $(\lambda,N)$ satisfy $0<\lambda<\ell^\star$, $V$ and $N$ differentiable on $(0,b)$, $\partial_z(VN)-Q(N)+\lambda N=0$ on $(0,b)$, $N>0$ on $(0,b)$, $N(0)=0$, $N$ right-continuous at $0$, $\int_0^bN\,dz=1$ and $0<\int_0^bzN\,dz<\infty$. Then there is a stationary solution $(C,C_r,I)$ at mass $\bar\mu_1(\lambda)$ and level $\lambda$ such that the size profile $n=\bar\mu_1(\lambda)N/\int_0^bzN\,dz$, of mass $\bar\mu_1(\lambda)$, solves $\partial_z(Vn)-Q(n)+n\int_\Omega\delta C\,dx=0$ on $(0,b)$, and $\phi=-f(\bar\mu_1(\lambda))\Phi$ solves $-\nabla\cdot(K\nabla\phi)=f(\bar\mu_1(\lambda))\sigma$ in $\Omega$ with $K\nabla\phi\cdot\nu=0$ on $\partial\Omega$.

The source's simplified model takes $D$ and $K$ constant, and the source takes $k_r$ positive; the statement allows variable $D$, $K$, $\chi$ and vanishing $\chi$, $k_r$, $k_c$, adds the regularity, positivity and nondegeneracy conditions above, and asserts uniqueness of $\bar\mu_1(\ell)$ only among masses in $(0,\mu^\star)$.

## Remarks

The source's claims beyond the statement above. Theorem 1 of Atsou, Anjuère, Braud and Goudon (2021): "Let $\Phi$ be the solution of $\nabla_x\cdot(K\nabla_x\Phi)=\sigma$, endowed with the homogeneous Neumann boundary condition. There exists $\ell^\star>0$ such that for any $0<\ell<\ell^\star$, there exists a unique $\bar\mu_1(\ell)>0$ and $(C_{\bar\mu_1(\ell)},C_{r,\bar\mu_1(\ell)},I_{\bar\mu_1(\ell)})$, solution of the stationary equations [(23a)–(23d)] satisfying $\int_\Omega\delta C\,dx=\ell$" (display set inline; italics not reproduced; upright d set italic).

## Sources

- Atsou K, Anjuère F, Braud VM, Goudon T. A size and space structured model of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in tumorigenesis. *PLoS ONE* (2021) e0259291. <https://doi.org/10.1371/journal.pone.0259291>. PMCID: PMC8608488. Eqs. (12a)-(12g), (21)-(22), (23a)-(23d), Theorem 1.
