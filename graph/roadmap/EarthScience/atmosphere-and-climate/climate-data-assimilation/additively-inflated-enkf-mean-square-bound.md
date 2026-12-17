# Long-time mean-square bound for the additively inflated EnKF

Let $d$ and $K$ be integers with $1\le d\le K$, and use the Euclidean inner product and norm on $\mathbb R^d$. Let $\Psi_t(x)$ be the solution at time $t\ge0$ from $x$ of $\dot u+Au+B(u,u)=f$, where $A:\mathbb R^d\to\mathbb R^d$ is linear, $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ is symmetric bilinear, and $f\in\mathbb R^d$ is fixed. Assume the flow is defined for all $t\ge0$ and that, for constants $\lambda,c>0$ and every $x,y\in\mathbb R^d$, $\langle Ax,x\rangle\ge\lambda\|x\|^2$, $\langle B(x,x),x\rangle=0$, and $\langle B(x,y),y\rangle\le c\|x\|\|y\|^2$. Let $\Lambda$ be a nonempty compact invariant set attracting each bounded set uniformly in Euclidean distance, with $\|x\|\le R$ on $\Lambda$ for some $R>0$.

Fix $h,\gamma,\alpha>0$. Take $u_0\in\Lambda$ almost surely and set $u_j=\Psi_{jh}(u_0)$ for integers $j\ge0$. At time $j+1$ the full-state observation is $y_{j+1}=u_{j+1}+\xi_{j+1}$. In the perturbed-observation EnKF cycle, use $y_{j+1}+\eta_{j+1}^{(k)}$ for member $k$, where all $\xi_{j+1}$ and $\eta_{j+1}^{(k)}$, over $j\ge0$ and $1\le k\le K$, are mutually independent centered Gaussian vectors with covariance $\gamma^2 I_d$ and are independent of the initial signal and ensemble. Here $I_d$ is the identity matrix. For forecast members $\widehat v_{j+1}^{(k)}=\Psi_h(v_j^{(k)})$, let $\overline v_{j+1}=K^{-1}\sum_{k=1}^K\widehat v_{j+1}^{(k)}$ and set

$$
\widehat C_{j+1}=\frac1K\sum_{k=1}^K(\widehat v_{j+1}^{(k)}-\overline v_{j+1})(\widehat v_{j+1}^{(k)}-\overline v_{j+1})^\top,\qquad D_{j+1}=\widehat C_{j+1}+\alpha^2 I_d.
$$

With $\top$ denoting transpose, the full-observation analysis using this inflated covariance is

$$
v_{j+1}^{(k)}=\widehat v_{j+1}^{(k)}+D_{j+1}(D_{j+1}+\gamma^2 I_d)^{-1}(y_{j+1}+\eta_{j+1}^{(k)}-\widehat v_{j+1}^{(k)}).
$$

Suppose the initial errors have finite second moments, and put $\beta=2c^2R^2/\lambda$ and $\theta=\gamma^2 e^{2\beta h}/(\gamma^2+\alpha^2)$. If $\theta<1$, then for every $j\ge0$ and $1\le k\le K$,

$$
\mathbb E\|v_j^{(k)}-u_j\|^2\le\theta^j\mathbb E\|v_0^{(k)}-u_0\|^2+2K\gamma^2\frac{1-\theta^j}{1-\theta}.
$$

In particular, the limit superior of each member's mean-square error is at most $2K\gamma^2/(1-\theta)$.

## Depends on

- [Perturbed-observation ensemble Kalman filter (EnKF) cycle](ensemble-kalman-filter-climate-assimilation.md)

## Proof depends on

- [Flow separation from a trajectory on the attractor](attractor-relative-flow-separation.md)

## Sources

- D. T. B. Kelly, K. J. H. Law, and A. M. Stuart, “Well-posedness and accuracy of the ensemble Kalman filter in discrete and continuous time,” Nonlinearity 27(10) (2014), 2579–2603, doi:10.1088/0951-7715/27/10/2579; arXiv:1310.3167v1, Assumptions 2.3 and 2.5, Section 4.3, equation (4.4) and Theorem 4.4, p. 9.
