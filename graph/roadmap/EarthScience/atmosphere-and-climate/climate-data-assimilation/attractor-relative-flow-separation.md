# Flow separation from a trajectory on the attractor

Let $d\ge 1$ be an integer and use the Euclidean inner product and norm on $\mathbb R^d$. Let $A$ be linear, let $B:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ be symmetric and bilinear, and let $f\in\mathbb R^d$ be fixed. Suppose $\dot u+Au+B(u,u)=f$ generates a flow $\Psi_t$ for all $t\ge 0$, where $\Psi_t(x)$ is the state at time $t$ starting from $x$. Assume that for some $\lambda,c>0$ and all $x,y\in\mathbb R^d$, $\langle Ax,x\rangle\ge\lambda\|x\|^2$, $\langle B(x,x),x\rangle=0$, and $\langle B(x,y),y\rangle\le c\|x\|\|y\|^2$. Let $\Lambda$ be the global attractor: a nonempty compact invariant set that attracts every bounded set uniformly in Euclidean distance. If $\|x\|\le R$ for every $x\in\Lambda$ for some $R>0$, then for every $v_0\in\Lambda$, $w_0\in\mathbb R^d$, and $h>0$,

$$
\|\Psi_h(v_0)-\Psi_h(w_0)\|\le \exp\!\left(\frac{2c^2R^2}{\lambda}h\right)\|v_0-w_0\|.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- D. T. B. Kelly, K. J. H. Law, and A. M. Stuart, “Well-posedness and accuracy of the ensemble Kalman filter in discrete and continuous time,” Nonlinearity 27(10) (2014), 2579–2603, doi:10.1088/0951-7715/27/10/2579; arXiv:1310.3167v1, Assumption 2.3 and Lemma 2.6 with proof, pp. 3–4.
