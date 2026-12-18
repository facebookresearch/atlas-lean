# Martingale formulation of the spatial limit with fluctuating selection

Fix an integer $d\ge1$, an environmental covariance kernel $g$ satisfying the diagonal Lipschitz condition, a Laplacian coefficient $D>0$, a scale $c>0$, and a selection parameter $s\ge0$. Write $I_d=1$ for $d=1$ and $I_d=0$ for $d\ge2$. For a Lebesgue measurable profile $v:\mathbb R^d\to[0,1]$, set $H_v(x)=v(x)(1-v(x))$. For a real smooth compactly supported test function $f$ on $\mathbb R^d$, define

$$
B_f(v)=D\int_{\mathbb R^d}v(x)\Delta f(x)\,dx+c^2s^2\int_{\mathbb R^d}H_v(x)(1-2v(x))f(x)\,dx
$$

and

$$
Q_f(v)=I_dc^2\int_{\mathbb R^d}H_v(x)f(x)^2\,dx+2c^2s^2\int_{\mathbb R^d}\int_{\mathbb R^d}g(x,y)H_v(x)H_v(y)f(x)f(y)\,dx\,dy.
$$

Here $\Delta f=\sum_{j=1}^d\partial_j^2 f$, and all spatial integrals use Lebesgue measure. Fix a Lebesgue measurable initial profile $v_0:\mathbb R^d\to[0,1]$ and a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$. Let $w:\Omega\times[0,\infty)\times\mathbb R^d\to[0,1]$ be measurable for the product of $\mathcal F$ and the Borel sigma-algebras on time and space. Write $w_t(\omega,x)=w(\omega,t,x)$ and require each $w_t$ to be measurable for $\mathcal F_t\otimes\mathcal B(\mathbb R^d)$. Require also that, with $\mathbb P$-probability one, $w_0(\omega,x)=v_0(x)$ for Lebesgue-almost every $x$. The field solves the martingale problem if, for every such $f$ and every real smooth compactly supported function $F$ on $\mathbb R$, the process

$$
F(Z_t)-F(Z_0)-\int_0^t\left(F'(Z_r)B_f(w_r)+\tfrac12 F''(Z_r)Q_f(w_r)\right)\,dr,
\qquad Z_t=\int_{\mathbb R^d}w_t(x)f(x)\,dx,
$$

is a continuous martingale with respect to $(\mathcal F_t)_{t\ge0}$. The term multiplied by $I_d$ is the genetic-drift contribution; the double integral is the environmental contribution.

## Depends on

- [Environmental covariance kernel](environmental-covariance-kernel.md)

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), article 25, doi:10.1214/21-EJP593, Theorem 4.6, equations (4.4)–(4.5), pp. 15–16.
