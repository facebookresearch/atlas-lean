# Coefficient integrals on a local algebraic branch

Let $P\in\mathbb C[z_1,\ldots,z_d,y]$ with $d\ge1$, and suppose $c$ is a simple root of $P(0,y)$, meaning $P(0,c)=0$ and $\partial_yP(0,c)\ne0$. There are open neighbourhoods $V$ of $(0,c)$ and $U$ of $0$ such that projection onto the $z$-coordinates is a homeomorphism from $V\cap\{P=0\}$ onto $U$, with analytic inverse $z\mapsto(z,f(z))$; this states biholomorphicity in graph coordinates. Let $f$ be the resulting branch with $f(0)=c$. Take a positively oriented product torus $T=\prod_{j=1}^d\{|z_j|=r_j\}$ with every $r_j>0$, whose closed polydisk lies in $U$, and orient its lift $C$ by this projection. Explicitly, the lift is parametrized by $\theta\mapsto(z(\theta),f(z(\theta)))$, where $z_j(\theta)=r_je^{i\theta_j}$ and $0\le\theta_j\le2\pi$, in increasing coordinate order. For $\boldsymbol n\in\mathbb Z_{\ge0}^d$, define $[z^{\boldsymbol n}]f=(\prod_j n_j!)^{-1}\partial_1^{n_1}\cdots\partial_d^{n_d}f(0)$, applying the coordinate-$d$ derivatives first and the coordinate-$1$ derivatives last. The pulled-back integrand is integrable, and $[z^{\boldsymbol n}]f=(2\pi i)^{-d}\int_C y\,\prod_{j=1}^d z_j^{-n_j-1}\,dz_1\wedge\cdots\wedge dz_d$, where the lifted integral is represented by its pullback under projection using `torusIntegral`, which includes the oriented differential factors.

## Expansion

Proof prerequisites:

- [Weierstrass preparation theorem](../../../../../Analysis/complex-analysis/several-complex-variables/weierstrass-preparation.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §13.5, simple-root projection and the change from (13.2) to (13.3), printed p. 448. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
