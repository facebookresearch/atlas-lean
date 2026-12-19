# Radcliffe–Rass asymptotic speed of the non-reducible n-type epidemic

For a non-reducible $n$-type deterministic spatial epidemic started from a localized infection, the cumulative infection of every type spreads at a common asymptotic speed $c_0$ given by the Perron root of the Laplace-transformed infection kernel, and travelling waves exist for speeds $c>c_0$ and not for $c<c_0$.

Let types $i=1,\dots,n$ occupy $\mathbb{R}$ with initial susceptible densities $\sigma_i>0$, and let $u_i(t,x)$ be the cumulative force of infection (so $1-e^{-u_i}$ is the proportion of type-$i$ susceptibles ever infected) in the Kendall-type model $u_i(t,x)=\sum_j\int_0^t\!\int_{\mathbb{R}}\sigma_j\bigl(1-e^{-u_j(t-s,x-y)}\bigr)K_{ij}(s,y)\,dy\,ds+f_i(t,x)$, with nonnegative kernels $K_{ij}\in L^1$, symmetric in $y$, whose total-mass matrix $(\sigma_j\int\!\!\int K_{ij})$ is irreducible with spectral radius $R_0>1$, and with $\hat K(\theta,c)_{ij}=\sigma_j\int_0^\infty\!\int_{\mathbb{R}}e^{\theta y-c\theta s}K_{ij}(s,y)\,dy\,ds$ finite for $\theta$ near $0$. The forcing $f_i$ is continuous, nonnegative, bounded, nondecreasing in $t$ and supported in $x$ in a fixed compact set, and for some $j$ it is positive on a nonempty open subset of $(0,\infty)\times\mathbb{R}$.

**Theorem (Radcliffe and Rass, 1986).** Under the hypotheses above, with

$$
c_0=\inf_{\theta\in\Theta}\,\inf\bigl\{c\ge 0:\ \rho\bigl(\hat K(\theta,c)\bigr)\le 1\bigr\},\qquad\Theta=\bigl\{\theta>0:\ \hat K(\theta,0)\ \text{has finite entries}\bigr\},
$$

for every $c>c_0$, $\sup_{|x|\ge ct}u_i(t,x)\to 0$, and for every $c\in(0,c_0)$, $\liminf_{t\to\infty}\min_{|x|\le ct}u_i(t,x)>0$, for all types $i$. Separately, the source shows that travelling waves of the cumulative-infection system exist for every $c>c_0$ and do not exist for $0\le c<c_0$.

## Depends on

None.

## Proof depends on

- [Asymptotic speed of propagation for the spatial Kermack–McKendrick epidemic](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/asymptotic-speed-of-propagation-for-the-spatial-kendall-type-epidemic.md)
- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multitype spatial integral equations and the Laplace-transformed next-generation matrix.
2. Perron root as a function of $(\theta,c)$ and the definition of $c_0$.
3. Upper bound by linear comparison, lower bound by subsolutions, and existence of travelling waves.

## Sources

- [J. Radcliffe and L. Rass, *The asymptotic speed of propagation of the deterministic non-reducible n-type epidemic*, Journal of Mathematical Biology 23 (1986), 341-359](https://doi.org/10.1007/BF00275253)
