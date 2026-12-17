# Fine–coarse variance for Milstein with a Lipschitz terminal payoff

Let $T>0$, and let $B$ be a standard real Brownian motion on $[0,T]$ with respect to the filtration on a filtered probability space. Fix a deterministic initial value $x_0\in\mathbb R$ and Borel functions $a,b:[0,T]\times\mathbb R\to\mathbb R$, with $b(t,\cdot)$ differentiable for each $t\in[0,T]$. Let $X$ solve the scalar Itô equation $dX_t=a(t,X_t)\,dt+b(t,X_t)\,dB_t$ on $[0,T]$ with $X_0=x_0$, and assume $\mathbb E|X_T|^2<\infty$. For each integer $\ell\ge0$, let $U_\ell$ be the terminal value $Y_{2^\ell}$ of the [scalar Milstein scheme](scalar-milstein-scheme.md) with $N=2^\ell$ uniform steps of size $h_\ell=T2^{-\ell}$. All levels use the same Brownian motion $B$, so each coarse increment is the sum of the two fine increments over that interval. Assume strong order one at the terminal time in $L^2$: there is a finite constant $C\ge0$, independent of $\ell$, such that $\mathbb E|U_\ell-X_T|^2\le C h_\ell^2$ for every $\ell\ge0$. Let $f:\mathbb R\to\mathbb R$ satisfy $|f(x)-f(y)|\le K|x-y|$ for all real $x,y$ and some finite $K\ge0$. Then the fine–coarse payoff variance satisfies

$$\operatorname{Var}\bigl(f(U_\ell)-f(U_{\ell-1})\bigr)=O(h_\ell^2),\qquad \ell\ge1,$$

meaning that one finite constant bounds the ratio of this variance to $h_\ell^2$ for all $\ell\ge1$. For a square-integrable random variable $Z$, $\operatorname{Var}(Z)=\mathbb E[(Z-\mathbb E Z)^2]$.

## Depends on

- [Scalar Milstein scheme](scalar-milstein-scheme.md)
- [Strong and weak order of convergence](strong-and-weak-order-of-convergence.md)

## Proof depends on

None.

## Sources

- M. B. Giles, Multilevel Monte Carlo methods, Acta Numerica 24 (2015), 259–328, author copy https://people.maths.ox.ac.uk/gilesm/files/acta15.pdf, §5.1, fine–coarse coupling and variance inequalities on author-copy p. 29; §5.2, Lipschitz-payoff variance rate on author-copy pp. 33–35.
