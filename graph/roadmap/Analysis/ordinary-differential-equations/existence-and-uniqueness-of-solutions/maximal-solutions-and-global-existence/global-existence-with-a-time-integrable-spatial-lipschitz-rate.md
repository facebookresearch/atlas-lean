# Global existence with a time-integrable spatial Lipschitz rate

Let $n\ge1$, $t_0<T$, and let $f:U\to\mathbb R^n$ be continuous on an open set $U\subseteq\mathbb R\times\mathbb R^n$ containing $[t_0,T]\times\mathbb R^n$. Suppose $f(t,\cdot)$ is locally Lipschitz in the state variable. Take its spatial Lipschitz rate over the **entire** state space at each time in the slab:

$$
L(t)=\sup_{\substack{u,v\in\mathbb R^n\\u\ne v}}\frac{\lVert f(t,u)-f(t,v)\rVert}{\lVert u-v\rVert}.
$$

Regard $L$ as a nonnegative extended-real function. If its Lebesgue integral on $[t_0,T]$ is finite, then for each $x_0\in\mathbb R^n$ the initial value problem $x'=f(t,x)$, $x(t_0)=x_0$, has a unique classical solution on the full interval $[t_0,T]$, with one-sided derivatives at its endpoints.

In particular, if $U=\mathbb R\times\mathbb R^n$ and $L$ has finite nonnegative Lebesgue integral on $[-R,R]$ for every $R>0$, the solution from any initial time and state is defined for all real times.

## Related topics

- [Global existence and uniqueness for globally Lipschitz ODEs](ode-global-exists-of-global-lipschitz.md): allows a Banach state space but assumes one uniform Lipschitz constant in time.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), author’s AMS-authorized preliminary version (preface April 2012), [§2.3, Corollary 2.6, (2.32), printed p. 41](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=52); [Theorem 2.5, Picard-iterate estimate (2.29), pp. 40–41](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=51), using [Theorem 2.4, pp. 39–40](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=50).
