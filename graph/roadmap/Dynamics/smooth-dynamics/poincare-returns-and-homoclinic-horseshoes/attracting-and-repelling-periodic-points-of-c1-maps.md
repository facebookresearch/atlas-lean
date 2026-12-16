# Attracting and repelling periodic points of $C^1$ maps

A periodic point of a $C^1$ map attracts nearby points when the derivative of the period iterate has all its eigenvalues inside the unit circle, and repels them when they all lie outside.

Let $U\subseteq\mathbb R^n$ be open, let $f:U\to U$ be $C^1$, and let $p\in U$ be periodic of period $m\ge1$, that is $f^m(p)=p$. Write $D(f^m)(p)$ for the derivative of the $m$-fold iterate at $p$.

*Attracting case.* If every eigenvalue $\mu$ of $D(f^m)(p)$ satisfies $|\mu|<1$, then for every $\theta<1$ larger than all these moduli there are a norm $\|\cdot\|$ on $\mathbb R^n$ and an open ball $B=\{x:\|x-p\|<r\}\subseteq U$ with $r>0$ such that

$$
\|f^m(x)-p\|\le\theta\,\|x-p\|\qquad\text{for every }x\in B .
$$

Consequently $f^m(B)\subseteq B$, every smaller ball about $p$ for this norm is mapped into itself by $f^m$, and $f^{mk}(x)\to p$ as $k\to\infty$ for every $x\in B$; in particular $p$ is attracting: it has an open neighbourhood $V=B$ all of whose points satisfy $f^{mk}(x)\to p$.

*Repelling case.* If every eigenvalue $\mu$ of $D(f^m)(p)$ satisfies $|\mu|>1$, then $p$ is repelling: there is an open neighbourhood $V$ of $p$ such that every $x\in V$ has a past history converging to $p$, that is, points $x_0=x,x_{-1},x_{-2},\dots$ of $U$ with $f(x_{-j-1})=x_{-j}$ for all $j\ge0$ and $x_{-mk}\to p$ as $k\to\infty$.

## Depends on

- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Related topics

- [Derivative test for a fixed point of a real function](../stability-of-equilibria/is-locally-asymptotically-stable-on-of-h.md): a one-dimensional fixed-point version of the attracting case, with Lyapunov stability.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=294), AMS Graduate Studies in Mathematics 140, author's preliminary version, §10.2, pp. 282–283, the definitions of forward and backward asymptotic points, attracting and repelling periodic points, and Theorem 10.1 with its proof, which gives the contraction estimate above from an adapted norm (Problem 3.48) and the mean value inequality on a small ball, and treats the repelling case through the local inverse of $f^m$.
