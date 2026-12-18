# The parameter-derivative update for a centered Volterra equation

Let $J=[-a,a]$ with $a>0$, and let $W\subseteq\mathbb R^d$ and $P\subseteq\mathbb R^m$ be nonempty open sets, where $d,m\ge1$ are integers. Let $F:J\times W\times P\to\mathbb R^d$ be the continuous kernel of a Volterra equation with zero free term. Assume its Fréchet partial derivatives $D_zF$ in the state and $D_\lambda F$ in the parameter exist and are jointly continuous on $J\times W\times P$. For $\lambda\in P$, a continuous state curve $z:J\to W$, and a continuous matrix curve $v:J\to\mathbb R^{d\times m}$, define the parameter-derivative update by

$$
\mathcal A_\lambda(z,v)(t)=\int_0^t\bigl(D_\lambda F(s,z(s),\lambda)+D_zF(s,z(s),\lambda)v(s)\bigr)\,ds,\qquad t\in J.
$$

The derivatives are represented by matrices in the standard bases. Integration is entrywise, with $\int_0^t=-\int_t^0$ when $t<0$.

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted preliminary version, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, §9.4, proof of Theorem 9.16, equation (9.55), p. 272.
