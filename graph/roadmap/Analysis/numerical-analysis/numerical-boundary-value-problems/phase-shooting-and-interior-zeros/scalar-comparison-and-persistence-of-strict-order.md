# Scalar comparison and persistence of strict order

Let $D\subseteq\mathbb R^2$ and let $f:D\to\mathbb R$ be [locally Lipschitz continuous in its second argument uniformly in its first argument](uniform-local-lipschitz-condition.md). Let $t_0<T$ and let $x,y:[t_0,T)\to\mathbb R$ be differentiable functions with $(t,x(t)),(t,y(t))\in D$ for every $t\in[t_0,T)$. Suppose that

$$
x(t_0)\leq y(t_0)
$$

and

$$
x'(t)-f(t,x(t))\leq y'(t)-f(t,y(t))
\qquad\text{for every }t\in[t_0,T).
$$

Then $x(t)\leq y(t)$ for every $t\in[t_0,T)$. Moreover, if $x(s)<y(s)$ for some $s\in[t_0,T)$, then $x(t)<y(t)$ for every $t\in(s,T)$.

## Depends on

- [Local Lipschitz continuity uniformly in the first argument](uniform-local-lipschitz-condition.md)

## Proof depends on

- [Local Lipschitz continuity uniformly in the first argument](uniform-local-lipschitz-condition.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md)

## Sources

Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, 2012: §1.5, Theorem 1.3, (1.70), and its proof, p. 27.
