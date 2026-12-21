# Distance to a fixed point from one displacement

Let $(X,d)$ be a metric space and let $f:X\to X$ be contracting with constant $0\le K<1$, that is, $d(f(x),f(y))\le Kd(x,y)$ for all $x,y$. If $f(y)=y$, then every $x\in X$ satisfies

$$d(x,y)\le\frac{d(x,f(x))}{1-K}.$$

No completeness assumption or separately chosen fixed-point construction is needed.

## Sources

- Mathlib, [`ContractingWith.dist_le_of_fixedPoint`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Contracting.lean#L256 "ContractingWith.dist_le_of_fixedPoint"), for the metric-space statement.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, proof of Theorem 9.11, pp. 268–269, uses the special case comparing two parameter values on a closed Banach subset.
