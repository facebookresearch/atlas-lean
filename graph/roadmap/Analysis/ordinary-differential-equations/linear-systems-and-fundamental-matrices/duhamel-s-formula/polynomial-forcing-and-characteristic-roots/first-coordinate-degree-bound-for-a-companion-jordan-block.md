# First-coordinate degree bound for a companion Jordan block

**Lemma (Teschl, §3.2, (3.42), p. 70; §3.3, proof of Theorem 3.7, p. 75).** Let $n\ge 1$ be an integer and let $c_0,\ldots,c_{n-1}\in\mathbb C$. Define the companion matrix $A$ by $(Av)_i=v_{i+1}$ for $1\le i<n$ and $(Av)_n=-\sum_{j=0}^{n-1}c_jv_{j+1}$ for $v\in\mathbb C^n$. Fix a Jordan basis for $A$ and one block of size $1\le b\le n$ with eigenvalue $\alpha\in\mathbb C$. If $y:\mathbb R\to\mathbb C^n$ solves $y'=Ay$ and the Jordan coordinates of $y(0)$ vanish outside that block, then its first coordinate in the original companion coordinates is

$$y_1(t)=e^{\alpha t}\sum_{k=0}^{b-1}u_kt^k\qquad(t\in\mathbb R)$$

for some constants $u_0,\ldots,u_{b-1}\in\mathbb C$.

**Proof.** The function $t\mapsto\exp(tA)y(0)$ solves the system with initial value $y(0)$, so uniqueness gives $y(t)=\exp(tA)y(0)$. In the chosen basis this exponential is block diagonal. Write the chosen block as $J=\alpha I+N$, where $I$ is the identity on $\mathbb C^b$ and $N^b=0$. Since $\alpha I$ commutes with $N$, the nilpotent exponential formula gives

$$\exp(tJ)=e^{\alpha t}\sum_{k=0}^{b-1}\frac{t^k}{k!}N^k.$$

Let $w\in\mathbb C^b$ be the initial coordinates in that block, and let $B:\mathbb C^b\to\mathbb C^n$ send block coordinates to the original coordinates by setting all other Jordan coordinates to zero and changing basis back. Then $y(t)=B\exp(tJ)w$. Taking the first coordinate gives the claimed formula with $u_k=(BN^kw)_1/k!$.

## Depends on

- [Jordan normal form](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)

## Proof depends on

- [Exponential of a nilpotent matrix](../../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-exp-eq-sum-of-is-nilpotent.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../exists-unique-has-deriv-at-eq-continuous.md): complex coordinates can be treated as pairs of real coordinates.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.2, (3.30), p. 66, and (3.42), p. 70; §3.3, (3.51), p. 74, and the first-coordinate projection in the proof of Theorem 3.7, p. 75.
