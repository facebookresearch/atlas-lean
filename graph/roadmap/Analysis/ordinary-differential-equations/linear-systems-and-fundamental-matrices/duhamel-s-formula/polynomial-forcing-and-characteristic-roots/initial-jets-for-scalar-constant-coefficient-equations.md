# Initial jets for scalar constant-coefficient equations

**Lemma (Teschl, §3.3, (3.49)–(3.51), p. 74).** For an integer $n\ge 1$ and coefficients $c_0,\ldots,c_{n-1}\in\mathbb C$, let $P(z)=z^n+\sum_{j=0}^{n-1}c_jz^j$ and let $D$ denote differentiation in the real variable $t$. Define the companion matrix $A$ by $(Av)_i=v_{i+1}$ for $1\le i<n$ and $(Av)_n=-\sum_{j=0}^{n-1}c_jv_{j+1}$ for $v\in\mathbb C^n$. First-coordinate projection is a complex-linear isomorphism from the $C^1$ solutions $y:\mathbb R\to\mathbb C^n$ of $y'=Ay$ onto the $C^n$ solutions $x:\mathbb R\to\mathbb C$ of $P(D)x=0$, with inverse $x\mapsto(x,Dx,\ldots,D^{n-1}x)$. In particular the initial-jet map

$$x\longmapsto \bigl(x(0),(Dx)(0),\ldots,(D^{n-1}x)(0)\bigr)$$

is a complex-linear isomorphism onto $\mathbb C^n$, so the scalar solution space has complex dimension $n$.

**Proof.** If $y'=Ay$, set $x=y_1$. The first $n-1$ rows give $y_i'=y_{i+1}$ for $1\le i<n$. Iterating gives $D^jx=y_{j+1}$ for $0\le j<n$, and since $y_n$ is continuously differentiable, $x$ is $C^n$. The last row then gives $D^nx=-\sum_{j=0}^{n-1}c_jD^jx$. Conversely, if $x$ solves this scalar equation, its vector of derivatives through order $n-1$ satisfies the first $n-1$ rows by differentiation and the last row by the equation. These two constructions are linear and inverse to each other. Existence and uniqueness on $\mathbb R$ for the companion system give exactly one solution for each $y(0)\in\mathbb C^n$. Under the isomorphism, $y(0)$ is the initial jet of $x$, proving the dimension assertion.

## Depends on

- [Scalar linear ordinary differential equation](../scalar-linear-ordinary-differential-equation.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../exists-unique-has-deriv-at-eq-continuous.md): complex coordinates can be treated as pairs of real coordinates.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.2, (3.30), p. 66; §3.3, the scalar equation, initial data, and companion system in (3.49)–(3.51), p. 74.
