# Entire dependence of the principal matrix on the spectral parameter

For a regular Sturm–Liouville equation on $(a,b)$, fix $x_0,x\in(a,b)$. Write $P(z;x,x_0)$ for the principal matrix that carries the state $(y(x_0),p(x_0)y'(x_0))$ to $(y(x),p(x)y'(x))$ for the solution at parameter $z$. Its value at $x=x_0$ is the identity matrix. Each of the four entries of $P(z;x,x_0)$ is an entire function of $z$.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md)
- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Entire functions](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)

## Proof depends on

- [Picard iterates converge](../../../existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)
- [Step estimate for Picard iterates](../../../existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-step-estimate.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Expansion

- Prove that for every [compact set](../../../../../Topology/compactness/compact-subsets/compact-subset.md) $K\subset\mathbb C$ the right-hand side of the first-order system (5.44) is Lipschitz in the state $(y,w)$, uniformly for $x\in[a,b]$, with a Lipschitz constant independent of $z\in K$ (stated without proof in Teschl, 2013 online version, §5.3, proof of Lemma 5.7, p. 153).
- Prove that for initial data at $x_0$ that do not depend on $z$, each Picard iterate of (5.44) is, for every fixed $x$, a polynomial in $z$ (stated without proof in Teschl, 2013 online version, §5.3, proof of Lemma 5.7, p. 153).
- Prove that for initial data at $x_0$ that do not depend on $z$, the [Picard iterates](../../../existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md) of (5.44) converge, for every fixed $x$ near $x_0$, uniformly for $z$ in each compact subset of $\mathbb C$ (Teschl, 2013 online version, §5.3, proof of Lemma 5.7, p. 153).
- Prove that a locally uniform limit on $\mathbb C$ of entire functions with values in $\mathbb C^2$ is entire ([Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)).
- Prove that if every solution of (5.44) with initial data at $x_0$ independent of $z$ is entire in $z$ for each $x$ in a neighbourhood of $x_0$, then $P(z;x,x_0)$ is [entire](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md) in $z$ for every $x,x_0\in(a,b)$ (stated without proof in Teschl, 2013 online version, §5.3, proof of Lemma 5.7, p. 153).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.3, (5.43)–(5.46) and Lemma 5.7, p. 153.
- Read in the 2013 online version of Teschl's book, the author's preliminary version made available with the permission of the AMS (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
