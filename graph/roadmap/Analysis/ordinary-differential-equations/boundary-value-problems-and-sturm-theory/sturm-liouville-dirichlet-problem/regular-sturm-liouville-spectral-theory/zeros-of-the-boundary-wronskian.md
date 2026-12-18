# Eigenvalues as zeros of the boundary Wronskian

Let $W$ be the boundary Wronskian for a regular Sturm–Liouville operator $L$ with separated boundary conditions. The map $z\mapsto W(z)$ is entire on $\mathbb C$. For every $z\in\mathbb C$,

$$
W(z)=0\quad\Longleftrightarrow\quad Lu=zu\text{ for some nonzero }u\in D(L).
$$

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)
- [Entire functions](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md)

## Proof depends on

- [Entire dependence of the principal matrix on the spectral parameter](entire-principal-matrix.md)
- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) — uniqueness for proportional initial states

## Expansion

Attach the equivalence between vanishing of the modified Wronskian and dependence of two solutions, and parameter analyticity for the endpoint-normalized solutions used in Lemma 5.9 (Teschl, §§5.3–5.4, pp. 153–154, 158).

- Prove that for every fixed $x\in[a,b]$ the endpoint-normalized solutions $u_a(z,x)$ and $u_b(z,x)$ and their quasi-derivatives $p(x)\partial_xu_a(z,x)$ and $p(x)\partial_xu_b(z,x)$ are [entire functions](../../../../complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md) of $z$ (stated without proof in Teschl, 2013 online version, §5.4, proof of Lemma 5.9, p. 158).
- Prove that for two solutions $u,v$ of the equation at the same $z$, the modified Wronskian $u(x)p(x)v'(x)-p(x)u'(x)v(x)$ does not depend on $x$ (Teschl, 2013 online version, §5.3, (5.47), p. 154).
- Prove that if $W(z)=0$, then $u_b(z,\cdot)=c\,u_a(z,\cdot)$ for some constant $c$ (stated without proof in Teschl, 2013 online version, §5.4, proof of Lemma 5.9, p. 158).
- Prove that if $W(z)=0$, then $u_b(z,\cdot)$ is a nonzero element of $D(L)$ with $Lu_b(z,\cdot)=z\,u_b(z,\cdot)$ (Teschl, 2013 online version, §5.4, proof of Lemma 5.9, p. 158).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.4, (5.61)–(5.62) and Lemma 5.9, pp. 157–158.
- Read in the 2013 online version of Teschl's book, the author's preliminary version made available with the permission of the AMS (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
