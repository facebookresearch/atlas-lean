# Domain intertwining test for resolvent commutation

A bounded operator $B$ commutes in the resolvent sense with a self-adjoint $A$ if and only if $B D(A)\subseteq D(A)$ and $ABu=BAu$ for every $u\in D(A)$. In graph notation this is $BA\subseteq AB$: the left-hand side has domain $D(A)$, and the domain of the right-hand side consists of the $u\in H$ with $Bu\in D(A)$. Equality of the two composition domains is not required.

## Depends on

- [Commutation with a conjugate resolvent pair](commutation-with-a-conjugate-resolvent-pair.md)

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): if $u=R_A(z)y$, commutation gives $Bu=R_A(z)By$ and hence $(A-zI)Bu=B(A-zI)u$. Conversely apply the domain identity to $R_A(w)y$ for each $w\in\rho(A)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=148), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.2, Lemma 4.5, (4.22)–(4.23) and its proof, p. 136.
