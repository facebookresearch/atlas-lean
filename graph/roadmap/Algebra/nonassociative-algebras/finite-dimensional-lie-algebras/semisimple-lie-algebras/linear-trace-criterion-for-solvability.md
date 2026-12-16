# Trace criterion for solvability of a Lie algebra of endomorphisms

Let $k$ be a [field](../../../rings-and-fields/field.md) of [characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) $0$, let $V$ be a [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) vector space over $k$, and let $\mathfrak{gl}(V)$ be the [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md) of $k$-linear endomorphisms of $V$ with bracket $[x,y]=x\circ y-y\circ x$. Let $L$ be a [Lie subalgebra](../solvable-and-nilpotent-lie-algebras/lie-subalgebra.md) of $\mathfrak{gl}(V)$, and let $[L,L]$ be the subspace spanned by the brackets $[x,y]$ with $x,y\in L$. Then $L$ is [solvable](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md) if and only if $\operatorname{tr}_V(x\circ y)=0$ for every $x\in[L,L]$ and every $y\in L$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Lie subalgebra](../solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [Solvable Lie algebra](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md)

## Proof depends on

- [Engel's theorem: nilpotent operators are simultaneously strictly upper triangular](../solvable-and-nilpotent-lie-algebras/engel-strictly-upper-triangular.md)
- [An extension of a solvable Lie algebra by a solvable ideal is solvable](../solvable-and-nilpotent-lie-algebras/solvable-extension.md)

## Expansion

- Prove that if $M_1\subseteq M_2$ are subspaces of $\mathfrak{gl}(V)$, $A=\{x\in\mathfrak{gl}(V): [x,M_2]\subseteq M_1\}$, and $z\in A$ satisfies $\operatorname{tr}_V(z\circ y)=0$ for every $y\in A$, then $z$ is nilpotent (Elduque, 2025, Chapter 2, Lemma 1.10, p. 21).
- Prove that $\operatorname{tr}_V([u,v]\circ y)=\operatorname{tr}_V(v\circ[y,u])$ for all $u,v,y\in\mathfrak{gl}(V)$ (Elduque, 2025, Chapter 2, proof of Proposition 1.11, p. 21).
- Prove that if a finite-dimensional solvable Lie algebra $L$ over a field of characteristic $0$ acts on a finite-dimensional vector space $W$ with no invariant subspaces other than $0$ and $W$, then every element of $[L,L]$ acts on $W$ as zero (Elduque, 2025, Chapter 2, proof of Proposition 1.11, p. 21).
- Prove that if $V=V_0\supseteq V_1\supseteq\cdots\supseteq V_m=0$ is a chain of subspaces and $x,y\in\mathfrak{gl}(V)$ satisfy $x(V_i)\subseteq V_{i+1}$ and $y(V_i)\subseteq V_i$ for every $i$, then $\operatorname{tr}_V(x\circ y)=0$ (used without proof in Elduque, 2025, Chapter 2, proof of Proposition 1.11, p. 21).

## Sources

- A. Elduque, [*Lie algebras: Course Notes*](https://personal.unizar.es/elduque/files/LAElduque.pdf) (PDF dated 31 July 2025, SHA-256: `6abcedfc3709a39ac6488427e4ce41835fa9d92137bfab66e66d86bda7b1bac1`), Chapter 2, §1, Proposition 1.11 and its proof, p. 21, with the finite-dimensional convention of p. 17.
