# A Dirac realization of the wave generator on the completed energy space

Let $A$ be a closed densely defined injective operator on a separable complex Hilbert space $X$, and put $H=A^*A$ and $Y=\overline{\operatorname{ran}A}$. Complete $D(A)$ for the norm $f\mapsto\|Af\|$, obtaining a Hilbert space $E$ with inclusion $j:D(A)\to E$. The isometry $jf\mapsto Af$ extends onto $Y$; denote it by $J$. On $E\oplus X$ the classical wave Hamiltonian $(jf,v)\mapsto(ijv,-iHf)$, initially for $f\in D(H)$ and $v\in D(A)$, has a self-adjoint closure $W$. Its full domain and action are

$$D(W)=\{(e,v):Je\in D(A^*),\ v\in D(A)\},\qquad W(e,v)=(ijv,-iA^*Je).$$

In fact $U(e,v)=(v,-iJe)$ is unitary onto $X\oplus Y$ and carries $W$ to $(v,y)\mapsto(A^*y,Av)$ on $D(A)\oplus(D(A^*)\cap Y)$. Thus $e^{-itW}$ gives a strongly continuous unitary wave evolution. It preserves $\|e\|_E^2+\|v\|^2$, which for displacement $f$ and velocity $v$ is $\|Af\|^2+\|v\|^2$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): the adjoint and product domains are part of the operators. In particular $D(H)$ consists of $f$ in $D(A)$ with $Af$ in $D(A^*)$.
- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md): both two-component spaces carry Hilbert sum norms, not maximum norms or tensor norms.
- [Closable operator and its closure](../../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): $W$ is the closure of the classical wave Hamiltonian.
- [Essentially self-adjoint operator and core](../../../symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md): the classical domain is a core for $W$.
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): $e^{-itW}$ is defined by spectral calculus.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)

## Expansion

A good expansion links:

- a page stating that for a closed densely defined $T:X\to Y$ the block operator $(v,y)\mapsto(T^*y,Tv)$ on $D(T)\oplus D(T^*)$ is self-adjoint in $X\oplus Y$;
- a page stating that $\operatorname{ran}T\cap D(T^*)$ is dense in $D(T^*)$ for the graph norm of $T^*$, when $\operatorname{ran}T$ is dense in $Y$;
- a page stating that unitary conjugation preserves self-adjointness.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=161), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Problem 5.3, (5.8)–(5.10), pp. 148–149, for the setting of the abstract wave equation, with the block operator (5.9) and the evolution (5.10), which the classical wave Hamiltonian follows. The main result is derived here.
