# What the weak adjoint test proves about a proposed resolvent

Let $A$ be a densely defined closed operator on a nonzero separable complex Hilbert space $H$. Fix $z\in\mathbb C$, write $T=A-zI$, and let $C$ be a core for $T^*$: a linear subspace of $D(T^*)$ that is dense in $D(T^*)$ for the graph norm $v\mapsto(\|v\|^2+\|T^*v\|^2)^{1/2}$. A bounded operator $R:H\to H$ satisfies

$$
\langle T^*v,Ry\rangle=\langle v,y\rangle\qquad(v\in C,\ y\in H)
$$

if and only if $R(H)\subseteq D(T)$ and $TR=I$. Thus a passing $R$ is the resolvent $(A-zI)^{-1}$ if and only if $\ker T=\{0\}$.

Put $m=\inf\{\|T^*v\|:v\in D(T^*),\ \|v\|=1\}$. A bounded operator passing the test exists exactly when $m>0$. In that case there is a unique right inverse $S$ taking values in $(\ker T)^\perp$. It selects the minimum-norm solution of $Tx=y$ for each $y$ and has the smallest possible operator norm, namely $1/m$. All other bounded right inverses have the form $S+K$ with $K$ bounded and $K(H)\subseteq\ker T$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): inner products are linear in their second argument; closed operators and adjoints.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): the graph norm.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set and the resolvent.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md)
- [Kernel of the adjoint of a densely defined operator](../../symmetric-and-closed-unbounded-operators/kernel-of-the-adjoint.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Expansion

- Extension of the test from a graph-norm core $C$ to all of $D(T^*)$.
- A bounded $R$ satisfies $R(H)\subseteq D(T)$ and $TR=I$ exactly when $R^\dagger T^*v=v$ for every $v\in D(T^*)$.
- Extension of a bounded linear map from a subspace to its closure with the same bound.
- The solutions of $Tx=y$ form a coset of $\ker T$, whose element orthogonal to $\ker T$ has least norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), AMS Graduate Studies in Mathematics 157 (2014), §6.5, Problem 6.17, printed p. 179, for the adjoint-pairing test of a proposed resolvent that the page studies; the proof of Lemma 6.30, p. 178, uses that test. The main result is derived here.
