# Testing commutation of spectral measures on the same Borel set

Let $A,B$ be self-adjoint operators on a separable complex Hilbert space, with spectral measures $P,Q$: the projection-valued measures with $A=\int\lambda\,dP_\lambda$ and $B=\int\lambda\,dQ_\lambda$. They need not be bounded. Then the following conditions are equivalent:

1. $P(E)Q(E)=Q(E)P(E)$ for every Borel set $E\subseteq\mathbb R$.
2. $P(E)Q(F)=Q(F)P(E)$ for **every pair** of Borel sets $E,F$.
3. $f(A)g(B)=g(B)f(A)$ for all bounded complex Borel functions $f,g$ (strong commutation of $A,B$).

In this case each $Q(F)$ and its complement preserve $D(A)$ and commute with $A$ there, so its range reduces $A$. The symmetric assertion holds for $P(E)$ and $B$. No product of two unbounded operators is needed for the test.

## Depends on

- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): the values are orthogonal projections, additive on disjoint sets and multiplicative under intersection.
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the spectral integral agrees with the projection on an indicator. For unbounded real functions its maximal domain is given by square integrability against the vector spectral measure.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md), for possibly unbounded self-adjoint operators and their domains.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), for the spectral measures of $A,B$ and the bounded Borel calculus $f(A)$, $g(B)$.
- [Reducing subspace of a partially defined operator](../spectrum-of-self-adjoint-operators/reducing-subspace-of-a-partially-defined-operator.md), for the reducing conclusion.

## Proof depends on

- [Commutator of commuting operators vanishes](../../bounded-operators/robertson-schr-dinger-uncertainty-relation/commutator-eq-zero-of-commute.md): write $[S,T]=ST-TS$. For disjoint $E,F$, expand the same-set equality at $E\cup F$ and subtract those at $E$ and $F$. This gives $D=[P(E),Q(F)]=-[P(F),Q(E)]$. The first expression commutes with $R=P(F)$: $P(E)$ commutes with $R$ by disjointness, and $Q(F)$ by hypothesis. But any commutator with $R$ has both diagonal blocks zero since $R^2=R$: $RDR=(I-R)D(I-R)=0$ by the second expression. Because $D$ commutes with $R$, its off-diagonal blocks vanish too. Thus $D=0$. For arbitrary $E,F$, expand the two projections using $E\setminus F$, $F\setminus E$ and $E\cap F$. Every pair of these pieces is either equal or disjoint, settling all terms.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in a multiplication representation, a uniform scalar approximation has operator norm error at most its uniform error. Approximate each bounded Borel function uniformly by finite-valued Borel functions. The pairwise projection test commutes all finite sums and hence their norm limits; the converse follows by taking indicators. To check domains, fix $R=Q(F)$ and $x\in D(A)$. On any Borel set $E$, $\|P(E)Rx\|=\|RP(E)x\|\le\|P(E)x\|$. Thus the scalar measure for $Rx$ is dominated by that for $x$, and its second moment is finite. The bounded truncations of the identity function commute with $R$ and converge on $x$ and $Rx$ to $Ax$ and $ARx$, so $ARx=RAx$. Apply the same argument to $I-R$ and then interchange $A,B$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), AMS Graduate Studies in Mathematics 157 (2014), §4.2. The same-set criterion and reducing-subspace conclusion are posed as an exercise in Problem 4.4, printed p. 138. For the bounded Borel calculus formulation see (4.26)–(4.28), pp. 137–138, and for reduction see Corollary 4.6, p. 137. The disjoint-set commutator argument supplies the passage to independently chosen sets.
