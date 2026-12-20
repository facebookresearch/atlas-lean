# Hermitian pairs from joint random expectations

Let $A,B$ be an ordered pair of Hermitian matrices of known size $d$ over $\mathbb C$. Draw **one** uniformly distributed complex unit vector $v$ and record $(X,Y)=(v^*Av,v^*Bv)$, without the vector label. The datum is their exact joint probability law, not just two marginal laws and not two expectations taken in independent states. The equivalence of pairs is simultaneous conjugation by a unitary; interchanging the two measurements or conjugating by an antiunitary is not included.

The following three data determine one another within this model: the joint law, its mixed moments $\mathbb E[X^iY^j]$ for $i+j\le d$, and the homogeneous characteristic pencil

$$P(z,s,t)=\det(zI-sA-tB).$$

In size two they determine a single equivalence class.

**Size three.** Suppose some real combination $sA+tB$ has three distinct eigenvalues. After a known invertible real change of the two measurements (which preserves simultaneous unitary equivalence), take $A=\operatorname{diag}(a_1,a_2,a_3)$ with $a_1<a_2<a_3$. Write $b_i=B_{ii}$, $q_1=|B_{23}|^2$, $q_2=|B_{31}|^2$, $q_3=|B_{12}|^2$, $Z=B_{12}B_{23}B_{31}$, and $P(z,1,t)=p_0(z)+tp_1(z)+t^2p_2(z)+t^3p_3$; below $\{i,j,k\}=\{1,2,3\}$. Then $b_i=-p_1(a_i)/\prod_{j\ne i}(a_i-a_j)$, and up to simultaneous unitary conjugation the pairs with the given record are exactly those whose triple $q=(q_1,q_2,q_3)$ and product $Z$ satisfy

- the polynomial identity $\sum_i(z-a_i)q_i=\sum_i(z-a_i)b_jb_k-p_2(z)$, which puts $q$ on an affine line;
- $q_i\ge0$ for each $i$, and $L(q)^2\le q_1q_2q_3$ with $L(q)=\tfrac12\big(-p_3-b_1b_2b_3+\sum_i b_iq_i\big)$;
- $Z=L(q)\pm i\sqrt{q_1q_2q_3-L(q)^2}$.

Distinct triples give inequivalent pairs. A triple with $L(q)^2<q_1q_2q_3$ gives exactly two classes, distinguished by the sign of $\operatorname{Im}Z$; a triple with $L(q)^2=q_1q_2q_3$ gives exactly one. If instead every real combination $sA+tB$ has a repeated eigenvalue, the record determines the pair up to equivalence.

**One record, a continuum of classes.** For $0\le x\le1/2$ let $A=\operatorname{diag}(-1,0,1)$ and let $B$ have zero diagonal, $B_{12}=B_{23}=\sqrt x$ and $B_{31}=i\sqrt{1-2x}$. All these pairs have the same joint law and are pairwise inequivalent; the pair is reducible for $x=0$ and irreducible for $0<x\le1/2$.

## Depends on

- [Characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): the pencil $\det(zI-sA-tB)$ is the characteristic polynomial of $sA+tB$.
- [Unitary elements and unitary conjugation](../../../../Algebra/star-structures/unitary-elements-and-unitary-conjugation/README.md): unitary matrices, by which the pairs are conjugated.

## Proof depends on

- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): diagonalizing a Hermitian member of the pencil.
- [The Cramér–Wold device for laws](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/map-eq-of-forall-map-inner.md): equal laws of every combination $sX+tY$ give equal joint laws.

## Expansion

A good expansion links:

- a page for the uniform probability measure on the unit sphere of $\mathbb C^d$, invariant under unitary maps;
- the moments of $v^*Cv$ for uniform $v$ and Hermitian $C$, as multiples of the complete homogeneous symmetric polynomials of the eigenvalues of $C$;
- the relations between the elementary and the complete homogeneous symmetric polynomials;
- the expansion of $\det(zI-A-tB)$ for $3\times3$ matrices with $A$ diagonal;
- the unitaries commuting with a diagonal matrix with distinct entries, and the phase normal form of a Hermitian matrix under them;
- a $3\times3$ Hermitian matrix with a repeated eigenvalue as a scalar plus a real multiple of a rank-one projection.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5), printed p. 64, for unit-state expectation; §2.2, (2.16)–(2.18), printed p. 67, for the quadratic form, its labeled polarization identity, and symmetry.

The main result is derived here.
