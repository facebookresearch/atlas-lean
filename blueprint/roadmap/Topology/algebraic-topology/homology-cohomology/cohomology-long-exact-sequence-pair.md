# The cohomology long exact sequence of a pair

For a subspace $A\subset X$ and an abelian group $G$, there is a natural
long exact sequence

$$
\cdots\longrightarrow H^n(X,A;G)\xrightarrow{j^*}H^n(X;G)
\xrightarrow{i^*} H^n(A;G)\xrightarrow{\delta}H^{n+1}(X,A;G)
\longrightarrow\cdots,
$$

starting with $0\longrightarrow H^0(X,A;G)$. The map $j^*$ is induced by
including relative cochains, and $i^*$ by restricting cochains to $A$. To compute $\delta$ on an $n$-cocycle of $A$, extend
it to a cochain of $X$, then take the class of its coboundary in
$H^{n+1}(X,A;G)$.

## Depends on

- [Relative singular cohomology](relative-cohomology.md): the relative cochains are precisely the kernel of restriction to $A$.
- [Singular cohomology with coefficients](../singular-cohomology-coefficients.md): both absolute cohomology terms are formed with the same coefficient group $G$.
- [Exactness of sequences of groups](../../../Algebra/modules/exact-sequence-groups.md): images and kernels agree at successive terms.

## Proof depends on

- [The long exact homology sequence of a short exact sequence of complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md): restricting cochains to $A$ is surjective in each degree by extension by zero, and the connecting map of the resulting short exact sequence of cochain complexes increases degree.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.1, “Relative Groups and the Long Exact Sequence of a Pair.”
