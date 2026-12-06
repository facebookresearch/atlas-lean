# Long exact sequence of a pair in singular homology

Let $X$ be a topological space and $A \subseteq X$ a subspace, with inclusion $i\colon A \hookrightarrow X$. Singular homology here has integer coefficients and is zero in negative degrees. There is an exact sequence of singular homology groups

$$\cdots \to H_n(A) \xrightarrow{i_*} H_n(X) \xrightarrow{j_*} H_n(X, A) \xrightarrow{\delta} H_{n-1}(A) \xrightarrow{i_*} H_{n-1}(X) \to \cdots \to H_0(X, A) \to 0,$$

where $j_*$ is induced by the quotient chain map $C_\bullet(X) \to C_\bullet(X)/C_\bullet(A)$, and the connecting homomorphism $\delta$ sends the class of a relative cycle represented by $x \in C_n(X)$ to the class of $\partial x \in C_{n-1}(A)$.

## Proof sketch

The chain map induced by the inclusion is injective, and the quotient map is surjective with kernel $C_\bullet(A)$, so $0 \to C_\bullet(A) \to C_\bullet(X) \to C_\bullet(X)/C_\bullet(A) \to 0$ is a short exact sequence of chain complexes. The long exact homology sequence of a short exact sequence of chain complexes gives the stated exact sequence, its connecting homomorphism being described by the same diagram chase as stated. The sequence ends with $H_0(X, A) \to 0$ because all groups in negative degree vanish.

## Depends on

- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Integral singular homology](../hurewicz-theorem/integral-homology.md)
- [Exactness for pointed sets](../../../../CategoryTheory/examples-of-categories/pointed-sets/exact-sequence-of-pointed-sets.md)
- [Singular homology functor](../singular-homology-functor.md)

## Proof depends on

- [The short exact singular chain sequence of a pair](singular-chains-and-homology/singular-chain-pair-short-exact.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 2.16 and pair sequence, §2.1.

## Expansion

- Establish the short exact sequence $0\to C_\bullet(A)\to C_\bullet(X)\to C_\bullet(X,A)\to0$ as a sequence of chain complexes, including injectivity and degreewise quotient surjectivity.
- Identify its general long exact homology sequence with the exact sequence of groups in the statement: verify the inclusion map, quotient map, connecting representative $[x]\mapsto[\partial x]$, and the degree-zero termination.
