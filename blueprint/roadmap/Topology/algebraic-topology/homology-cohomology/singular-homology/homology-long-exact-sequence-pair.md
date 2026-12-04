# Long exact sequence of a pair in singular homology

Let $X$ be a topological space and $A \subseteq X$ a subspace, with inclusion $i\colon A \hookrightarrow X$. Singular homology here has integer coefficients and is zero in negative degrees. There is an exact sequence of singular homology groups

$$\cdots \to H_n(A) \xrightarrow{i_*} H_n(X) \xrightarrow{j_*} H_n(X, A) \xrightarrow{\delta} H_{n-1}(A) \xrightarrow{i_*} H_{n-1}(X) \to \cdots \to H_0(X, A) \to 0,$$

where $j_*$ is induced by the quotient chain map $C_\bullet(X) \to C_\bullet(X)/C_\bullet(A)$, and the connecting homomorphism $\delta$ sends the class of a relative cycle represented by $x \in C_n(X)$ to the class of $\partial x \in C_{n-1}(A)$.

## Proof sketch

The chain map induced by the inclusion is injective, and the quotient map is surjective with kernel $C_\bullet(A)$, so $0 \to C_\bullet(A) \to C_\bullet(X) \to C_\bullet(X)/C_\bullet(A) \to 0$ is a short exact sequence of chain complexes. The long exact homology sequence of a short exact sequence of chain complexes gives the stated exact sequence, its connecting homomorphism being described by the same diagram chase as stated. The sequence ends with $H_0(X, A) \to 0$ because all groups in negative degree vanish.

The native short exact pair family is identified degreewise with the integral simplex-sum and quotient model. A quotient cycle lifts to an ambient chain, and its boundary has a unique subspace preimage. The lifting and representative-independence clauses make its class well-defined; the native lifting formula fixes the positive sign, including the connecting map into degree-zero homology.

The full sequence is encoded by a nonnegative complex with relative, ambient and subspace homology in indices3n,3n+1 and3n+2. The three zero-composite equations and reverse exactness chases give the interior group image/kernel equalities. The endpoint follows by lifting every degree-zero quotient class to a degree-zero ambient cycle. Pair maps preserve these constructions, and the native empty-pair isomorphism supplies the reduction when the second space is PEmpty or a canonically isomorphic literal empty subtype.

## Depends on

- [The natural full relative homology sequence comparison](relative-boundary-and-sequence-comparisons/native-full-relative-homology-sequence-comparison.md)
- [The complex encoding the full relative homology sequence](relative-boundary-and-sequence-comparisons/full-relative-sequence-complex.md)
- [Concrete exactness as element lifting](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-in-concrete-abelian-categories/exactness-and-element-lifting/abelian-exactness-element-criterion.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Integral singular homology](../hurewicz-theorem/integral-homology.md)
- [Exactness for pointed sets](../../../../CategoryTheory/examples-of-categories/pointed-sets/exact-sequence-of-pointed-sets.md)
- [Singular homology functor](../singular-homology-functor.md)

## Proof depends on

- [The integral native pair family as a degreewise short exact sequence](relative-boundary-and-sequence-comparisons/integral-pair-short-exact-model.md)
- [The native relative boundary has the positive class formula](relative-boundary-and-sequence-comparisons/native-relative-boundary-positive-class-formula.md)
- [The exact degree-zero tail of a singular pair](relative-boundary-and-sequence-comparisons/integral-relative-degree-zero-exact-tail.md)
- [The short exact singular chain sequence of a pair](singular-chains-and-homology/singular-chain-pair-short-exact.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 2.16 and pair sequence, §2.1.
