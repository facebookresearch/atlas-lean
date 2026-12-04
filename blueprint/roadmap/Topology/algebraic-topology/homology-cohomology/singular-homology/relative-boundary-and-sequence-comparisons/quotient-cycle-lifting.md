# Lifting a quotient cycle and its boundary

Let $0\to A\xrightarrow iB\xrightarrow pQ\to0$ be a degreewise short exact sequence of nonnegative complexes of abelian groups, with chain maps $i,p$. For $n\geq1$ and $z\in Z_n(Q)$, there are $b\in B_n$ and $a\in A_{n-1}$ with $p(b)=z$ and $i(a)=db$. For each chosen $b$, the element $a$ is unique.

## Proof sketch

Surjectivity of p in degree n supplies b. Then p(db)=d(p b)=dz=0, so exactness in degree n−1 supplies a. Injectivity of i in that degree proves uniqueness.

## Depends on

- [Short exact sequences of chain complexes](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/short-exact-sequence-chain-complexes.md)
- [Homology of a chain complex](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/homology-group-chain-complex.md)

## Proof depends on

- [Concrete exactness as element lifting](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-in-concrete-abelian-categories/exactness-and-element-lifting/abelian-exactness-element-criterion.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
