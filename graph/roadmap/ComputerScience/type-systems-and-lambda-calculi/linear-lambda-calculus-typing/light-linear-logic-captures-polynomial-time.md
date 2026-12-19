# Girard: light linear logic captures polynomial time

Restricting the exponential rules of linear logic to a light form bounds the cost of cut elimination: normalization becomes polynomial at each fixed depth, and exactly the polynomial-time functions are representable.

**Theorem (Girard, 1998).** Let light linear logic be the fragment of linear logic in which the exponential $!$ has no dereliction or digging rules and a second modality $\S$ is added with the light rules controlling the number of premises of a box. Then: (i) for every fixed depth $d$ there is a polynomial $p_d$ such that cut elimination of any proof net of depth at most $d$ and size $n$ terminates within $p_d(n)$ steps, so normalization is polynomial time at fixed depth; and (ii) the functions from binary strings to binary strings representable by proofs of the type of binary strings are exactly the functions computable in polynomial time. Hence light linear logic is an intrinsic logical characterization of polynomial time, without external resource bounds.

## Expansion

A formalization needs the proof nets of light linear logic with their depth stratification, the cut elimination rules, and the round-by-round normalization procedure that eliminates all cuts at a given depth before descending. The complexity bound follows from showing that eliminating depth-$i$ cuts increases the size of the next level by at most a polynomial factor, which uses the absence of dereliction and digging.

The representability statement requires encoding polynomial-time Turing machines as proofs, and conversely extracting a polynomial-time algorithm from a proof by running the normalization procedure.

Key unstated prerequisites needed before this node is ready for formalization:

- Light linear logic proof nets with the two modalities and the depth measure.
- The level-by-level normalization procedure and the polynomial bound on size growth per level.
- Encodings of binary strings and of polynomial-time machines as light proofs, with the extraction in the other direction.

## Depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)

## Proof depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)
- [Girard's translation](../../../Logic/proof-theory/girard-s-translation-into-linear-logic/translate.md)
- [Typing](typing.md)

## Sources

- J.-Y. Girard, Light linear logic, Information and Computation 143(2) (1998), 175–204, [https://doi.org/10.1006/inco.1998.2700](https://doi.org/10.1006/inco.1998.2700) (main theorems).
