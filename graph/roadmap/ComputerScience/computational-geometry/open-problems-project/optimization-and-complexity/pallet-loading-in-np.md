# Pallet loading in NP

**Question (TOPP 55).** Is [the pallet loading problem](the-pallet-loading-problem.md), with its binary encoding, in [NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)? That is, are there a polynomial $p$ and a polynomial-time computable check $R$ such that an encoded instance $x$ is a yes-instance exactly when some certificate $w$ of length at most $p(|x|)$ satisfies $R(x, w)$, where $|x|$ is the encoded input length?

A certificate that lists the position and orientation of each of the $n$ rectangles has length at least $n$, which need not be bounded by a polynomial in $|x|$; the question asks for certificates whose length is measured against $|x|$.

## Depends on

- [The pallet loading problem](the-pallet-loading-problem.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. "This problem is not even known to be in NP, because of the compact input description, and the possibly complicated structure of a packing, if there is one" (Statement). Of earlier claims: one paper "claims the problem to be NP-hard"; another "claims the problem to be in NP; but both claims are erroneous. The precise nature of the difficulty is stated in" Nelißen's report (Appearances).

## Sources

- [The Open Problems Project, problem 55](https://topp.openproblem.net/p55), source file `Problems/P.000055` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement and Appearances.
