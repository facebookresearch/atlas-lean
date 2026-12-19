# An invertible group-ring operator with Fuglede–Kadison determinant below one, as a statement

This is the statement that there exist a finitely generated group $G$, $n\ge1$, and an $n\times n$ matrix $A$ over $\mathbb Z[G]$ whose scalar extension to $\mathbb Q[G]$ is a unit. Its bounded left-regular operator $T$ on $\ell^2(\{0,\ldots,n-1\}\times G)$ is invertible, with $(T\xi)_{i,h}=\sum_{j,g}A_{ij,g}\xi_{j,g^{-1}h}$. If $e_i$ is the unit vector at $(i,1)$, then

$$0<\exp\!\left(\frac12\operatorname{Re}\sum_i\langle e_i,\log(T^*T)e_i\rangle\right)<1.$$

The logarithm uses continuous functional calculus; the trace is not divided by $n$.

Elek and Szabó (2005) proved that "the Determinant Conjecture holds for sofic groups"; as recorded in the OpenAI preprint "A Counterexample to the Group-Ring Determinant Conjecture" (23 September 2026), the conjecture is Conjecture 13.2 of Lück's monograph on $L^2$-invariants. A counterexample has been claimed in an OpenAI preprint, "A Counterexample to the Group-Ring Determinant Conjecture" (23 September 2026).

## Depends on

- [Fuglede–Kadison determinant of a positive operator](fuglede-kadison-determinant-of-a-positive-operator.md)

## Proof depends on

- [A characteristic-two group algebra that is not directly finite](../../../../GroupTheory/group-rings/characteristic-two-direct-finiteness-counterexample.md)

## Expansion


The spectral definition of the Fuglede–Kadison determinant supplies the determinant convention for the positive operator $T^*T$, using the matrix trace without division by $n$. What remains is to construct the integral group-ring matrix, show that its scalar extension to $\mathbb Q[G]$ is a unit, and prove the displayed strict bound for its left-regular operator.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.GroupRingDeterminant.main` in the challenge file [lean/ComparatorChallenges/GroupRingDeterminant.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GroupRingDeterminant.lean#L45-L53), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GroupRingDeterminant.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- G. Elek and E. Szabó, *Hyperlinearity, essentially free actions and $L^2$-invariants. The sofic property*, Math. Ann. 332 (2005), 421–441, <https://doi.org/10.1007/s00208-005-0640-8>: abstract; read in [arXiv:math/0408400](https://arxiv.org/abs/math/0408400).
- OpenAI, *A Counterexample to the Group-Ring Determinant Conjecture* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-the-Group-Ring-Determinant-Conjecture-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
