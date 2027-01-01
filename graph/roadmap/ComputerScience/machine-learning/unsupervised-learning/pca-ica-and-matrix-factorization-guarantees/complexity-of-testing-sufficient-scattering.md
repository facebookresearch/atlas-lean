# Complexity of testing sufficient scattering

Check whether recognizing sufficiently scattered nonnegative rational matrices is
NP-complete under polynomial-time many-one reductions. The language to classify requires
**both** parts of the condition, not just containment of the second-order cone.

For the decision problem, use bit strings encoding $s\ge 1$, $r\ge 2$, then $sr$ pairs of
natural numbers $(a,b)$ in row order, with $b>0$ and entry $a/b$. Use the prefix-free
natural number code below for every number. Reject malformed strings, including trailing
bits. Accept a valid string exactly when its $s\times r$ matrix is sufficiently scattered.
Both dimensions are part of the input.

## Expansion

- Check which direction of containment a hardness reduction treats and whether it preserves the boundary condition for these row cones.
- Verify a total polynomial-time many-one reduction on the stated encoding before assigning hardness.
- Keep this restricted language separate from maximizing a convex function over a general polytope. Hardness of that general problem, which Gillis and Luce cite for the norm test, does not decide this language: a reduction has to produce instances whose polytope comes from the row cone of a nonnegative matrix in the way the norm test uses it.
- For a completeness result, verify membership for the same language, distinguishing certificates for yes-instances from those for no-instances.

## Depends on

- [The sufficiently scattered condition for a nonnegative matrix](sufficiently-scattered-matrix.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Prefix-free code of a natural number](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/encode-nat-prefix.md)
- [Polynomial-time computability under given encodings](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [NP-hardness](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)
- [NP membership and NP-hardness give NP-completeness](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/canonical-machine-complexity/mk.md)

## Proof depends on

None.

## See also

- [A bounded norm maximization test for sufficient scattering](norm-test-for-sufficient-scattering.md)
- [Exact nonnegative matrix factorization is NP-hard](exact-nonnegative-matrix-factorization-np-hard.md) (a different decision problem)

## Sources

- K. Huang, [*Constrained Matrix and Tensor Factorization: Theory, Algorithms, and Applications*](https://conservancy.umn.edu/server/api/core/bitstreams/8d14594b-507c-4856-8b94-1498c67435a3/content), University of Minnesota PhD dissertation (2016), §2.3.1, Definition 2.5, p. 17 and the discussion following Figure 2.2, p. 19 (the containment test).
- N. Gillis and R. Luce, [*Checking the Sufficiently Scattered Condition using a Global Non-Convex Optimization Software*](https://arxiv.org/pdf/2402.06019v1), arXiv:2402.06019v1 (2024), §3, discussion following (4), p. 5 (complexity discussion for the norm test). [IEEE Signal Processing Letters 31 (2024), pp. 1610–1614](https://doi.org/10.1109/LSP.2024.3411521) (not read; unverified).
