# Branch vector of alternating measurement outcomes

For matrices `P` and `D` and a
vector `φ`, read the outcome list head-first: outcome `true` applies the current matrix and
outcome `false` its complement `1 - ·`, the current matrix being `P` for the first outcome
and alternating between `P` and `D` afterwards. The result is unnormalised. When `P` and `D`
are orthogonal projectors, it is the branch of the state `φ` on which the alternating
measurements of `{P, 1 - P}` and `{D, 1 - D}` give these outcomes.

Marriott and Watrous start from a unit message state with the work space in its all-zero
state and perform the two projective measurements in turn, renormalising the state after each
outcome: their post-measurement state is this branch vector divided by its norm. The
definition here extends their physical case to arbitrary matrices `P` and `D` and arbitrary
starting vectors.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3.
