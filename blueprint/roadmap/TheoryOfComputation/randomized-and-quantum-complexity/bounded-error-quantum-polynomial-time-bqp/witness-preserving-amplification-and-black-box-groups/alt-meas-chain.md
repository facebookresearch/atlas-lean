# Branch vector of alternating measurement outcomes

For matrices `P` and `D` and a
vector `φ`, read the outcome list head-first: outcome `true` applies the current matrix and
outcome `false` its complement `1 - ·`, the current matrix being `P` for the first outcome
and alternating between `P` and `D` afterwards. The result is unnormalised. When `P` and `D`
are orthogonal projectors, it is the branch of the state `φ` on which the alternating
measurements of `{P, 1 - P}` and `{D, 1 - D}` give these outcomes.

Marriott and Watrous start from a unit message state with the work space in its all-zero
state and perform the two projective measurements in turn, renormalising the state after each
outcome. Their verifier `A_x` acts before `Π_b` is measured, while `P = altMeasProjAcc` is the
acceptance projector pulled back through it. So for a nonzero branch, the branch vector
divided by its norm is the pulled-back state on odd steps, and applying `A_x` to it recovers
their post-measurement state; on even steps the two coincide. The squared norms agree in
either frame. The definition here extends their physical case to arbitrary matrices `P` and
`D` and arbitrary starting vectors.

## Sources

- C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3.
