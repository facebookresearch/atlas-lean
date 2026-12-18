# Jacobian factorization threshold and admissible reproduction numbers

Let $x^*$ be an equilibrium of $f$ ($f(x^*) = 0$, for example a disease-free equilibrium), and
let $J$ have rational polynomial entries in the parameters and evaluate at $a$ to the stated
block Jacobian of $f$ at $x^*$. Factor the symbolic characteristic polynomial of $J$, normalize to positive leading coefficients, discard linear
factors with negative roots throughout the parameter domain, and select exactly the
Descartes factors whose constant coefficient is negative at some point of the domain.
For each selected factor the ratio of its expanded negative and positive constant terms
exceeds one exactly when its constant coefficient is negative. If their maximum exceeds
one, the full Jacobian has a positive real eigenvalue and the equilibrium is unstable.
Every admissible decomposition of the same disease block then has `R0 > 1`; equivalently,
one admissible decomposition with `R0 ≤ 1` forces the factorization maximum to be at most one.

This states the result at an arbitrary point of a domain of nonnegative parameters.
The block form and Hurwitz condition are the linearization consequences of assumptions
(A1)–(A5). The finite selected family
is assumed nonempty, and the expanded positive constant part is strictly positive at the
evaluation point so that the ratio is defined with positive denominator. The expanded
negative part may be zero there. `C¹` regularity is supplied for nonlinear instability, expressed
by escaping finite-time solution segments. No converse or comparison of numerical values
away from the threshold is asserted. The infected-block spectral threshold is
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`.

## Sources

- F. Avram, R. Adenane, L. Basnarkov and M. D. Johnston, "Algorithmic Approach for a Unique Definition of the Next-Generation Matrix", Mathematics 12, 27, https://doi.org/10.3390/math12010027; arXiv:2311.16686 (2023), Jacobian factorization threshold section, https://doi.org/10.48550/arXiv.2311.16686.
