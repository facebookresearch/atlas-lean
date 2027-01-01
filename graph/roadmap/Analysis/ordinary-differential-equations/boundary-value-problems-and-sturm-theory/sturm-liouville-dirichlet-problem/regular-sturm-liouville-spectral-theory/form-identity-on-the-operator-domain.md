# The quadratic form of a regular Sturm–Liouville operator on its domain

Let $L$ be a [regular Sturm–Liouville operator](separated-boundary-operator.md) on $[a,b]$ with coefficients $p,q,r$ and boundary angles $\alpha,\beta\in[0,\pi)$, and let $Q$ be its [quadratic form](quadratic-form-and-form-domain.md) on the form domain $\mathcal Q(L)$. Then $Q(f,g)=\langle f,Lg\rangle_r$ for all $f\in\mathcal Q(L)$ and $g\in D(L)$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Quadratic form and form domain of a regular Sturm–Liouville operator](quadratic-form-and-form-domain.md)

## Proof depends on

- [The operator domain lies in the form domain](operator-domain-inside-the-form-domain.md)
- Integration by parts on a closed interval (Mathlib, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt`).
- Positivity of the sine on $(0,π)$ (Mathlib, `Real.sin_pos_of_pos_of_lt_pi`).

## Expansion

Check the identity against (5.73). Integrate by parts on each piece of a partition adapted to $f$. Check the left and right boundary signs separately for zero and nonzero angles.

## Related topics

Together with [Hermitian symmetry on the form domain](hermitian-symmetry-on-the-form-domain.md), this gives [operator symmetry](symmetry-and-simple-eigenvalues.md). In particular $\langle f,Lg\rangle_r=\langle Lf,g\rangle_r$ for all $f,g\in D(L)$, and $\langle f,Lf\rangle_r=Q(f)$ is real for every $f\in D(L)$.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, Graduate Studies in Mathematics 140, author-hosted version <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, §5.4, (5.73), p. 161 (not read; unverified), for the identity. The proof is derived here.
- Mathlib, [integration by parts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L110-L116) and [positivity of the sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L411-L412).
