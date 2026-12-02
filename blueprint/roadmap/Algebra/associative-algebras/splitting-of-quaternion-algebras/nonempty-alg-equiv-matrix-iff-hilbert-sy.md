# Splitting of $H_{a,b}$ by the Hilbert symbol

Let $F$ be a field with $2 \ne 0$ and let
$a, b \in F^\times$. The quaternion algebra `ℍ[F,a,b]` is isomorphic to the matrix algebra
$M_2(F)$ if and only if the Hilbert symbol $(a, b)_F$ is $1$.

The proof: if $(a, b)_F = 1$, the ternary form $z^2 - ax^2 - by^2$ has a nontrivial zero
(`hilbertSymbol.eq_one_iff_exists_ternary_eq_zero`), so the norm form is isotropic and the algebra
splits (`QuaternionAlgebra.nonempty_algEquiv_matrix_of_normForm_eq_zero`). Conversely, if
$\varphi \colon \mathbb{H} \to M_2(F)$ is an isomorphism, $\alpha = \varphi^{-1}(E_{11})$ is nonzero
and not invertible; since $\alpha \bar\alpha = \operatorname{nrd}(\alpha)$, its reduced norm is $0$,
so the norm form, and with it the ternary form
(`QuadraticForm.forall_quaternary_normForm_eq_zero_iff_forall_ternary_eq_zero`), is isotropic.

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, Chapter IV, Exercise 5.7(b), p. 144: a quaternion algebra over a field of characteristic not two splits if and only if its norm form has a nontrivial zero.
