# Adjoint formula for an implicitly defined output

Let `U` and `W` be open parameter
and state–parameter domains, and let `f` be differentiable on `W`. Suppose `(x q, q) ∈ W` and
`f (x q, q) = 0` for every `q ∈ U`. At `p ∈ U`, if `g` is differentiable at `(x p, p)`, `x` is
differentiable at `p`, and `lam` satisfies `f_x.transpose.mulVec lam = g_x`, then the row
gradient of `G q = g (x q, q)` is `g_p - Matrix.vecMul lam f_p`. The state Jacobian `f_x` need
not be invertible. Scalar outputs are represented by the sole row of a Jacobian with output
space `Fin 1 → ℝ`.

For `A` and `b` with `f (y, q) = (A q).mulVec y - b q` on `W`, the adjoint equation reads
`(A p).transpose.mulVec lam = g_x` and the gradient is
`g_p - Matrix.vecMul lam (A_p x - b_p)`. Column `i` of `A_p x` is
`(deriv (fun t : ℝ => A (p + t • Pi.single i 1)) 0).mulVec (x p)`; the state is held fixed
in this parameter derivative. No regularity of `A` or `b` is assumed: near `p`, each column of
`A` is a difference quotient of `f` in the state variable, so `A` and `b` are differentiable at
`p` because `f` is differentiable on the open set `W`. The proof uses that the state Jacobian is
`A p`.

The setting of the source below, with `f`, `g`, `x`, `A` and `b` continuously differentiable and
an invertible state Jacobian, is a special case.

## Sources

- S. G. Johnson, *Notes on adjoint methods for 18.335*, updated April 30, 2021, §2 (linear equations) and §3 (nonlinear equations), equations (1)–(3): https://math.mit.edu/~stevenj/18.336/adjoint.pdf.
