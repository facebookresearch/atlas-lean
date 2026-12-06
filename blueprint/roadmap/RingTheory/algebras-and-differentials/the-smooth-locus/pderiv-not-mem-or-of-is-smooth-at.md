# The converse of the Jacobian criterion for a plane curve over a ring

Let `A` be a ring,
`f ∈ A[x, y]` with nonzero image in `κ(P)[x, y]` for every prime `P` of `A`, and
`B = A[x, y]/(f)`. If `A → B` is smooth at a prime `q` of `B`, then `∂f/∂x ∉ q` or `∂f/∂y ∉ q`.

This is the "only if" direction of the Jacobian criterion, The Stacks Project, Lemma 10.137.15
(Tag 00TE), for one equation in two variables. There `B` is a relative global complete
intersection (Definition 10.136.5, Tag 00SP): every nonempty fibre of `Spec B → Spec A` has
dimension `1`, which here says exactly that `f` has nonzero image in every `κ(P)[x, y]`, a nonzero
constant image giving an empty fibre. Smoothness at `q` is Definition 10.137.10 (Tag 00TB), which
`Algebra.IsSmoothAt A q` matches here because `B` is finitely presented over `A`.

## Sources

- The Stacks Project, Lemma 10.137.15 (Tag 00TE), Definition 10.136.5 (Tag 00SP) and Definition 10.137.10 (Tag 00TB).
