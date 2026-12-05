# Of Semilinear Map comp

For compatible commuting factor actions over a commutative semiring k, composing the
tensor-semilinear maps of equivariant k-linear f:M→N and g:N→P equals the tensor-semilinear map
of g∘f. Its scalar homomorphism is the tensor product of the factor composites, with the
composition triple supplied by the tensor-map composition law.

## Context

The ground `k` is a commutative semiring; `A,B,A′,B′` are `k`-algebras with semiring structure,
and `M,N` are additive commutative monoids.

Compatibility means scalar towers `k→A→M` and `k→B→M` with commuting `A,B`-actions; on `N`, use
`k→A′→N` and `k→B′→N` with commuting `A′,B′`-actions.

For `k`-algebra homomorphisms `φ:A→A′` and `ψ:B→B′`, the coefficient homomorphism `Φ=φ⊗ψ` sends
`a⊗b` to `φ(a)⊗ψ(b)`, and tensor scalars act by `(a⊗b)•x=a•(b•x)`.

For composition, the target module `P` has the same scalar-tower and commuting-action assumptions
for `A″,B″`, and the resulting scalar homomorphism is `(φ′∘φ)⊗(ψ′∘ψ)`.
