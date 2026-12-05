# Semilinear Map Equiv

Over a commutative semiring k and compatible commuting factor actions, identify (φ⊗ψ)-semilinear
maps M→N with the subtype of k-linear maps satisfying f(a•x)=φ(a)•f(x) and f(b•x)=ψ(b)•f(x), for
k-algebra homomorphisms φ,ψ.

## Context

The ground `k` is a commutative semiring; `A,B,A′,B′` are `k`-algebras with semiring structure,
and `M,N` are additive commutative monoids.

Compatibility means scalar towers `k→A→M` and `k→B→M` with commuting `A,B`-actions; on `N`, use
`k→A′→N` and `k→B′→N` with commuting `A′,B′`-actions.

For `k`-algebra homomorphisms `φ:A→A′` and `ψ:B→B′`, the coefficient homomorphism `Φ=φ⊗ψ` sends
`a⊗b` to `φ(a)⊗ψ(b)`, and tensor scalars act by `(a⊗b)•x=a•(b•x)`.
