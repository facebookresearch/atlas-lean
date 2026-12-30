# Gram factorization of a positive operator through its square root by isometries

Let $H$ and $K$ be real Hilbert spaces, let $C$ be a bounded positive operator on $H$ (self-adjoint with $\langle Cx,x\rangle\ge0$ for all $x$), let $C^{1/2}$ be its positive square root, and let $L=\overline{\operatorname{ran}C^{1/2}}\subseteq H$. For a bounded operator $B:H\to K$ the following are equivalent:

1. $B^*B=C$;
2. $B=UC^{1/2}$ for some linear isometry $U:L\to K$ (that is, $\langle Uu,Uv\rangle=\langle u,v\rangle$ for $u,v\in L$; $U$ need not be onto).

When they hold, $U$ is unique. So the bounded $B$ with $B^*B=C$ are exactly the operators $UC^{1/2}$, with $U$ ranging over all linear isometries from $L$ into $K$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md)
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): the positive square root $C^{1/2}$.
- [Positive square roots are unique](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Unique bounded extension of a bounded linear map from a dense subspace](../operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): with domain $L$, dense subspace $\operatorname{ran}C^{1/2}$ and target the complete space $K$; the extension stays isometric, since norms pass to limits.
- [Real polarization using the norm of a sum](../../../hilbert-spaces/inner-product-spaces-and-their-completions/real-polarization-using-the-norm-of-a-sum.md): a linear map preserving norms preserves inner products.
- The identities $\|Bx\|^2=\langle B^*Bx,x\rangle$ and $\|C^{1/2}x\|^2=\langle Cx,x\rangle$ (plain text).

## Related topics

- [Polar decomposition of a closed densely defined operator](../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the complex version with $C=T^*T$ and a partial isometry on all of $H$.

## Expansion

- Formalize the Gram factorization of a positive operator through its square root.

## Sources

- The result is derived here.
