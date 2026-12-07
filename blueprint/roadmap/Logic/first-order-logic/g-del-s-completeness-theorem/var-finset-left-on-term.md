# Language homomorphisms preserve the free variables of a term

Let $\phi : L \to L'$ be a
homomorphism of first-order languages and let $t$ be a term of $L$ in free variables from
$\alpha$ and $n$ bound variables. The finite set of free variables from $\alpha$ occurring in the
image $\phi(t)$ of $t$ under $\phi$ equals the finite set of those occurring in $t$.

The formal statement takes the function symbols of $L'$ in the same universe as those of $L$, and likewise for the relation symbols.

## Sources

- [`Cslib.Logic.FOL.varFinsetLeft_onTerm`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L483-L491), the exact formal statement and proof.
