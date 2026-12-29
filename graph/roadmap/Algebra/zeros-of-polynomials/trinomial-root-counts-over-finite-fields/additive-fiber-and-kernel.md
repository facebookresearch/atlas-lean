# Translation between an additive fiber and the kernel

Let $G$ and $H$ be groups written additively, not necessarily abelian. For a group homomorphism $f:G\to H$ and $a\in G$, the equivalence from the fiber of $f$ over $f(a)$ to the kernel of $f$ is

$$
\{x\in G:f(x)=f(a)\}\longrightarrow\{y\in G:f(y)=0\},\qquad x\longmapsto -a+x.
$$

Its inverse sends $y$ to $a+y$.

## Sources

- Mathlib: [AddMonoidHom.fiberEquivKer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coset/Basic.lean#L474 "AddMonoidHom.fiberEquivKer"), the additive form of `MonoidHom.fiberEquivKer`, with the two maps given by `AddMonoidHom.fiberEquivKer_apply` and `AddMonoidHom.fiberEquivKer_symm_apply` (lines 481–488).
