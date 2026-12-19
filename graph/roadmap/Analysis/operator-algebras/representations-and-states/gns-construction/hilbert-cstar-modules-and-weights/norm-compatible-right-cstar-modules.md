# C-star modules with a specified norm

Let $A$ be a not necessarily unital star semiring with a complex module structure,
partial order and a specified norm. Let $E$ be a complex module with a specified
norm and a scalar operation $A\times E\to E$. The class $\mathrm{CStarModule}(A,E)$
supplies an $A$-valued pairing $\langle x,y\rangle_A$ satisfying additivity and
complex linearity in $y$, $\langle x,a\mathbin\bullet y\rangle_A=a\langle x,y\rangle_A$,
$\langle x,y\rangle_A^*=\langle y,x\rangle_A$, nonnegative diagonal, and
$\langle x,x\rangle_A=0$ exactly when $x=0$.
Its norm axiom is $\|x\|=\sqrt{\|\langle x,x\rangle_A\|}$.

## Remarks

When $A$ is a not necessarily unital star ring and its star operation is compatible
with complex scalars (`StarModule ℂ A`), conjugate linearity in the first variable
follows from star symmetry and complex linearity in the second:
$\langle z\mathbin\bullet x,y\rangle_A=\overline z\mathbin\bullet\langle x,y\rangle_A$.
This is the separate Mathlib lemma
[CStarModule.inner_smul_left_complex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Module/Defs.lean#L91-L112),
not an additional class axiom.

## Right-module case and completeness

For a possibly nonunital complex C-star algebra $B$, take $A=B^{\mathrm{op}}$,
$\operatorname{op}(b)\mathbin\bullet y=yb$ and
$\langle x,y\rangle_A=\operatorname{op}(\langle x,y\rangle_B)$.
Multiplication in the opposite algebra recovers
$\langle x,yb\rangle_B=\langle x,y\rangle_Bb$.
The existing norm on $E$ is part of the data; it is not replaced by a second norm.

Completeness is a separate requirement. A complete norm-compatible right
pre-Hilbert B-module is a Hilbert B-module. The class alone asserts neither
completeness nor a nonzero or finite-dimensional carrier.

## Sources

- Mathlib, [CStarModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Module/Defs.lean).
- E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University Press, 1995.
- [Source scope and checked module/modular references](../../../../../../sources/hilbert-cstar-module-reference-evidence.md)
