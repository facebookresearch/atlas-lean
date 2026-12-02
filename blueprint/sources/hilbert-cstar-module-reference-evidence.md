# Hilbert C-star module and modular reference scope

The table records which mathematical clauses the references settle. The
right-module pairing is conjugate-linear in its first variable and linear in
its second variable. Statements keep that convention throughout.

| Mathematical clauses | Reference and scope |
| --- | --- |
| Specified norm, definite positive pairing and coefficient action of a pre-Hilbert module; completeness is separate | Mathlib CStarModule. For right B-modules its coefficient algebra is Bᵐᵒᵖ. |
| Right-module axioms for arbitrary nonunital coefficient algebras and the norm $\sqrt{\|\langle x,x\rangle\|}$ | E. C. Lance, Hilbert C*-Modules: A Toolkit for Operator Algebraists, Cambridge University Press, 1995, Modules and mappings. |
| CP-induced B-valued tensor form, its radical quotient/completion, and left action | Lance, The KSGNS construction. The CP map need not be multiplicative. Taking the first module to be $A$ gives $\langle a\otimes x,b\otimes y\rangle=\langle x,\Phi(a^*b)y\rangle$. |
| Adjointable vacuum map and compression identity | Lance, The KSGNS construction. A unital source algebra makes strictness automatic, without requiring Phi to be unital. On the dense tensor image, $V^*\kappa(a\otimes x)=\Phi(a)x$, with $w\kappa(a\otimes x)=\Phi(a)x$ and $V=w^*$. |
| V*V=Phi(1), its norm and the isometry for unital Phi | The compression identity at $1$ gives $V^*V=\Phi(1)$, so the C-star norm identity gives $\|V\|^2=\|\Phi(1)\|$. If $\Phi(1)=I$, $V$ is an isometry. |
| Faithful normal semifinite weights, closable Tomita map and modular polar identities | A. Connes, Noncommutative Geometry, Academic Press, 1994, Weights, traces and Hilbert algebras. The pairing there is first-variable linear $\phi(y^*x)$; swapping the two variables gives the second-variable-linear convention used here. |

## General C-star weight scope

The arbitrary C-star-weight GNS, rescaling and tracial-conjugation statements
require a checked general-weight reference. The module and von Neumann weight
clauses in the table do not settle those stronger C-star-weight claims.
The four general-weight pages therefore retain their full statements as
unexpanded source scopes, with no added lower semicontinuity, density,
faithfulness or normalization restriction.

## Mathematical pages

- [Norm-compatible C-star modules](../roadmap/Analysis/operator-algebras/gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [CP tensor form](../roadmap/Analysis/operator-algebras/completely-positive-maps/cp-induced-module-tensor-form.md)
- [CP correspondence completion](../roadmap/Analysis/operator-algebras/completely-positive-maps/cp-correspondence-completion.md)
- [Adjointable vacuum map](../roadmap/Analysis/operator-algebras/completely-positive-maps/adjointable-cp-vacuum-map.md)
- [Modular data](../roadmap/Analysis/operator-algebras/gns-construction/hilbert-cstar-modules-and-weights/normal-semifinite-weight-modular-data.md)

## References

- E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University Press, 1995.
- A. Connes, *Noncommutative Geometry*, Academic Press, 1994.
- Mathlib, [CStarModule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Module/Defs.lean).
