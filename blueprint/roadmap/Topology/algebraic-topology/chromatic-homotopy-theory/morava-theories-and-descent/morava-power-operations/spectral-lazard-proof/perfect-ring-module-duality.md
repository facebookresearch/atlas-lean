# Perfect module duality computes mapping spectra

Let $R$ be an associative unital ring spectrum, $C$ a perfect right $R$-module and $N$ any right $R$-module. The mapping spectrum $D_RC=\operatorname{Map}_R(C,R)$ is a perfect left $R$-module, with the left action induced by multiplication on the target $R$. Evaluation induces a natural equivalence of spectra

$$
N\otimes_R D_RC\longrightarrow\operatorname{Map}_R(C,N).
$$

The relative tensor uses the right action on $N$ and the left action on $D_RC$. The mapping object on the right is spectrum-valued; this assertion gives it no $R$-module structure for a noncommutative $R$.

## Proof sketch

Use the given right and left actions directly. For $C=\Sigma^dR$, evaluation is the suspension-shift equivalence. The contravariant functors $C\mapsto N\otimes_RD_RC$ and $C\mapsto\operatorname{Map}_R(C,N)$ are exact and spectrum-valued. Thus the comparison is preserved under finite cofiber steps in $C$ and under retracts. The same induction proves that the left dual of a finite cell right module is left-perfect, and duality preserves retracts. The tensor order remains $N\otimes_RD_RC$ throughout.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [graded right left balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-right-left-balanced-tensor.md)

## Expansion

Construct the generic right-module/left-dual action and spectrum-valued evaluation, and prove exactness and compatibility with finite cells and retracts in the actual stable module model. Retain the right/left tensor order; the commutative relative tensor construction does not supply this general model.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1) implies (2), pp.2072–2073: duality by finite-cell induction; direct right-module evaluation in the stated tensor order.
