# A topological vector bundle with a fixed model fibre

Let $R$ be a nontrivially normed field and $F$ a normed vector space over $R$.
Let $B$ be a topological space and $E:B\to\mathrm{Type}$ a family of additive
commutative monoids with $R$-module structures. Equip each fibre and the total
space `Bundle.TotalSpace F E` with topologies, and fix `FiberBundle F E`.

The proposition `VectorBundle R F E` asserts that every trivialization in the
chosen fibre-bundle atlas is $R$-linear on the fibres. For any two atlas
trivializations $e,e'$, it also requires that
$b\mapsto\operatorname{coordChangeL}_R(e,e',b)$ is continuous on the overlap
$e.\operatorname{baseSet}\cap e'.\operatorname{baseSet}$ as a map into the normed
space of continuous linear maps $F\to F$. Thus the atlas uses the same model
fibre $F$ and its linear transition maps vary in the operator-norm topology.

## Sources

- [Pinned native definition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/VectorBundle/Basic.lean#L375), `VectorBundle`, with the surrounding signature guards at lines367–369.
