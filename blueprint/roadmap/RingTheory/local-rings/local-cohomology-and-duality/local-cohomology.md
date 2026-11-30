# Local cohomology of a module

Let $R$ be a commutative ring, $J \subseteq R$ an ideal and $i \ge 0$. The $i$-th *local
cohomology* functor with support in $J$ sends an $R$-module $M$ to

$$
H^i_J(M) = \varinjlim_{t} \operatorname{Ext}^i_R\big(R/J^t, M\big),
$$

the colimit over the powers $J^t$, $t \ge 0$ (the term $t = 0$ is zero), along the maps induced by the surjections
$R/J^{t+1} \to R/J^t$. In degree $0$ it is the submodule of elements killed by a power of $J$.

For a finitely generated ideal $J$ this colimit computes the derived functors of the $J$-power
torsion functor, and over a Noetherian ring it depends only on the radical of $J$.

## Sources

- The Stacks Project, Section 47.8 (Deriving torsion), Lemma 47.8.2, <https://stacks.math.columbia.edu/tag/0BJA>.
- The Stacks Project, Section 47.10 (Local cohomology for Noetherian rings), Lemma 47.10.1,
  <https://stacks.math.columbia.edu/tag/0BJD>.
