# The Beilinson t-structure on filtered complexes

Let $R$ be a discrete commutative ring and $\mathrm{DF}(R)=\operatorname{Fun}(\mathbb Z^{\mathrm{op}},D(R))$, with $D(R)$ the derived infinity-category of $R$-modules. For a decreasing filtration $F$, put $\operatorname{gr}^iF=\operatorname{cofib}(F(i+1)\to F(i))$. The conditions $\operatorname{gr}^iF\in D^{\le i}(R)$ for all $i$ and $F(i)\in D^{\ge i}(R)$ for all $i$ define, respectively, the connective and coconnective classes of the Beilinson t-structure. Its connective cover satisfies

$$
\operatorname{gr}^i\tau_B^{\le0}F\simeq\tau^{\le i}\operatorname{gr}^iF.
$$

## Proof sketch

The graded functors commute with colimits, so the connective class is closed under colimits. Presentability gives the right adjoint to its inclusion. To test the cofiber of the cover at $i$, use the left adjoint to evaluation at $i$: it places a complex at all indices $j\le i$ with identity transitions and zero elsewhere. For a complex in $D^{\le i}(R)$ this step filtration is Beilinson-connective. The resulting orthogonality gives the asserted coconnective bound. The associated graded functor is t-exact for the ordinary t-structure shifted to have connective class $D^{\le i}(R)$: for the coconnective bound use the bounds on $F(i)$ and $F(i+1)$ in the cofiber triangle. It therefore carries the cover to the ordinary truncation at $i$.

## Depends on

- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)
- [The cofiber square in a stable infinity-category](../../../Topology/not-yet-classified/stable-infinity-finite-diagrams/is-pushout-square.md)
- [Good truncation of cochain complexes](../../not-yet-classified/syntomic-nearby-comparisons/good-truncation-bridge.md)
- [Stable infinity-categories](../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)

## Proof depends on

- [Adjunctions of infinity-categories](../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Colimits in infinity-categories](../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Pointwise colimits of infinity-functors](../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral $p$-adic Hodge theory*, Publ. Math. IHÉS **129** (2019), 199–310 — [published edition](https://www.numdam.org/item/10.1007/s10240-019-00106-9.pdf), Definition 5.3 and Theorem 5.4(1)–(2) with proof, pp. 233–235.
