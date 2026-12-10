# Strong Rim–Schlessinger condition for algebraic stacks

Every algebraic stack $\mathcal{Z}$ over $S$ sends pushouts $Y' = Y \amalg_X X'$ of schemes along a thickening $X \hookrightarrow X'$ and an affine morphism $X \to Y$ to 2-fiber products of fiber groupoids, and therefore satisfies the Rim–Schlessinger conditions (RS) and `(RS*)`.

Let $S$ be a scheme and let $\mathcal{Z}$ be an algebraic stack over $S$. Consider a pushout diagram of schemes over $S$ with pushout $Y' = Y \amalg_X X'$ in which $X \hookrightarrow X'$ is a **thickening** (a closed immersion inducing a homeomorphism on underlying topological spaces, i.e., cut out by a locally nilpotent ideal) and $X \to Y$ is an **affine** morphism.

**Lemma (Rim–Schlessinger pushout property).**

**Pushouts along thickenings (`Tag 07WN`).** For every such pushout diagram with $X \hookrightarrow X'$ a thickening and $X \to Y$ affine, the canonical restriction functor on fiber categories

$$\mathcal{Z}_{Y'} \longrightarrow \mathcal{Z}_{Y} \times_{\mathcal{Z}_{X}} \mathcal{Z}_{X'}$$

is an equivalence of categories.

**Conditions (RS) and `(RS*)`.** Consequently, every algebraic stack over a base $S$ satisfies the strong Rim–Schlessinger condition `(RS*)` (`Tag 0CXP`), and every algebraic stack over a locally Noetherian base $S$ satisfies the Rim–Schlessinger condition (RS) (`Tag 07WQ`), guaranteeing that the predeformation category $\mathcal{F}_{\mathcal{Z}, k, x_0}$ at each finite-type field point has well-defined tangent space $T\mathcal{F}_{\mathcal{Z}, k, x_0}$ and infinitesimal automorphism space $\operatorname{Inf}(\mathcal{F}_{\mathcal{Z}, k, x_0})$.

## Depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](smooth-groupoid-presentation-of-an-algebraic-stack.md)

## Proof depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Smooth groupoid presentation of an algebraic stack](smooth-groupoid-presentation-of-an-algebraic-stack.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 07WN](https://stacks.math.columbia.edu/tag/07WN)), Lemma ([Tag 07WQ](https://stacks.math.columbia.edu/tag/07WQ)), and Lemma ([Tag 0CXP](https://stacks.math.columbia.edu/tag/0CXP)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), §2–§3.
