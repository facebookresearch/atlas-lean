# Smooth atlas from field-valued neighborhoods

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Assume that:

- the diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ is representable by algebraic spaces;
- $\mathcal{X}$ satisfies Artin's axioms $[-1]$, $[0]$, $[1]$, $[2]$, and $[3]$ of [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ);
- every formal object of $\mathcal{X}$ is effective;
- $\mathcal{X}$ satisfies openness of versality; and
- $\mathcal{O}_{S,s}$ is a G-ring for every finite-type point $s \in S$.

For every finite-type field $k$ over $S$ and every isomorphism class of objects of $\mathcal{X}$ over $\operatorname{Spec}(k)$, choose a representative $x_0$. There exist affine schemes $U_{k,x_0}$ of finite type over $S$, objects $x_{k,x_0}$ of $\mathcal{X}$ over $U_{k,x_0}$ inducing smooth morphisms to $\mathcal{X}$, and finite-type points $u_{k,x_0} \in U_{k,x_0}$ with residue field $k$ such that $x_{k,x_0}|_{u_{k,x_0}} \cong x_0$.

The coproduct

$$
U = \coprod_{k,x_0} U_{k,x_0}
$$

is isomorphic to an object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, and the induced morphism

$$
(\mathrm{Sch}/U)_{\mathrm{fppf}} \longrightarrow \mathcal{X}
$$

is smooth and surjective.

## Depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)

## Proof depends on

- [Smooth neighborhood of a field-valued object](smooth-neighborhood-of-a-field-valued-object.md)
- The size bound in axiom [-1], [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ), and Sets, Lemma [Tag 000R](https://stacks.math.columbia.edu/tag/000R).
- Checking surjectivity using affine schemes locally of finite presentation, Criteria for Representability, Lemma [Tag 07WI](https://stacks.math.columbia.edu/tag/07WI).
- Enough finite-type points, Morphisms, Lemma [Tag 02J4](https://stacks.math.columbia.edu/tag/02J4).

## Expansion

The open prerequisites of Tag 07XY include existence and algebraization of versal formal objects. Expand the set-theoretic size step Tag 000R, the reduction Tag 07WI, and the finite-type-point step Tag 02J4. The axioms and formal-object notions in the hypotheses also remain prerequisites. The finite-type assertion concerns each chosen neighborhood; no finite-type assertion is made for their coproduct.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, proof of Lemma [Tag 07Y4](https://stacks.math.columbia.edu/tag/07Y4), [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ).
