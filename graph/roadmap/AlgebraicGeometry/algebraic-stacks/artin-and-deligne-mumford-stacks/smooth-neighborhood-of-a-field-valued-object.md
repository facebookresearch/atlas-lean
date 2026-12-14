# Smooth neighborhood of a field-valued object

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Let $k$ be a finite-type field over $S$ and let $x_0$ be an object of $\mathcal{X}$ over $\operatorname{Spec}(k)$, with image $s \in S$. Assume that:

- the diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ is representable by algebraic spaces;
- $\mathcal{X}$ satisfies Artin's axioms $[1]$, $[2]$, and $[3]$ of [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ);
- every formal object of $\mathcal{X}$ is effective;
- $\mathcal{X}$ satisfies openness of versality; and
- $\mathcal{O}_{S,s}$ is a G-ring.

There exist a scheme $U$ with a finite-type morphism $U \to S$, an object $x$ of $\mathcal{X}$ over $U$, and a finite-type point $u_0 \in U$ whose residue field is $k$, such that

$$
x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \longrightarrow \mathcal{X}
$$

is smooth and $x|_{u_0} \cong x_0$.

## Depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)

## Proof depends on

- [Versality at finite-type points implies condition 07XS](versality-implies-condition-07xs.md)
- [Condition 07XS implies smoothness](condition-07xs-implies-smoothness.md)
- Deformation categories and their consequences, Lemma [Tag 07WU](https://stacks.math.columbia.edu/tag/07WU) and Remark [Tag 07WV](https://stacks.math.columbia.edu/tag/07WV).
- Existence of versal formal objects, Formal Deformation Theory, Lemma [Tag 06IW](https://stacks.math.columbia.edu/tag/06IW).
- Approximation of a versal formal object, Lemma [Tag 07XH](https://stacks.math.columbia.edu/tag/07XH).
- Limit preservation for algebraic spaces, Lemma [Tag 07XN](https://stacks.math.columbia.edu/tag/07XN), used in the smoothness criterion.

## Expansion

Open item (1): define the formal predeformation categories $\mathcal{F}_{\mathcal{X},k,x_0}$ and expand Tags 07WU, 07WV, and 06IW to justify existence of a versal formal object.

Open item (2): expand Tag 07XH, including the algebraization of an effective versal formal object via Artin approximation over a G-ring.

The definitions of the axioms in Tag 07XJ, formal objects and effectiveness, versality, and condition 07XS remain prerequisites. The proof dependencies of Tags 07XT, 07XX, and 07XN also remain open.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XY](https://stacks.math.columbia.edu/tag/07XY), [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ).
