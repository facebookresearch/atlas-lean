# Gerbes over a site and over a stack in groupoids

A gerbe over a site $\mathcal{C}$ is a stack in groupoids $\mathcal{S} \to \mathcal{C}$ that is locally nonempty and locally connected, and a 1-morphism of stacks in groupoids $F \colon \mathcal{X} \to \mathcal{Y}$ is a gerbe if it is locally essentially surjective and locally full on isomorphisms.

Let $\mathcal{C}$ be a site.

**Definition (Gerbe over a site).** A **gerbe** over $\mathcal{C}$ is a category $p \colon \mathcal{S} \to \mathcal{C}$ over $\mathcal{C}$ such that:

1. $p \colon \mathcal{S} \to \mathcal{C}$ is a stack in groupoids over $\mathcal{C}$;
2. (**Local nonemptiness**) for every $U \in \operatorname{Ob}(\mathcal{C})$, there exists a covering $\{U_i \to U\}_{i \in I}$ in $\mathcal{C}$ such that each fiber category $\mathcal{S}_{U_i}$ is nonempty; and
3. (**Local connectedness**) for every $U \in \operatorname{Ob}(\mathcal{C})$ and any two objects $x, y \in \operatorname{Ob}(\mathcal{S}_U)$, there exists a covering $\{U_i \to U\}_{i \in I}$ in $\mathcal{C}$ such that $x|_{U_i}$ and $y|_{U_i}$ are isomorphic in $\mathcal{S}_{U_i}$ for every $i \in I$.

**Definition (Gerbe over a stack in groupoids).** A $1$-morphism $F \colon \mathcal{X} \to \mathcal{Y}$ of stacks in groupoids over $\mathcal{C}$ is a **gerbe** if for every $U \in \operatorname{Ob}(\mathcal{C})$ and every $y \in \operatorname{Ob}(\mathcal{Y}_U)$ there exists a covering $\{U_i \to U\}$ with objects $x_i \in \operatorname{Ob}(\mathcal{X}_{U_i})$ such that $F(x_i) \cong y|_{U_i}$, and for any $x, x' \in \operatorname{Ob}(\mathcal{X}_U)$ and any isomorphism $\beta \colon F(x) \xrightarrow{\sim} F(x')$ in $\mathcal{Y}_U$ there exists a covering $\{U_i \to U\}$ and isomorphisms $\alpha_i \colon x|_{U_i} \xrightarrow{\sim} x'|_{U_i}$ with $F(\alpha_i) = \beta|_{U_i}$.

## Depends on

- [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)
- [Classifying stack of a group algebraic space and fppf torsors](classifying-stack-of-a-group-algebraic-space.md)

## Proof depends on

- [Descent of objects and morphisms in stacks in groupoids](descent-of-objects-and-morphisms-in-stacks-in-groupoids.md)
- [Classifying stack of a group algebraic space and fppf torsors](classifying-stack-of-a-group-algebraic-space.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 06NZ](https://stacks.math.columbia.edu/tag/06NZ)) and Definition ([Tag 06P2](https://stacks.math.columbia.edu/tag/06P2)).
- J. Giraud, *Cohomologie non abélienne*, Grundlehren der math. Wiss. 179, Springer, 1971, Ch. III–IV.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §12.2.
