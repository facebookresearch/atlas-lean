# Predeformation category of a field-valued object

Let $S$ be a locally Noetherian scheme, let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids, let $\operatorname{Spec}(k) \to S$ be a finite-type morphism with $k$ a field, and let $x_0$ be an object of $\mathcal{X}$ over $\operatorname{Spec}(k)$. Choose an affine open neighborhood $\operatorname{Spec}(\Lambda) \subset S$ through which this morphism factors and for which $\Lambda \to k$ is a finite ring map.

Consider factorizations

$$
\operatorname{Spec}(k) \longrightarrow \operatorname{Spec}(A) \longrightarrow S
$$

in which $A$ is an Artinian local ring and the ring map $A \to k$ identifies $k$ with its residue field.

For a Noetherian ring $\Lambda$ and a finite ring map $\Lambda \to k$ with $k$ a field, the category $\mathcal{C}_\Lambda$ has objects pairs $(A,\rho)$, where $A$ is an Artinian local $\Lambda$-algebra and $\rho \colon A/\mathfrak{m}_A \to k$ is a $\Lambda$-algebra isomorphism, with $\mathfrak{m}_A$ the maximal ideal of $A$. Its morphisms $f \colon (B,\sigma) \to (A,\rho)$ are local $\Lambda$-algebra homomorphisms satisfying $\rho \circ \bar{f}=\sigma$, where $\bar{f} \colon B/\mathfrak{m}_B \to A/\mathfrak{m}_A$ is the induced residue-field map.

The **predeformation category of $x_0$**, denoted $\mathcal{F}_{\mathcal{X},k,x_0}$, has objects arrows $\alpha \colon x_0 \to x$ in $\mathcal{X}$ over such factorizations, with $p(x)=\operatorname{Spec}(A)$. A morphism from $\alpha \colon x_0 \to x$ to $\alpha' \colon x_0 \to x'$ is an arrow $h \colon x' \to x$ in $\mathcal{X}$ such that $h \circ \alpha'=\alpha$. If $x$ lies over $\operatorname{Spec}(A)$ and $x'$ over $\operatorname{Spec}(A')$, this arrow induces $\operatorname{Spec}(A') \to \operatorname{Spec}(A)$ and hence a $\Lambda$-algebra map $A \to A'$. Thus the projection to $\mathcal{C}_\Lambda$ sends $\alpha$ to $A$ and this morphism to $A \to A'$.

Write $\mathcal{F}_{\mathcal{X},k,x_0}(A)$ for the fiber category over $A$; its objects are arrows $x_0 \to x$ over $\operatorname{Spec}(k) \to \operatorname{Spec}(A)$ with $x$ over $\operatorname{Spec}(A)$.

A **category cofibered in groupoids** over a category $\mathcal{C}$ is a category $\mathcal{F}$ with a functor $q \colon \mathcal{F} \to \mathcal{C}$ such that the induced functor on opposite categories $q^{\mathrm{opp}} \colon \mathcal{F}^{\mathrm{opp}} \to \mathcal{C}^{\mathrm{opp}}$ is fibered in groupoids.

In general, a **predeformation category** $\mathcal{F}$ is a category cofibered in groupoids over $\mathcal{C}_\Lambda$ whose fiber $\mathcal{F}(k)$ is nonempty and has exactly one morphism between any two objects. A morphism of predeformation categories is a morphism of categories cofibered in groupoids over $\mathcal{C}_\Lambda$.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)

## Expansion

Proof steps:

- Define the category of Artinian local base algebras with fixed residue field, including its morphisms.
- Define categories cofibered in groupoids and their morphisms.
- State the finite-type-field result that gives the affine neighborhood with a finite base-ring map.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section “Predeformation categories”, [Tag 07W8](https://stacks.math.columbia.edu/tag/07W8).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06GS](https://stacks.math.columbia.edu/tag/06GS).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06GC](https://stacks.math.columbia.edu/tag/06GC).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Formal Deformation Theory*, Definition [Tag 06GJ](https://stacks.math.columbia.edu/tag/06GJ).
