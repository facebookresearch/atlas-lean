# Descent of the characteristic polynomials to the valuation ring

Let $H$ be a finite group of exponent $e$, $K$ a number field containing the $e$-th roots of unity, $\lambda$ a finite place of $K$
with valuation ring $\mathcal{O}_\lambda \subset K$ and completion $\widehat{\mathcal{O}}_\lambda$, and $\hat r \colon H \to \mathrm{GL}_n(\widehat{\mathcal{O}}_\lambda)$ a homomorphism.
Then there is a homomorphism $\sigma \colon H \to \mathrm{GL}_n(\mathcal{O}_\lambda)$ with

$$\det\bigl(T - \sigma(h)\bigr) = \det\bigl(T - \hat r(h)\bigr) \qquad \text{in } \widehat{\mathcal{O}}_\lambda[T] \text{ for every } h \in H.$$

Proof. The eigenvalues of every $\hat r(h)$ are $e$-th roots of unity, so the character of $\hat r$, regarded over an algebraic
closure of the fraction field of $\widehat{\mathcal{O}}_\lambda$ and transported to $\mathbb{C}$ by an isomorphism of algebraically closed
fields of characteristic $0$ fixing $\mathbb{Q}(\mu_e)$, is the character of a complex representation of $H$ with values in
$\mathbb{Q}(\mu_e) \subseteq K$. By [Brauer's splitting field theorem](../../../../../../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/brauer-splitting-field.md) that representation is realized over $\mathbb{Q}(\mu_e)$,
hence over $K$, with the same character; in characteristic $0$ the characteristic polynomial of each $h$ is determined by the
character at the powers of $h$, so the two families of characteristic polynomials agree. An $H$-stable $\mathcal{O}_\lambda$-lattice,
given by [the stable lattice of a representation of a compact group](../../../proof-of-the-representations-mod-lambda/stable-lattice-of-a-representation-of-a-compact-group.md) for the finite group $H$ and the open subring
$\mathcal{O}_\lambda$ of $K$, conjugates that representation into $\mathrm{GL}_n(\mathcal{O}_\lambda)$.

## Depends on

This node has no prerequisites.

## Proof depends on

- [Brauer's splitting field theorem](../../../../../../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/brauer-splitting-field.md), for a representation of $H$ over $\mathbb{Q}(\mu_e)$ with the character of $\hat r$
- [Stable lattice of a representation of a compact group](../../../proof-of-the-representations-mod-lambda/stable-lattice-of-a-representation-of-a-compact-group.md), for the conjugation into $\mathrm{GL}_n(\mathcal{O}_\lambda)$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("par un argument standard").
- R. Brauer, On the representation of a group of order g in the field of g-th roots of unity, Amer. J. Math. 67 (1945),
  461–471, as cited on the page of Brauer's splitting field theorem; not read for this page.
