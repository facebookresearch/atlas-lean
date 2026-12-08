# Grothendieck–Witt of hyperbolic and metabolic categories

Let $(\mathcal C,Q)$ be a small Poincaré $\infty$-category. The functors $\operatorname{lag}$ and $\operatorname{can}$ induce inverse natural equivalences of spectra

$$
GW\bigl(\operatorname{Met}(\mathcal C,Q)\bigr)
\simeq GW\bigl(\operatorname{Hyp}(\mathcal C)\bigr).
$$

There is a canonical equivalence $GW\bigl(\operatorname{Hyp}(\mathcal C)\bigr)\simeq K(\mathcal C)$, where $K$ is connective K-theory of the given small stable category, without taking its idempotent completion first. The latter equivalence holds for any small stable $\mathcal C$, without a chosen Poincaré structure on it.

## Proof sketch

On the category of spans underlying the first hermitian Q-construction, set
$i(T)=[0\leftarrow T\to T]$ and $p([X\leftarrow W\to Y])=\operatorname{fib}(W\to X)$.
The hyperbolic refinement of $i$ factors through the metabolic category as $\operatorname{can}$; the refinement of $p$ restricts to $\operatorname{lag}$. The two split Poincaré–Verdier sequences in the resulting diamond give product decompositions after applying the additive functor $GW$. Under these decompositions the comparison is the identity on $GW(\mathcal C,Q)$ times $GW(\operatorname{lag})$, so $GW(\operatorname{lag})$ is an equivalence. The natural equivalence $\operatorname{lag}\circ\operatorname{can}\simeq\mathrm{id}$ makes $GW(\operatorname{can})$ its inverse.

The hermitian Q-construction commutes with $\operatorname{Hyp}$, and the space of Poincaré objects in a hyperbolic category is naturally the core of the original stable category. Thus the hyperbolic cobordism construction identifies with the span construction of $\mathcal C$, compatibly with the deloopings that give the spectral equivalence with $K(\mathcal C)$.

## Depends on

- [Poincaré infinity-categories](poincare-infinity-category.md)
- [Metabolic Poincaré categories](metabolic-poincare-category.md)
- [Hyperbolic Poincaré categories](hyperbolic-poincare-category.md)
- [The Grothendieck–Witt spectrum of a Poincaré category](grothendieck-witt-spectrum.md)
- [Connective K-theory of a small stable infinity-category](../algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/connective-k-theory-of-stable-categories.md)
- [The canonical hyperbolic-to-metabolic functor](canonical-hyperbolic-lagrangian.md)
- [The metabolic-to-hyperbolic Lagrangian functor](metabolic-lagrangian-hyperbolic-map.md)

## Proof depends on

- [The hermitian Q-construction](hermitian-q-construction.md)
- [Additivity of the Grothendieck–Witt spectrum](grothendieck-witt-additivity.md)

## Sources

- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity*](https://doi.org/10.4310/acta.2025.n235.n2.a1), *Acta Mathematica* **235** (2025), Example 2.3.3(ii)–(iii), Lemma 3.1.3, and Corollaries 3.1.4–3.1.5, 4.2.2, and 4.3.1 ([checked arXiv edition](https://arxiv.org/abs/2009.07224v5)).
- B. Calmès et al., [*Hermitian K-theory for stable infinity-categories I: Foundations*](https://doi.org/10.1007/s00029-022-00758-2), *Selecta Mathematica*, Proposition 2.2.5 for the core comparison and Construction 2.3.8 for the composite $\operatorname{lag}\circ\operatorname{can}\simeq\mathrm{id}$ ([checked arXiv edition](https://arxiv.org/abs/2009.07223)).
