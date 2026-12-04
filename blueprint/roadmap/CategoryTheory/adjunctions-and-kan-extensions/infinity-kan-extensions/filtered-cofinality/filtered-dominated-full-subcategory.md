# A full subcategory with target maps has filtered comma categories

Let $\mathcal C$ be a filtered infinity-category and $\mathcal D\subseteq\mathcal C$ a full subcategory. Suppose that every $c\in\mathcal C$ admits an arrow $c\to d$ with $d\in\mathcal D$. For every $c$, the comma infinity-category

$$
\mathcal D_{c/}=\mathcal D\times_{\mathcal C}\mathcal C_{c/}
$$

is filtered. Its objects are arrows from $c$ to objects of $\mathcal D$.

## Proof sketch

A finite diagram $K\to\mathcal D_{c/}$ corresponds to a diagram $\Delta^0\star K\to\mathcal C$ with initial vertex $c$ and all other vertices in $\mathcal D$. Filteredness extends it to a cocone with final vertex $c'$. Choose $c'\to d$ with $d\in\mathcal D$ and extend the coherent cocone to have final vertex $d$. Fullness places the resulting diagram in $\mathcal D_{c/}$, with the stated comma orientation.

## Depends on

- [kappa filtered infinity category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-filtered-infinity-category.md)
- [cone infinity category](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Lemma2.8 and complete join/cocone proof, p.2072.
