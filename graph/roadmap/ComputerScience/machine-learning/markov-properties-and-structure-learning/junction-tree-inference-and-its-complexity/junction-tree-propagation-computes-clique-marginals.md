# Lauritzen-Spiegelhalter: junction-tree propagation computes every clique marginal

On a junction tree of clique potentials whose product over separators represents a joint law, one inward and one outward pass of local messages make every clique potential equal to the marginal of its clique.

**Theorem (junction-tree propagation).** Let $V$ be a finite set of variables with finite value sets, let $T$ be a junction tree with node set the cliques $\mathcal C$ of a chordal graph and separators $S_{CD}=C\cap D$ on its edges, and let $\phi_C\ge0$ on $\mathcal X_C$ and $\phi_{S}>0$ on $\mathcal X_S$ satisfy

$$
p(x)=\frac{\prod_{C\in\mathcal C}\phi_C(x_C)}{\prod_{\{C,D\}\in T}\phi_{S_{CD}}(x_{S_{CD}})}
$$

for a probability mass function $p$ on $\mathcal X_V$. Choose a root and run the update $\phi^{\ast}_{S}=\sum_{x_{C\setminus S}}\phi_C$, $\phi_D\leftarrow\phi_D\,\phi^{\ast}_S/\phi_S$, $\phi_S\leftarrow\phi^{\ast}_S$ along each edge $C\to D$, first from the leaves to the root and then from the root to the leaves, with $0/0=0$. Afterwards $\phi_C(x_C)=p(x_C)$ for every clique $C$ and $\phi_S(x_S)=p(x_S)$ for every separator, and the displayed representation still holds. Entering evidence by multiplying potentials by indicators gives the unnormalized marginals $p(x_C,e)$.

## Expansion

Each update preserves the ratio of products, so the represented function is unchanged. After the inward pass the root potential is the marginal of the root clique, and the running-intersection property shows by induction that the outward pass makes each neighbour consistent and equal to its marginal. A good expansion adds pages for clique and separator potentials, the absorption step, the invariance of the represented function, and the consistency-implies-marginals lemma on junction trees.

## Depends on

- [Variable elimination is exact](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Moralization criterion](../the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Proof depends on

- [Variable elimination is exact](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq.md)
- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Moralization criterion](../the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)

## Sources

- S. L. Lauritzen, D. J. Spiegelhalter, *Local computations with probabilities on graphical structures and their application to expert systems*, Journal of the Royal Statistical Society Series B 50(2):157-194, 1988. Sections 5-7 (the junction tree and the propagation scheme). <https://doi.org/10.1111/j.2517-6161.1988.tb01721.x>
