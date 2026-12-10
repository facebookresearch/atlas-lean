# Fpqc descent for quasi-coherent sheaves

For every fpqc covering $\mathcal{U} = \{\varphi_i \colon U_i \to S\}_{i \in I}$ of a scheme $S$, every descent datum for quasi-coherent sheaves relative to $\mathcal{U}$ is effective, and pullback yields an equivalence between $\mathrm{QCoh}(\mathcal{O}_S)$ and the category of descent data relative to $\mathcal{U}$.

Let $S$ be a scheme and let $\mathcal{U} = \{\varphi_i \colon U_i \to S\}_{i \in I}$ be an fpqc covering of $S$. Consider the canonical pullback functor

$$\Phi_{\mathcal{U}} \colon \mathrm{QCoh}(\mathcal{O}_S) \longrightarrow \mathrm{DD}_{\mathrm{QCoh}}(\mathcal{U}), \qquad \mathcal{F} \longmapsto (\varphi_i^* \mathcal{F}, \mathrm{can}_{ij}).$$

**Theorem (Fpqc descent for quasi-coherent sheaves).** The functor $\Phi_{\mathcal{U}}$ is an equivalence of categories.

**Descent of morphisms.** $\Phi_{\mathcal{U}}$ is fully faithful: for any two quasi-coherent $\mathcal{O}_S$-modules $\mathcal{F}$ and $\mathcal{G}$, the sequence

$$0 \longrightarrow \operatorname{Hom}_{\mathcal{O}_S}(\mathcal{F}, \mathcal{G}) \longrightarrow \prod_{i \in I} \operatorname{Hom}_{\mathcal{O}_{U_i}}(\varphi_i^* \mathcal{F}, \varphi_i^* \mathcal{G}) \rightrightarrows \prod_{i, j \in I} \operatorname{Hom}_{\mathcal{O}_{U_i \times_S U_j}}(\mathrm{pr}_0^* \varphi_i^* \mathcal{F}, \mathrm{pr}_1^* \varphi_j^* \mathcal{G})$$

is exact (an equalizer).

**Effectivity of descent.** Every descent datum $(\mathcal{F}_i, \varphi_{ij})$ of quasi-coherent sheaves relative to $\mathcal{U}$ is effective.

In particular, the fibered category of quasi-coherent sheaves over the big fpqc site of schemes is a stack. The proof reduces via Zariski refinement on an affine cover of $S$ to standard affine fpqc coverings $\operatorname{Spec}(A) \to \operatorname{Spec}(R)$, where it follows from faithfully flat descent for modules.

## Depends on

- [Descent datum for quasi-coherent sheaves](descent-datum-for-quasi-coherent-sheaves.md)
- [Faithfully flat descent for modules](faithfully-flat-descent-for-modules.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)

## Proof depends on

- [Descent datum for quasi-coherent sheaves](descent-datum-for-quasi-coherent-sheaves.md)
- [Faithfully flat descent for modules](faithfully-flat-descent-for-modules.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Proposition ([Tag 023T](https://stacks.math.columbia.edu/tag/023T)) and Lemma ([Tag 023E](https://stacks.math.columbia.edu/tag/023E)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Theorem 4.23, pp. 84–85.
