# Algebraization of proper closed formal subschemes

Let $A$ be a [noetherian adic ring](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md),
and let $I$ be an ideal of definition.
Put $Y = \operatorname{Spec} A$, $Y' = \operatorname{Spec}(A/I)$ and
$\hat Y = \operatorname{Spf} A$. Let $f : X \to Y$ be separated and of finite
type, put $X' = f^{-1}(Y')$, and let $\hat X = X_{/X'}$ be the formal
completion of $X$ along $X'$.

Completion gives a bijection

$$
Z \longmapsto \hat Z = Z_{/(Z \cap X')}
$$

from the set of closed subschemes $Z$ of $X$ proper over $Y$ to the set of
closed formal subschemes of $\hat X$ proper over $\hat Y$.

## Depends on

- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)

## Proof depends on

None.

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define the formal spectrum $\operatorname{Spf} A$ of a noetherian adic ring $A$ (EGA I, 10.1.2).
3. Define formal completion along a closed subset (EGA I, 10.8).
4. Define coherent modules on formal schemes (EGA I, chapter I, §10).
5. Define closed formal subschemes (EGA I, 10.14.2).
6. Define proper morphisms of formal schemes (EGA III, (3.4.1)).
7. Prove that for coherent $\mathcal O_X$-modules $\mathcal F$ and $\mathcal G$ whose supports meet in a set proper over $Y$, completion $\operatorname{Hom}_{\mathcal O_X}(\mathcal F, \mathcal G) \to \operatorname{Hom}_{\mathcal O_{\hat X}}(\hat{\mathcal F}, \hat{\mathcal G})$ is bijective (EGA III, Corollaire (5.1.3), p. 149).
8. Prove that completion is an equivalence between coherent modules on $X$ with support proper over $Y$ and coherent modules on $\hat X$ with support proper over $\hat Y$ (EGA III, Théorème (5.1.4) and Corollaire (5.1.6)).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math.
  IHÉS 11 (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  Corollaire (5.1.8), p. 151; Corollaire (5.1.3), Théorème (5.1.4) and
  Corollaire (5.1.6).
- A. Grothendieck and J. Dieudonné, "Éléments de géométrie algébrique I.
  Le langage des schémas", Publ. Math. IHÉS 4 (1960), 5–228,
  <http://www.numdam.org/item?id=PMIHES_1960__4__5_0>: chapter 0, §7;
  chapter I, 10.8 and 10.14.2, 10.14.7.
