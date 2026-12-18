# Grothendieck's existence theorem in the quasi-projective case

Let $A$ be a [noetherian adic ring](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md), $I$ an ideal of definition of $A$,
$Y = \operatorname{Spec} A$, $Y' = \operatorname{Spec}(A/I)$ and
$\hat Y = \operatorname{Spf} A$. Let $f : X \to Y$ be quasi-projective,
$X' = f^{-1}(Y')$ and $\hat X = X_{/X'}$ the formal completion of $X$ along
$X'$.

A coherent $\mathcal O_{\hat X}$-module $\mathcal E$ is algebraizable if there
is a coherent $\mathcal O_X$-module $\mathcal B$ with support proper over $Y$
and an isomorphism $\hat{\mathcal B} \cong \mathcal E$, where
$\hat{\mathcal B}$ denotes its completion along $X'$.

Let $\mathcal F'$ be a coherent $\mathcal O_{\hat X}$-module with support
$T' \subseteq X'$ proper over $\hat Y$: there is a closed subscheme of $X'$
with underlying space $T'$ whose induced morphism to $Y'$ is proper. Then
$\mathcal F'$ is algebraizable.

## Depends on

- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)

## Proof depends on

- [Existence theorem for projective morphisms](existence-theorem-for-projective-morphisms.md)

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define the formal spectrum $\operatorname{Spf} A$ of a noetherian adic ring $A$ (EGA I, 10.1.2).
3. Define formal completion along a closed subset (EGA I, 10.8).
4. Define coherent modules on formal schemes (EGA I, chapter I, §10).
5. Define quasi-projective morphisms (EGA II, 5.3).
6. Prove that if $h : T \to Y$ is proper and $V \subseteq T$ is an open subset containing $h^{-1}(Y')$, then $V = T$ (EGA III, Lemme (5.1.3.1), p. 150).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math. IHÉS 11
  (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  (5.2.6), pp. 153–154; (5.2.1); Lemme (5.1.3.1).
