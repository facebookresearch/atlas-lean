# Extensions of algebraizable coherent modules

Let $A$ be a [noetherian adic ring](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md), $I$ an ideal of definition of $A$,
$Y = \operatorname{Spec} A$, $Y' = \operatorname{Spec}(A/I)$ and
$\hat Y = \operatorname{Spf} A$. Let $f : X \to Y$ be separated and of finite type,
$X' = f^{-1}(Y')$ and $\hat X = X_{/X'}$ the formal completion of $X$ along
$X'$.

A coherent $\mathcal O_{\hat X}$-module $\mathcal E$ is algebraizable if there
is a coherent $\mathcal O_X$-module $\mathcal B$ with support proper over $Y$
and an isomorphism $\hat{\mathcal B} \cong \mathcal E$, where
$\hat{\mathcal B}$ denotes its completion along $X'$.

For an exact sequence

$$
0 \longrightarrow \mathcal H \longrightarrow \mathcal F
\longrightarrow \mathcal G \longrightarrow 0
$$

of coherent $\mathcal O_{\hat X}$-modules, if $\mathcal G$ and
$\mathcal H$ are algebraizable, then $\mathcal F$ is algebraizable.

## Depends on

- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)

## Proof depends on

None.

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define the formal spectrum $\operatorname{Spf} A$ of a noetherian adic ring $A$ (EGA I, 10.1.2).
3. Define formal completion along a closed subset (EGA I, 10.8).
4. Define coherent modules on formal schemes (EGA I, chapter I, §10).
5. Prove that for coherent $\mathcal O_X$-modules $\mathcal B$ and $\mathcal C$ with supports proper over $Y$, the canonical map $\operatorname{Ext}^{1}_{\mathcal O_X}(X;\mathcal B,\mathcal C) \to \operatorname{Ext}^{1}_{\mathcal O_{\hat X}}(\hat X;\hat{\mathcal B},\hat{\mathcal C})$ is an isomorphism of $A$-modules (EGA III, (4.5.2)).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math. IHÉS 11
  (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  Lemme (5.3.1), p. 154; (5.2.1); (4.5.2); chapter 0, (12.3.2).
