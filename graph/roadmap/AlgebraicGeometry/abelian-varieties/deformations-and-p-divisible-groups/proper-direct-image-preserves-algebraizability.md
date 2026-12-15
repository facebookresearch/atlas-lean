# Proper direct images preserve algebraizability

Let $A$ be a [noetherian adic ring](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md), $I$ an ideal of definition of $A$,
$Y = \operatorname{Spec} A$, $Y' = \operatorname{Spec}(A/I)$ and
$\hat Y = \operatorname{Spf} A$. Let $f : X \to Y$ be of finite type,
$h : Z \to Y$ a morphism of finite type and $g : Z \to X$ a proper
$Y$-morphism. Put $X' = f^{-1}(Y')$ and $Z' = h^{-1}(Y')$. Let
$\hat X = X_{/X'}$ and $\hat Z = Z_{/Z'}$ be the formal completions and
$\hat g : \hat Z \to \hat X$ the induced morphism.

For $W = X$ or $W = Z$, a coherent $\mathcal O_{\hat W}$-module
$\mathcal E$ is algebraizable if there is a coherent
$\mathcal O_W$-module $\mathcal B$ with support proper over $Y$ and an
isomorphism $\hat{\mathcal B} \cong \mathcal E$, where
$\hat{\mathcal B}$ is its completion along $W' = W \times_Y Y'$.

For every algebraizable $\mathcal O_{\hat Z}$-module $\mathcal F'$, the
direct image $\hat g_*(\mathcal F')$ is an algebraizable
$\mathcal O_{\hat X}$-module.

## Depends on

- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)

## Proof depends on

- [First comparison theorem for coherent cohomology and completion](first-comparison-theorem-for-coherent-cohomology-and-completion.md)

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define the formal spectrum $\operatorname{Spf} A$ of a noetherian adic ring $A$ (EGA I, 10.1.2).
3. Define formal completion along a closed subset (EGA I, 10.8).
4. Define coherent modules on formal schemes (EGA I, chapter I, §10).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math. IHÉS 11
  (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  Lemme (5.3.3), p. 154; (5.2.1); first comparison theorem (4.1.5).
