# Algebraizability from the target, kernel and cokernel

Let $A$ be a [noetherian adic ring](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md), $I$ an ideal of definition of $A$,
$Y = \operatorname{Spec} A$, $Y' = \operatorname{Spec}(A/I)$ and
$\hat Y = \operatorname{Spf} A$. Let $f : X \to Y$ be of finite type,
$X' = f^{-1}(Y')$ and $\hat X = X_{/X'}$ the formal completion of $X$ along
$X'$.

A coherent $\mathcal O_{\hat X}$-module $\mathcal E$ is algebraizable if there
is a coherent $\mathcal O_X$-module $\mathcal B$ with support proper over $Y$
and an isomorphism $\hat{\mathcal B} \cong \mathcal E$, where
$\hat{\mathcal B}$ denotes its completion along $X'$.

Let $u : \mathcal F \to \mathcal G$ be a homomorphism of coherent
$\mathcal O_{\hat X}$-modules. If $\mathcal G$, $\ker(u)$ and
$\operatorname{coker}(u)$ are algebraizable, then $\mathcal F$ is
algebraizable.

## Depends on

- [Adically complete modules](../../../RingTheory/local-rings/adic-completion/adically-complete-module.md)

## Proof depends on

- [Extensions of algebraizable coherent modules](algebraizable-coherent-modules-extensions.md)

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define the formal spectrum $\operatorname{Spf} A$ of a noetherian adic ring $A$ (EGA I, 10.1.2).
3. Define formal completion along a closed subset (EGA I, 10.8).
4. Define coherent modules on formal schemes (EGA I, chapter I, §10).
5. Prove that the kernel, image and cokernel of a homomorphism between algebraizable coherent $\mathcal O_{\hat X}$-modules are algebraizable (EGA III, Lemme (5.2.2), p. 151).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math. IHÉS 11
  (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  Corollaire (5.3.2), p. 154; (5.2.1); Lemme (5.2.2).
