# Annihilation of the kernel and cokernel of the completion adjunction map

Let $X$ be a noetherian scheme, $X' \subseteq X$ a closed subset and
$f : Z \to X$ a proper morphism. Put $Z' = f^{-1}(X')$. Let
$\hat X = X_{/X'}$ and $\hat Z = Z_{/Z'}$ be the formal completions and
$\hat f : \hat Z \to \hat X$ the induced morphism. Let
$\mathcal M \subseteq \mathcal O_X$ be a coherent ideal and put

$$
U = X \setminus \operatorname{Supp}(\mathcal O_X/\mathcal M).
$$

Suppose that $f^{-1}(U) \to U$ is an isomorphism. For every coherent
$\mathcal O_{\hat X}$-module $\mathcal F$, there is an integer $n > 0$
such that the kernel and cokernel of the canonical adjunction homomorphism

$$
\rho_{\mathcal F} : \mathcal F \longrightarrow
\hat f_*\bigl(\hat f^*(\mathcal F)\bigr)
$$

are annihilated by $\hat{\mathcal M}^{\,n}$, where
$\hat{\mathcal M}$ is the completion of $\mathcal M$ along $X'$.

## Depends on

None.

## Proof depends on

- [First comparison theorem for coherent cohomology and completion](first-comparison-theorem-for-coherent-cohomology-and-completion.md)

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define formal completion along a closed subset (EGA I, 10.8).
3. Define coherent modules on formal schemes (EGA I, chapter I, §10).
4. Prove that when $X = \operatorname{Spec} B$ for a noetherian adic ring $B$ and $X' = V(\mathfrak K)$ for an ideal of definition $\mathfrak K$ of $B$, completion $\operatorname{Hom}_{\mathcal O_X}(\mathcal F, \mathcal G) \to \operatorname{Hom}_{\mathcal O_{\hat X}}(\hat{\mathcal F}, \hat{\mathcal G})$ is bijective for coherent $\mathcal O_X$-modules $\mathcal F$ and $\mathcal G$ (EGA III, Corollaire (5.1.3), p. 149).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math. IHÉS 11
  (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  Lemme (5.3.4), pp. 154–155; first comparison theorem (4.1.5); (5.1.3).
