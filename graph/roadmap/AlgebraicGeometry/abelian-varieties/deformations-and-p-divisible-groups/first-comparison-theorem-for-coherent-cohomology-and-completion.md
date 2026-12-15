# First comparison theorem for coherent cohomology and completion

Let $f : X \to Y$ be a proper morphism of noetherian preschemes, let $Y'$ be a
closed subset of $Y$, and put $X' = f^{-1}(Y')$. Write $\hat Y = Y_{/Y'}$ and
$\hat X = X_{/X'}$ for the formal completions and $\hat f : \hat X \to \hat Y$
for the induced morphism. Let $\mathcal F$ be a coherent $\mathcal O_X$-module,
and write $\hat{\mathcal F} = \mathcal F_{/X'}$ for its completion.

Choose a coherent ideal $\mathcal J \subseteq \mathcal O_Y$ with
$\operatorname{Supp}(\mathcal O_Y/\mathcal J) = Y'$, put
$\mathcal K = f^*(\mathcal J)\mathcal O_X$, and, for every integer $k \ge 0$, put

$$
\mathcal F_k = \mathcal F \otimes_{\mathcal O_Y}
(\mathcal O_Y/\mathcal J^{k+1})
= \mathcal F/\mathcal K^{k+1}\mathcal F.
$$

Let $i : \hat X \to X$ and $j : \hat Y \to Y$ be the canonical morphisms of
ringed spaces. For every integer $n \ge 0$, write
$(R^n f_*\mathcal F)^{\wedge}$ for the completion of $R^n f_*\mathcal F$
along $Y'$. The canonical maps are

$$
\varphi_n :
(R^n f_*\mathcal F)^{\wedge}
\longrightarrow \varprojlim_k R^n f_*(\mathcal F_k),
$$

induced by the quotient maps $\mathcal F \to \mathcal F_k$,

$$
\psi_n :
R^n\hat f_*(\hat{\mathcal F})
\longrightarrow \varprojlim_k R^n f_*(\mathcal F_k),
$$

induced by the reduction maps from $\hat{\mathcal F}$, and

$$
\rho_n :
(R^n f_*\mathcal F)^{\wedge}
= j^*(R^n f_*\mathcal F)
\longrightarrow
R^n\hat f_*(i^*\mathcal F)
= R^n\hat f_*(\hat{\mathcal F}),
$$

the comparison map for the canonical morphisms of ringed spaces.

Then $R^n\hat f_*(\hat{\mathcal F})$ is a coherent $\mathcal O_{\hat Y}$-module,
and $\varphi_n$, $\psi_n$ and $\rho_n$ are topological isomorphisms.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Define formal schemes (EGA I, chapter I, §10).
2. Define formal completion along a closed subset (EGA I, 10.8).
3. Define coherent modules on formal schemes (EGA I, chapter I, §10).
4. Define the completion $\hat{\mathcal F}$ of a coherent $\mathcal O_X$-module along a closed subset (EGA I, 10.8.4 and 10.8.8).
5. Prove that when $Y = \operatorname{Spec} A$ with $A$ noetherian and $\mathcal J$ is the ideal sheaf of an ideal $\mathfrak I$ of $A$, the canonical maps $(H^n(X, \mathcal F))^{\wedge} \to \varprojlim_k H^n(X, \mathcal F_k)$ and $H^n(\hat X, \hat{\mathcal F}) \to \varprojlim_k H^n(X, \mathcal F_k)$ are isomorphisms, the first completion being for the $\mathfrak I$-preadic topology (EGA III, Corollaire (4.1.7), p. 125).
6. Prove that $R^n f_*\mathcal F$ is a coherent $\mathcal O_Y$-module for $f$ proper and $\mathcal F$ coherent (EGA III, Théorème (3.2.1)).
7. Prove that the diagram (4.1.4.2) commutes, that is, $\varphi_n = \psi_n \circ \rho_n$ (EGA III, (4.1.4), p. 124).

## Sources

- A. Grothendieck (with J. Dieudonné), "Éléments de géométrie algébrique III.
  Étude cohomologique des faisceaux cohérents, première partie", Publ. Math.
  IHÉS 11 (1961), 5–167, <http://www.numdam.org/item?id=PMIHES_1961__11__5_0>:
  (4.1.1)–(4.1.4), pp. 123–124; Théorème (4.1.5), p. 125; Corollaire (4.1.7)
  and (4.1.8), pp. 125–128.
- A. Grothendieck and J. Dieudonné, "Éléments de géométrie algébrique I.
  Le langage des schémas", Publ. Math. IHÉS 4 (1960), 5–228,
  <http://www.numdam.org/item?id=PMIHES_1960__4__5_0>: chapter I, §10,
  especially 10.8.
