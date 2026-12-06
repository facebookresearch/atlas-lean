# Strong completeness for arbitrary languages

Let $L$ be a first-order language whose
function symbols live in universe $u$ and relation symbols in universe $v$, with no restriction
on the number of symbols. Let $S$ be a set of formulas of $L$ and $\varphi$ a formula of $L$,
all with free variables in $\mathbb{N}$. If for every $L$-structure $M$ with carrier in
universe $\max(u, v)$ and every assignment $e : \mathbb{N} \to M$ under which all formulas of
$S$ hold, $\varphi$ also holds under $e$, then $\varphi$ is provable from $S$.

## Sources

- [`Cslib.Logic.FOL.provable_of_entails_general`](https://github.com/facebookresearch/atlas-lean/blob/cea07bb7e6be6836c82c7ec09c0f8c3d71703f45/CSLibExt/Logics/FirstOrder/CompletenessUncountable.lean#L797-L804), the exact formal statement and proof.
- H.-D. Ebbinghaus, J. Flum, and W. Thomas, *Mathematical Logic*, 2nd ed., Springer 1994, Chapter V, introduction, p. 75: if $\Phi \models \varphi$ then $\Phi \vdash \varphi$ in their sequent calculus, obtained, as here, from the satisfiability of every consistent set of formulas; the chapter covers arbitrary symbol sets.
- L. Henkin, *The completeness of the first-order functional calculus*, J. Symbolic Logic 14, 1949, 159-166: Corollary 1, that every valid formula is provable, which is the case of an empty set $S$, obtained from the Theorem on consistent sets of closed formulas.
