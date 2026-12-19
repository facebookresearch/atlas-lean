# Benton: linear/non-linear models of intuitionistic linear logic

A linear/non-linear (LNL) model is a symmetric monoidal adjunction from a cartesian closed category to a symmetric monoidal closed one. The comonad it induces interprets the exponential, and the mixed LNL term calculus is sound for such models.

**Theorem (Benton, 1995).** An LNL model consists of a symmetric monoidal closed category $(\mathcal{L}, \otimes, I, \multimap)$, a cartesian closed category $(\mathcal{C}, \times, 1, \to)$, and a symmetric monoidal adjunction $F \dashv G$ with $F : \mathcal{C} \to \mathcal{L}$, where $(F, m)$ is a symmetric monoidal functor whose structure maps $m_{X,Y} : FX \otimes FY \to F(X \times Y)$ and $m_1 : I \to F1$ are isomorphisms (so $F$ is strong monoidal), and unit and counit are monoidal natural transformations. For the multiplicative–exponential fragment (connectives $\otimes, I, \multimap, !$):

(i) The comonad $! = F G$ on $\mathcal{L}$ is a linear exponential comonad: a symmetric monoidal comonad such that each free coalgebra $!A$ carries a commutative comonoid structure $!A \to I$, $!A \to\, !A \otimes\, !A$ (obtained from $F$ applied to the diagonal and terminal maps of $\mathcal{C}$) that is coherent with the comonad structure. Hence $(\mathcal{L}, !)$ is a linear category, and the interpretation of intuitionistic linear logic in linear categories applies.

(ii) Conversely, let $(\mathcal{L}, !)$ be a linear category and let $\mathcal{L}^!$ be the Eilenberg–Moore category of $!$-coalgebras. Then $\mathcal{L}^!$ has finite products, given on coalgebras by $\otimes$ and $I$, and the forgetful functor $U : \mathcal{L}^! \to \mathcal{L}$ and the cofree functor $A \mapsto (!A, \delta_A)$ form a symmetric monoidal adjunction $U \dashv \mathrm{Cofree}$ with $U \circ \mathrm{Cofree} = \,!$. This is an LNL model exactly when $\mathcal{L}^!$ is moreover cartesian closed; cartesian closure of $\mathcal{L}^!$ is an additional hypothesis and does not follow from $\mathcal{L}$ being symmetric monoidal closed.

(iii) The LNL term calculus, with judgements $\Theta \vdash_{\mathcal{C}} s : X$ and $\Theta ; \Gamma \vdash_{\mathcal{L}} e : A$ (non-linear context $\Theta$, linear context $\Gamma$) and type formers $F$ and $G$ connecting the two sides, is sound for LNL models: provably equal terms receive equal interpretations in every LNL model.

## Expansion

For (i), the comonad structure of $FG$ comes from the adjunction: counit $\varepsilon$ and comultiplication $F \eta G$. The monoidal structure of the comonad comes from the monoidal structure of $F$ and $G$; here strength of $F$ is used to turn $m$ around. The comonoid on $FGA$ is $F$ applied to the diagonal $GA \to GA \times GA$ and to the terminal map $GA \to 1$, composed with $m^{-1}$. Coherence follows from naturality and monoidality of the unit and counit. For (ii), one checks that $\otimes$ of two coalgebras is their categorical product in $\mathcal{L}^!$, using the comonoid structure, and that the cofree adjunction is monoidal. Cartesian closure has to be assumed separately or proved from extra structure on $\mathcal{L}$; the co-Kleisli category is a different construction and needs additive products in $\mathcal{L}$ to be cartesian. Part (iii) is an induction on derivations of the LNL calculus, interpreting the $\mathcal{C}$-judgements in $\mathcal{C}$, the $\mathcal{L}$-judgements in $\mathcal{L}$ with $\Theta$ entering through $F$, and the $F$ and $G$ rules through the adjunction.

The additive connectives of full intuitionistic linear logic need finite products and coproducts in $\mathcal{L}$. They are not covered by the statement above.

Key unstated prerequisites needed before this node is ready for formalization:

- Symmetric monoidal (closed) categories, cartesian closed categories, symmetric monoidal functors and monoidal natural transformations.
- Linear exponential comonads and linear categories in the sense used by Benton, Bierman, de Paiva and Hyland.
- Eilenberg–Moore coalgebras of a comonad and the cofree adjunction.
- The LNL term calculus with its two kinds of judgement and its equational theory.

## Depends on

- [Monoidal closed category](../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Proof depends on

- [Monoidal closed category](../../../CategoryTheory/monoidal-categories/monoidal-closed-category.md)

## Sources

- P. N. Benton, "A mixed linear and non-linear logic: proofs, terms and models", *Computer Science Logic (CSL '94)*, Lecture Notes in Computer Science 933, Springer, 1995, 121–135, [https://doi.org/10.1007/BFb0022251](https://doi.org/10.1007/BFb0022251) (the definition of LNL models, the comparison with linear categories via the induced comonad and the category of coalgebras, and the LNL term calculus with its soundness).
