# Uniform interpolation for the modal μ-calculus

The modal μ-calculus has uniform interpolation, a strong form of Craig interpolation that most common temporal logics lack.

A logic has the *Craig interpolation property* if whenever $\varphi \to \psi$ is valid there is a formula $\chi$ using only the atomic symbols common to $\varphi$ and $\psi$ with $\varphi \to \chi$ and $\chi \to \psi$ valid. It has *uniform interpolation* if $\chi$ can be found from one of $\varphi$, $\psi$ and the common language alone: for each formula $\varphi$ and each symbol to be omitted there is a strongest implicate of $\varphi$ in the smaller language, and dually a weakest implicant.

**Theorem (D'Agostino and Hollenberg).** The modal μ-calculus has uniform interpolation, and hence Craig interpolation. For a sentence $\varphi$ and a propositional letter $P$, the strongest implicate $\tilde\exists P.\varphi$ of $\varphi$ in the language without $P$ is a μ-calculus formula, and a rooted structure satisfies $\tilde\exists P.\varphi$ if and only if some bisimilar rooted structure over the vocabulary without $P$ satisfies $\varphi$ for some interpretation of $P$. The same holds for omitting an action label.

The construction translates $\varphi$ into MSO, quantifies $P$ existentially in MSO, and translates back into the μ-calculus using the construction behind the [Janin–Walukiewicz theorem](janin-walukiewicz-theorem-bisimulation-invariant-mso.md), which is true in a rooted structure exactly when its ω-expansion satisfies the quantified sentence. The same techniques yield a Lyndon theorem: a sentence monotone in a letter $P$ is equivalent to one in which $P$ occurs only positively. Bisimulation quantifiers $\tilde\exists$ added to basic modal logic do not reach the μ-calculus, but added to propositional dynamic logic they give exactly the μ-calculus.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Bisimulation](../../bisimulation/bisimulation.md)

## Proof depends on

- [Janin–Walukiewicz theorem: the μ-calculus is the bisimulation-invariant fragment of MSO](janin-walukiewicz-theorem-bisimulation-invariant-mso.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Bisimulation](../../bisimulation/bisimulation.md)

## Expansion

Separate pages are needed for Craig and uniform interpolation as properties of a logic, for bisimulation quantifiers, for the Lyndon theorem and for the PDL expressiveness result. The primary source (D'Agostino and Hollenberg, Journal of Symbolic Logic, 2000) could not be opened and is cited through the handbook chapter.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 8.3 (Craig and uniform interpolation, the result of D'Agostino and Hollenberg, the construction of $\tilde\exists P.\varphi$ via MSO and the Janin–Walukiewicz construction, bisimulation quantifiers, the action-label case, the Lyndon theorem, and expressiveness of bisimulation quantifiers over modal logic and PDL).
