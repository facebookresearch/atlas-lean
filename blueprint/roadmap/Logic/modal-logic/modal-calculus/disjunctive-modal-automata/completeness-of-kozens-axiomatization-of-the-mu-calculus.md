# Walukiewicz: completeness of Kozen's axiomatization of the μ-calculus

Kozen's natural axiom system for the modal μ-calculus is complete, and the proof goes through disjunctive normal form.

Kozen's system consists of the axioms and rules of the minimal multimodal logic $\mathsf{K}$, the fixpoint axiom $\varphi(\mu X.\varphi(X)) \to \mu X.\varphi(X)$, and the [Park induction](../mu-induction.md) rule: from $\varphi(\psi) \to \psi$ infer $\mu X.\varphi(X) \to \psi$. The dual axiom $\nu X.\varphi(X) \to \varphi(\nu X.\varphi(X))$ and the dual rule for greatest fixpoints are derivable.

**Theorem (Walukiewicz).** Kozen's axiomatization is complete for the modal μ-calculus: every valid formula is provable.

Kozen proved completeness for the aconjunctive fragment, and completeness of the full system remained open for more than a decade. Walukiewicz's proof uses [automaton normal form](cover-modality-and-disjunctive-mu-formulas.md): it is comparatively direct to show, using tableaux, that a consistent formula in normal form has a model, and the hard part is to show that every closed formula is provably equivalent, inside the axiom system, to a formula in normal form, which is done with games on infinite tableaux. The proof thus internalizes the automata-theoretic satisfiability proof in the deductive system.

Valid principles such as $\mu X.\mu Y.\varphi(X, Y) \leftrightarrow \mu X.\varphi(X, X)$ and Niwiński's $\mu X.\nu Y.\varphi(X, Y) \to \nu Y.\mu X.\varphi(X, Y)$ are therefore provable, though their derivations from the axioms are far from obvious.

## Depends on

- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [Park induction](../mu-induction.md)

## Proof depends on

- [Every μ-calculus formula is equivalent to a disjunctive formula](disjunctive-normal-form-theorem-for-the-mu-calculus.md)
- [Satisfiability of disjunctive μ-calculus formulas reduces to fixpoint-free formulas](satisfiability-of-disjunctive-mu-formulas-is-linear.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [Park induction](../mu-induction.md)

## Expansion

Needs a page stating Kozen's proof system formally (multimodal $\mathsf{K}$ plus the fixpoint axiom and rule) and, for the proof, the provable equivalence of every formula with its normal form and the model construction for consistent normal-form formulas; the primary journal article (Information and Computation 157, 2000) could not be opened and is cited through the handbook chapter.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 6 (Kozen's axiomatization, the aconjunctive fragment, Walukiewicz's completeness proof via automaton normal form and games on infinite tableaux, and the valid fixpoint principles).
