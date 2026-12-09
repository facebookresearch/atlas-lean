# Satisfiability of disjunctive μ-calculus formulas reduces to fixpoint-free formulas

For disjunctive formulas the fixpoints play no role in satisfiability: unfolding least fixpoints to false and greatest fixpoints to true preserves satisfiability, which makes the problem solvable in linear time.

**Theorem (Janin and Walukiewicz).** Let $\alpha$ be a closed [disjunctive formula](cover-modality-and-disjunctive-mu-formulas.md) and let $\beta$ be obtained from $\alpha$ by replacing every occurrence of a variable bound by $\mu$ with $\bot$ and every occurrence of a variable bound by $\nu$ with $\top$. Then $\alpha$ is satisfiable if and only if $\beta$ is satisfiable. Consequently, satisfiability of disjunctive formulas can be decided in time linear in their size.

The forward direction is an induction on $\alpha$. For the converse, a minimal consistent marking of a tableau for $\beta$ in some model is used to build a regular model together with a consistent marking of a tableau for $\alpha$ in which no least fixpoint variable is regenerated along any path. The ordinal-approximation argument behind it: if $\mu X.\psi$ holds at the root, choose a model and the least approximation ordinal; a descendant labelled again with the same formula would satisfy a smaller approximation, a contradiction, so a model exists in which the fixpoint is never unfolded, which is also a model of $\psi(\bot)$. Because in a disjunctive formula every modal successor is labelled by a single formula, there is no interaction between conjuncts to disturb this argument. Unfolding greatest fixpoints into back edges in the same tableau also yields finite models, giving the finite model property for disjunctive formulas.

The linear bound is in the size of the disjunctive formula. For arbitrary formulas satisfiability is EXPTIME-complete, so the bound does not transfer to them.

## Depends on

- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Proof depends on

- [The cover construction and disjunctive formulas of the modal μ-calculus](cover-modality-and-disjunctive-mu-formulas.md)

## Expansion

The proof needs pages for tableaux and markings of μ-calculus formulas and for ordinal approximations of fixpoints (signatures); the finite model property for disjunctive formulas is a separate result.

## Sources

- D. Janin and I. Walukiewicz, "Automata for the modal μ-calculus and related results", MFCS 1995, LNCS 969, 552–562; read in the extended version, BRICS Report RS-95-27 ([doi:10.7146/brics.v2i27.19929](https://doi.org/10.7146/brics.v2i27.19929), [PDF](https://www.brics.dk/RS/95/27/BRICS-RS-95-27.pdf)), whose numbering is cited here: Section 1 (satisfiability of arbitrary formulas is EXPTIME-complete); Section 4, Theorem 4.6 (reduction to the fixpoint-free formula) with its proof and Corollary 4.7 (linear-time satisfiability).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 5.4, discussion after Proposition 5.4 (tableaux for anf formulas, the least-ordinal argument, linear-time satisfiability and the finite model property, attributed to Walukiewicz and to Janin–Walukiewicz).
