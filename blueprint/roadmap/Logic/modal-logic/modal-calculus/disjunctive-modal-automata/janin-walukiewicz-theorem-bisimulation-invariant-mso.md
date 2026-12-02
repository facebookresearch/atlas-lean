# Janin–Walukiewicz theorem: the μ-calculus is the bisimulation-invariant fragment of MSO

Van Benthem's theorem identifies basic modal logic with the bisimulation-invariant part of first-order logic; Janin and Walukiewicz proved the same for the modal μ-calculus and monadic second-order logic.

Monadic second-order logic (MSO) over transition graphs extends first-order logic over the edge relations and the propositional predicates with quantification over sets of states. Every μ-calculus formula translates into an MSO formula with one free variable defining the same states, for example by translating $\nu Z.\varphi$ at $x$ as $\exists Z\,\big(\forall y\,(Z(y) \to \varphi[y]) \wedge Z(x)\big)$; the translation is invariant under [bisimulation](../../bisimulation/bisimulation.md). An MSO formula $\varphi(x)$ is *bisimulation invariant* if it holds at bisimilar states of any two transition systems alike.

**Theorem (Janin and Walukiewicz).** Every bisimulation-invariant MSO formula with one free variable is equivalent to a formula of the modal μ-calculus. Hence the modal μ-calculus is exactly the bisimulation-invariant fragment of MSO over transition systems.

The proof uses the ω-expansion of a rooted model: its unravelling into a tree in which every successor is copied infinitely often. A bisimulation-invariant MSO formula keeps its truth value at the root of the ω-expansion, and on trees MSO is captured by automata whose transitions are first-order conditions, with inequalities, on the successors; on ω-expanded trees the inequalities are redundant and these conditions collapse to the modal transition conditions of modal automata, which have the power of the μ-calculus, like [μ-automata](mu-automata-are-equivalent-to-the-mu-calculus.md).

The theorem concerns all transition systems. Van Benthem's theorem also holds relative to finite models; whether the Janin–Walukiewicz theorem does is presented as open in the handbook account.

## Depends on

- [Bisimulation](../../bisimulation/bisimulation.md)
- [Van Benthem's characterization theorem](../../bisimulation/van-benthem-characterisation.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)

## Proof depends on

- [μ-automata have the expressive power of the modal μ-calculus](mu-automata-are-equivalent-to-the-mu-calculus.md)
- [Bisimulation](../../bisimulation/bisimulation.md)
- [Van Benthem's characterization theorem](../../bisimulation/van-benthem-characterisation.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)

## Expansion

Needs a page for MSO over transition systems (multi-relation structures), the ω-expansion construction and its bisimilarity with the original model, and Walukiewicz's automata characterization of MSO on trees of arbitrary branching. The primary CONCUR 1996 paper could not be opened; the handbook chapter settles the statement.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 8.1 (translation of the μ-calculus into bisimulation-invariant MSO, Theorem 8.1 credited to Janin and Walukiewicz's CONCUR 1996 paper, the ω-expansion proof sketch via modal automata, and the finite-model question).
