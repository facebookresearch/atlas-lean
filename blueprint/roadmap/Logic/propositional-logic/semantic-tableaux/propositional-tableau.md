# Propositional semantic tableau

The calculus uses parsed formulas over any atom type,
with no biconditional constructor. `Formula.evalBool` evaluates them by Boolean truth tables,
with $\top$ true and $\bot$ false. This rule table determines the legal expansions:

| Premise | Rule | Conclusions in order |
| --- | --- | --- |
| $\neg\neg F$ | unary | $F$ |
| $\neg\top$ | unary | $\bot$ |
| $\neg\bot$ | unary | $\top$ |
| $F \wedge G$ | alpha | $F$, $G$ |
| $\neg(F \vee G)$ | alpha | $\neg F$, $\neg G$ |
| $\neg(F \to G)$ | alpha | $F$, $\neg G$ |
| $\neg(F \wedge G)$ | beta | $\neg F$, $\neg G$ |
| $F \vee G$ | beta | $F$, $G$ |
| $F \to G$ | beta | $\neg F$, $G$ |

No rule applies to a literal or to $\top$ or $\bot$. `Calculus.Step` selects a leaf and a premise
on its root-to-leaf path, including the leaf itself. It appends a unary conclusion as one child,
alpha conclusions as a chain, or beta conclusions as siblings, and records the premise at the old
leaf. `Calculus.IsTableau` starts with a chain listing the members of the input set in any order
without duplicates, then takes finitely many (possibly zero) legal steps. For the empty set the
initial chain is just the unlabelled root. `Calculus.IsLimit` takes the union of the labels and
records of an infinite sequence starting at a finite tableau and taking one legal step at each
successor.

A branch is the path to a leaf or all the finite prefixes of an infinite path from the root.
It is closed if it contains $\bot$ or both $F$ and $\neg F$ for some formula $F$, and open
otherwise. A tableau is closed if all its branches are closed. `Calculus.IsProof` requires a
closed finite tableau for $\{\neg F\}$. `Calculus.BranchMaximal` requires each expandable formula
on the branch to have an expansion record there; `Calculus.Maximal` requires each branch to be
closed or maximal. `Tree.Strict` means no branch has two expansion sites for the same formula.

## Sources

- Uwe Waldmann, *Automated Reasoning I*, §3.18, pp. 95–96, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
