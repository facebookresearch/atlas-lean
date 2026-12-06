# Observable equivalence for refactoring logic programs

A refactoring can change auxiliary predicates without changing what a caller observes. For a logic program with more than one stable model, the relevant observation is a collection of possible outputs, not one preferred execution.

**Setting.** Consider the finite ground normal-program case of the user guide: there are no placeholders, and each rule has one atom in its head and a body of atoms and default-negated atoms. Fix disjoint finite sets of input and output predicate symbols and a domain of admissible inputs. Each input $I$ is a finite set of ground facts over the input predicates. Neither program may define an input predicate in a rule head. Let $O$ be the set of ground atoms over the output predicates.

**External behavior.** Run $P$ with $I$ added as facts. Its observable outputs are the collection

$$
\operatorname{Obs}(P,I)=\{M\cap O : M\text{ is a stable model of }P\cup I\}.
$$

Here the stable models are those of the linked normal-program reduct. If there is no stable model, the collection is empty. If there is a stable model but every stable model contains no output atom, the collection is $\{\varnothing\}$.

**Equivalence.** Programs $P$ and $Q$ are equivalent with respect to this guide when $\operatorname{Obs}(P,I)=\operatorname{Obs}(Q,I)$ for every admissible $I$. Refactoring with respect to the guide preserves exactly this external behavior.

**Example.** Fix one admissible input with no facts and one output atom $o$. The rule $h\leftarrow\operatorname{not}\,h$ has no stable model, hence no possible output. The fact $h$ alone has a stable model, but $h$ is hidden: the only possible output is the empty set. These two programs are not equivalent, although $o$ occurs in neither. Projection is performed **on each model before collecting the outputs**; taking the union of the visible atoms would lose this distinction.

## Depends on

- [Stable models of a normal logic program](../../../../TheoryOfComputation/np-completeness/satisfiability/stable-model-existence/is-stable-model.md)

## Proof depends on

None.

## Sources

- Jorge Fandinno, Zachary Hansen, Yuliya Lierler, Vladimir Lifschitz and Nathan Temple, [External Behavior of a Logic Program and Verification of Refactoring](https://doi.org/10.1017/S1471068423000200), *Theory and Practice of Logic Programming* 23(4), 933–947 (2023), §§3–4, Definitions 1–3, pp. 935–937 (user guide, external behavior and equivalence); specialized here to no placeholders, finite input facts and finite ground normal rules.
