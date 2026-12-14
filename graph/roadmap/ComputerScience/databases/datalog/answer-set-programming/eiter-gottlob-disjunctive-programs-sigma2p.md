# Eiter-Gottlob: disjunctive logic programming is Sigma2p-complete

For propositional disjunctive logic programs under the stable-model semantics, deciding whether an answer set exists and brave reasoning are Sigma2p-complete and cautious reasoning is Pi2p-complete; on finite databases, disjunctive Datalog with negation under brave stable semantics captures Sigma2p.

**Theorem (Eiter and Gottlob, 1995; Eiter, Gottlob and Mannila, 1997).** A *disjunctive logic program* is a finite set of rules $a_1 \vee \dots \vee a_n \leftarrow b_1, \dots, b_m, \mathit{not}\ c_1, \dots, \mathit{not}\ c_k$ over propositional atoms, with $n \ge 1$; its *stable models* (answer sets) are the sets of atoms $M$ that are minimal models of the Gelfond–Lifschitz reduct $P^M$. Items 1 and 2 concern propositional programs given as input (program complexity).

1. Deciding whether a disjunctive program has a stable model is $\Sigma_2^p$-complete.
2. Deciding whether an atom belongs to some stable model (brave reasoning) is $\Sigma_2^p$-complete, and whether it belongs to every stable model (cautious reasoning, true by convention when there is no stable model) is $\Pi_2^p$-complete.
3. (Data complexity and expressive power.) Let a disjunctive Datalog query be a finite set of disjunctive rules with default negation over extensional and intensional predicates, together with a Boolean goal atom, evaluated on a finite relational database over the extensional predicates (no built-in order or other built-ins) by grounding over its active domain; the query accepts the database under brave semantics if the goal belongs to some stable model of the grounding together with the database facts. The Boolean queries on finite databases expressible in this way are exactly those in $\Sigma_2^p$.

## Expansion

Membership in items 1 and 2: guess $M$ and verify with an $\mathsf{NP}$ oracle that $M$ is a minimal model of $P^M$ (non-minimality is an $\mathsf{NP}$ property). Hardness reduces the validity of quantified Boolean formulas $\exists X \forall Y\, \varphi$ with $\varphi$ in DNF: rules $x \vee \bar x$ guess the existential variables, rules $y \vee \bar y$ together with a saturation atom $w$ (rules deriving $y$ and $\bar y$ from $w$, $w$ from each disjunct of $\varphi$, and a constraint forcing $w$) make minimality force every $Y$-assignment to satisfy $\varphi$. For item 3, every such query is in $\Sigma_2^p$ by the same guess-and-check on the polynomial-size grounding; conversely a $\Sigma_2^p$ property is defined, by Fagin-style descriptive complexity, by a second-order sentence $\exists \bar S \forall \bar T\, \psi$ with $\psi$ first-order, and the program guesses $\bar S$ by disjunctive rules, guesses a linear order of the domain the same way where the encoding needs one, and checks $\forall \bar T\, \psi$ by the saturation technique.

Key unstated prerequisites needed before this node is ready for formalization:

- Gelfond–Lifschitz reduct and stable models of disjunctive programs.
- $\Sigma_2^p$-completeness of $\exists\forall$ quantified Boolean formulas.
- The second-order logic characterization of $\Sigma_2^p$ on finite structures.

## Depends on

- [Stable-model semantics of a disjunctive program](answer-set-programs-with-function-symbols/disjunctive-stable-model-semantics.md)
- [The class $\Sigma_k^p$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Stable-model semantics of a disjunctive program](answer-set-programs-with-function-symbols/disjunctive-stable-model-semantics.md)
- [Answer set of a ground normal program](../ground-is-answer-set.md)
- [The class $\Sigma_k^p$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Sources

- T. Eiter and G. Gottlob, "On the computational cost of disjunctive logic programming: propositional case", Annals of Mathematics and Artificial Intelligence 15(3–4) (1995), pp. 289–323, [doi:10.1007/BF01536399](https://doi.org/10.1007/BF01536399) (complexity of stable-model existence, brave and cautious reasoning for disjunctive programs).
- T. Eiter, G. Gottlob and H. Mannila, "Disjunctive Datalog", ACM Transactions on Database Systems 22(3) (1997), pp. 364–418, [doi:10.1145/261124.261126](https://doi.org/10.1145/261124.261126) (expressive power of disjunctive Datalog under the possibility semantics, stated in the abstract).
