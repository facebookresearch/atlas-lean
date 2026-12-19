# Gottlob-Koch: monadic Datalog over trees captures MSO

Over finite ranked trees and over finite ordered unranked trees in the firstchild/nextsibling vocabulary, monadic Datalog expresses exactly the unary MSO-definable queries, and its programs are evaluated in time linear in the size of the program times the size of the tree.

**Theorem (Gottlob and Koch, 2004).** Let $\tau_{\mathrm{ur}}$ be the vocabulary of finite ordered unranked labelled trees with the binary relations $\mathrm{firstchild}$ and $\mathrm{nextsibling}$, a unary predicate $\mathrm{label}_a$ for each label $a$ of a finite alphabet, and the unary predicates $\mathrm{root}$, $\mathrm{leaf}$ and $\mathrm{lastsibling}$; let $\tau_{\mathrm{rk}}$ be the vocabulary of finite ranked trees of bounded rank $K$ with the binary relations $\mathrm{child}_1, \dots, \mathrm{child}_K$, label predicates, $\mathrm{root}$ and $\mathrm{leaf}$. A *monadic Datalog* program over such a vocabulary is a Datalog program, without negation, whose intensional predicates are all unary, the extensional predicates being those of the vocabulary, with a distinguished unary goal predicate; its query maps a tree to the set of nodes in the goal predicate of the least model. Then:

1. over $\tau_{\mathrm{rk}}$-trees and over $\tau_{\mathrm{ur}}$-trees, a unary query is definable by a monadic Datalog program if and only if it is definable by a monadic second-order formula with one free first-order variable;
2. every monadic Datalog program $P$ over $\tau_{\mathrm{ur}}$ (respectively $\tau_{\mathrm{rk}}$) can be evaluated on a tree $T$ in time $O(\lvert P \rvert \cdot \lvert T \rvert)$, where $\lvert P \rvert$ is the size of the program and $\lvert T \rvert$ the number of nodes.

## Expansion

For item 1, an MSO-definable unary query is computed by a deterministic bottom-up tree automaton combined with a top-down pass (the two-pass characterization of unary MSO queries on trees); the states of both passes become unary intensional predicates, and the transitions become monadic Datalog rules over the tree relations. Conversely, the least fixpoint of a monadic program is the intersection of all tuples of node sets closed under the rules, which is MSO-definable. For item 2, ground evaluation of the given rules can be quadratic (a rule such as $G(x) \leftarrow A(x), A(y)$ has a quadratic number of ground instances), so the program is first rewritten into the paper's tree-marking normal form: each connected component of a rule body that does not contain the head variable is replaced by a nullary auxiliary predicate defined by its own rules, and rules with longer bodies are decomposed, using that $\mathrm{firstchild}$ and $\mathrm{nextsibling}$ and their inverses are partial functions on the nodes, into rules with at most two variables linked by one tree relation. The normal form has size $O(\lvert P \rvert)$ and its ground program over $T$ has size $O(\lvert P \rvert \cdot \lvert T \rvert)$, so it is evaluated in linear time by Horn satisfiability.

Key unstated prerequisites needed before this node is ready for formalization:

- MSO-definable unary queries on ranked and unranked trees and their two-pass automaton characterization.
- The tree-marking normal form of monadic Datalog over trees, including the treatment of disconnected rule bodies by nullary predicates.
- Linear-time evaluation of propositional Horn programs.

## Depends on

- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)

## Proof depends on

- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)

## Sources

- G. Gottlob and C. Koch, "Monadic Datalog and the expressive power of languages for web information extraction", Journal of the ACM 51(1) (2004), pp. 74–113, [doi:10.1145/962446.962450](https://doi.org/10.1145/962446.962450) (the theorem that monadic Datalog over ranked and unranked trees captures unary MSO queries, and the linear-time evaluation result).
