# Chase termination and bts membership are undecidable in a class with decidable query entailment

Decidable entailment of Boolean conjunctive queries does not make chase termination decidable: a concrete, linear-time recognizable class of existential rule sets has decidable query entailment, yet termination of the oblivious, semi-oblivious, restricted and core chases and membership in the bounded-treewidth class bts are undecidable in it.

**Setting (Larroque and Manière).** An *existential rule* is a first-order sentence $\forall \bar{x}\, \forall \bar{y}\, (B[\bar{x}, \bar{y}] \to \exists \bar{z}\, H[\bar{y}, \bar{z}])$ with conjunctions of atoms $B$ (body) and $H$ (head) without constants; $\bar{y}$ is its frontier. An *instance* is an existentially closed conjunction of atoms, identified with a set of atoms; a Boolean conjunctive query (BCQ) has the same form. A knowledge base $\langle \mathcal{R}, \mathcal{I} \rangle$ pairs a finite rule set with an instance, and *BCQ entailment* asks, given a knowledge base and a BCQ $q$, whether $\langle \mathcal{R}, \mathcal{I} \rangle \models q$; it is undecidable for arbitrary rule sets.

A *trigger* on an instance $\mathcal{I}$ is a pair of a rule $B \to \exists \bar{z}\, H$ and a homomorphism $\pi$ from $B$ to $\mathcal{I}$; its output is $\pi(H)$ with each $z \in \bar{z}$ replaced by a fresh variable. A derivation applies triggers one at a time, each adding atoms not yet present. A trigger is *oblivious-applicable* if its output is not contained in $\mathcal{I}$; *semi-oblivious-applicable* if no trigger for the same rule agreeing with it on the frontier has its output in $\mathcal{I}$; *restricted-applicable* if there is no retraction from $\mathcal{I}$ plus the output to $\mathcal{I}$; and *equivalent-applicable* if there is no homomorphism from $\mathcal{I}$ plus the output to $\mathcal{I}$. For each variant $\mathbb{X}$, an $\mathbb{X}$-derivation uses only $\mathbb{X}$-applicable triggers, it is *fair* if every trigger applicable at some step stops being applicable later, and it is *terminating* if it is fair and finite. $\mathrm{CT}^{\mathbb{X}}_{\forall}$ (resp. $\mathrm{CT}^{\mathbb{X}}_{\exists}$) is the class of rule sets $\mathcal{R}$ such that every (resp. some) fair $\mathbb{X}$-derivation from every knowledge base $\langle \mathcal{R}, \mathcal{I} \rangle$ is finite. The equivalent chase halts exactly when the knowledge base has a finite universal model, as the core chase does. The source takes the class *bts* (bounded treewidth sets) from Calì, Gottlob and Kifer (2013) and describes it as the rule sets for which, for every database, the universal model produced by the chase has bounded treewidth, without fixing the chase variant; it contains every class $\mathrm{CT}^{\mathbb{X}}_{Q}$. For non-membership the source uses only a sufficient condition (Proposition 9): if the result of some derivation contains an infinite clique in the graph of a binary predicate, the rule set is not bts. A class of rule sets is *concrete* if membership in it is decidable.

**Theorem (Larroque and Manière).** There is a concrete class $\mathcal{C}$ of sets of existential rules such that:

1. chase termination is undecidable in $\mathcal{C}$ for the oblivious, semi-oblivious, restricted and core chases;
2. bts membership is undecidable in $\mathcal{C}$;
3. BCQ entailment is decidable in $\mathcal{C}$.

The class consists of one rule set $\mathcal{R}_{\mathcal{M}}$ for each three-counter machine $\mathcal{M}$ and is recognizable in linear time. If $\mathcal{M}$ halts, the $\mathbb{X}$-chase terminates on $\langle \mathcal{I}, \mathcal{R}_{\mathcal{M}} \rangle$ for every instance $\mathcal{I}$ and every variant $\mathbb{X}$; if $\mathcal{M}$ does not halt, no $\mathbb{X}$-chase sequence from $\langle \{\mathsf{End}(w)\}, \mathcal{R}_{\mathcal{M}} \rangle$ terminates (Theorems 16 and 14 of the copy read). Hence membership of $\mathcal{R}_{\mathcal{M}}$ in $\mathrm{CT}^{\mathbb{X}}_{\forall}$ and in $\mathrm{CT}^{\mathbb{X}}_{\exists}$ is undecidable for each variant, and $\mathcal{R}_{\mathcal{M}}$ is bts if and only if $\mathcal{M}$ halts (Theorem 17). For finite unification sets the analogous question was already settled negatively by the undecidability of Datalog boundedness.

## Depends on


- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Chase variants and their termination classes](chase-variants-and-termination-classes.md)
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Treewidth of a conjunctive query](../../conjunctive-queries-and-join-processing/tractable-conjunctive-queries/treewidth-of-a-conjunctive-query.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Three-counter machines with a time counter](three-counter-machine.md)
- [Existential rules for the three-counter simulation](three-counter-chase-rules.md)

## Proof depends on


- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [The successor chain from a single End fact](end-seed-chase-chain.md)

## Expansion

The linked definitions specify the three-counter machine, its prime-exponent coding, and the simulation rule set. The arithmetic reduction still needs undecidability of three-counter halting, the construction of the residue-indexed rational multipliers, and the equivalence between halting and boundedness of the encoded orbit.

The rule set specifies the Datalog rules for each element's local simulation, the sole existential rule for creating a predecessor when the simulation reaches $w$, and the two flooding rules. Lemma 12 identifies the finite $S_0$-chain ending at $w$ and excludes an $S_0$ self-loop there. The remaining arguments must establish correctness of the local simulation, prove that the chain grows without bound exactly when the machine does not halt, and use the directed $S_0$-chain to rule out homomorphisms that would let the restricted or equivalent chase stop early. They must also show how predecessor creation floods the receiving element and connects it to its successors, and how nonhalting yields an infinite clique in the $R_0$-graph (Lemma 18).

The halting direction still needs the comparison with the critical instance, which contains every schema fact over one constant, and Marnette's implication from oblivious termination on that instance to oblivious termination on every instance. Other remaining prerequisites are the equivalence between termination of the equivalent or core chase on a knowledge base and existence of a finite universal model, the equalities and strict inclusions among the classes $\mathrm{CT}^{\mathbb X}_{Q}$ (Proposition 8), and the criterion that an infinite clique in the graph of a binary predicate in a derivation result excludes bts membership (Proposition 9). The BCQ-entailment part uses the separate bounded-depth argument of §5.

## Sources

- Lucas Larroque and Quentin Manière, "Will My Favorite Chases Terminate If Evaluating Conjunctive Queries Does? One Does Not Simply Decide This", Proceedings of the Thirty-Fifth International Joint Conference on Artificial Intelligence (IJCAI 2026), pp. 3935–3942, 2026, <https://doi.org/10.24963/ijcai.2026/438>; read in arXiv:2605.12349v1, <https://arxiv.org/abs/2605.12349v1>: Theorem 1 (main statement), Definitions 2–5 and 7 (rules, triggers, derivations, applicability, chase variants, chase-terminating sets), Propositions 8 and 9, Theorems 14, 16 and 17, numbered as in arXiv:2605.12349v1.
