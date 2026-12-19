# Petrov: join dependencies have no finite axiomatization

Join dependencies have no finite axiomatization: no finite set of inference rules, with join dependencies as premises and conclusion and variables ranging over attribute sets, is sound and complete for their implication, even though implication itself is decidable by the chase.

**Theorem (Petrov, 1989).** A (full) *join dependency* over a finite attribute set $U$ is an expression $\bowtie[X_1, \dots, X_n]$ with $X_1 \cup \dots \cup X_n = U$; a relation $I$ over $U$ satisfies it if $I = \pi_{X_1}(I) \bowtie \dots \bowtie \pi_{X_n}(I)$. Embedded join dependencies are not considered. A set $F$ of join dependencies over $U$ *implies* $\sigma$, written $F \models \sigma$, if every relation over $U$ satisfying $F$ satisfies $\sigma$; for join dependencies, implication over finite and over arbitrary relations coincide. An *inference rule* has finitely many premises and one conclusion, each a join dependency whose components are expressions over variables ranging over attribute sets, possibly with set-inclusion side conditions. A *substitution* relative to $U$ maps the variables to subsets of $U$ satisfying the side conditions, and a *proof* of $\sigma$ from $F$ using a set $\mathcal I$ of rules is a finite sequence ending in $\sigma$, each member in $F$ or the conclusion of a substituted rule whose premises occur earlier. $\mathcal I$ is *sound* if provability implies implication, and *complete* if implication implies provability, over every finite $U$. Then there is no finite set of inference rules that is sound and complete for implication of join dependencies; that is, join dependencies have no axiomatization in this sense.

## Expansion

This is the theorem stated as Theorem 8.3.4 of Abiteboul, Hull and Vianu, with the notion of axiomatization from their §8.2 (a finite sound and complete set of inference rules, in the format of the Armstrong rules for functional dependencies) and attributed there to Petrov. The proof is not reproduced in the textbook, and Petrov's own argument was not checked here. A stronger bounded-premise formulation, that for each $k$ some set of join dependencies is closed under implication by $k$ of its members but not under implication, would imply the theorem but is not claimed. Such a closed set contains everything derivable from it by sound rules with at most $k$ premises, by induction on proofs.

The negative result is about rule systems, not decidability: implication of join dependencies is decidable by the chase, with polynomial-time complexity for a fixed schema and NP-hardness when the schema is part of the input. It is also consistent with the positive results of Sciore and of Beeri and Vardi, whose complete systems start and end with join dependencies but pass through more general dependencies, such as embedded join dependencies, at intermediate steps. Such derivations are not proofs in the sense above.

Key unstated prerequisites needed before this node is ready for formalization:

- Full join dependencies over a finite attribute set, their satisfaction, and their implication problem.
- Inference rules with attribute-set variables, substitutions satisfying side conditions, proofs, soundness and completeness.
- Petrov's non-axiomatizability argument, which this node does not reproduce.

## Depends on

- [Join dependencies and multivalued dependencies](../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md)

## Proof depends on

- [Join dependencies and multivalued dependencies](../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md)

## Sources

- S. V. Petrov, "Finite axiomatization of languages for representation of system properties: axiomatization of dependencies", Information Sciences 47(3) (1989), pp. 339–372, [doi:10.1016/0020-0255(89)90006-6](https://doi.org/10.1016/0020-0255%2889%2990006-6) (the non-existence of an axiomatization for join dependencies; the full text was not available, so no theorem number is given).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995), Chapter 8, [http://webdam.inria.fr/Alice/pdfs/Chapter-8.pdf](http://webdam.inria.fr/Alice/pdfs/Chapter-8.pdf) (§8.2 for inference rules, proofs, soundness, completeness and axiomatization; Theorem 8.3.4, "there is no axiomatization for the family of jd's"; the chapter's bibliographic notes attributing it to Petrov and describing the Sciore and Beeri–Vardi systems).
- E. Sciore, "A complete axiomatization of full join dependencies", Journal of the ACM 29(2) (1982), pp. 373–393, [doi:10.1145/322307.322313](https://doi.org/10.1145/322307.322313) (complete axiomatization of full join dependencies through embedded join dependencies).
