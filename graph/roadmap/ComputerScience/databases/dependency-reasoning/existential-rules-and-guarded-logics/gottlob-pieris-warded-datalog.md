# Gottlob-Pieris: warded Datalog+/- has polynomial data complexity

Warded sets of tuple-generating dependencies confine the variables that can carry labelled nulls to a single ward atom per rule; conjunctive query answering under them is PTIME-complete in data complexity and EXPTIME-complete in combined complexity.

**Theorem (Gottlob and Pieris, 2015; Arenas, Gottlob and Pieris, 2018).** A *tuple-generating dependency* (TGD) is a sentence $\forall \bar x \forall \bar y\,(\varphi(\bar x, \bar y) \to \exists \bar z\, \psi(\bar x, \bar z))$ with $\varphi$ (the body) and $\psi$ (the head) conjunctions of relational atoms; *Boolean conjunctive query answering* under a finite set $\Sigma$ of TGDs asks, given a finite database $D$ and a Boolean conjunctive query $q$, whether $q$ holds in every model of $D \cup \Sigma$. For a finite set $\Sigma$ of TGDs define the *affected* positions as the least set such that (a) every position at which an existentially quantified variable occurs in some head is affected, and (b) if a body variable of a TGD occurs in the body only at affected positions and occurs in the head at a position $\pi$, then $\pi$ is affected. A body variable is *harmful* if it occurs in the body only at affected positions, and *harmless* otherwise; it is *dangerous* if it is harmful and also occurs in the head. $\Sigma$ is *warded* if every TGD either has no dangerous variable or has a body atom (its ward) that contains all dangerous variables of the TGD and shares with the remaining body atoms only harmless variables. Then:

1. for every fixed warded $\Sigma$ and every fixed Boolean conjunctive query $q$, deciding $D \cup \Sigma \models q$ given $D$ is in $\mathsf{P}$; and there are a fixed warded $\Sigma$ (already a Datalog program) and a fixed $q$ for which the problem is $\mathsf{P}$-hard;
2. with $D$, warded $\Sigma$ and $q$ all part of the input, the problem is $\mathsf{EXPTIME}$-complete.

## Expansion

The upper bound of item 1 is proved through the proof objects of Arenas, Gottlob and Pieris: entailment under warded TGDs is witnessed by proof trees whose nodes are conjunctive queries, each obtained from its parent by resolving with a TGD or splitting into independent parts, and the ward condition guarantees that proof trees can be chosen so that every node has size bounded by a function of $\Sigma$ and $q$ only, with nulls treated up to renaming. This yields an alternating algorithm that explores such a proof tree while storing one node, using space logarithmic in $\lvert D \rvert$, and alternating logarithmic space equals $\mathsf{P}$. The bounded node size is what bounds the proof search; the bound on the number of atoms each node depends on alone would not. $\mathsf{P}$-hardness comes from Datalog, since every Datalog program is warded, and a uniform hardness statement is impossible because for instance $q = \top$ is trivial. The combined bound runs the same procedure with $\Sigma$ and $q$ in the input, the node size becoming polynomial and the number of nodes exponential, with hardness from guarded TGDs of bounded arity, which are warded.

Key unstated prerequisites needed before this node is ready for formalization:

- Affected positions, harmful, harmless and dangerous variables, and wards.
- Proof trees for query answering under TGDs and the bounded-node-size property of warded sets.
- Alternating logarithmic space equals polynomial time; $\mathsf{P}$-completeness of Datalog evaluation.

## Depends on

- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [Datalog evaluation is PTIME-complete in data complexity](../../datalog/datalog-evaluation-is-ptime-complete-in-data-complexity.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- G. Gottlob and A. Pieris, "Beyond SPARQL under OWL 2 QL entailment regime: rules to the rescue", Proceedings of the 24th International Joint Conference on Artificial Intelligence (IJCAI 2015), pp. 2999–3006, [https://www.ijcai.org/proceedings/2015/424](https://www.ijcai.org/proceedings/2015/424) (definition of warded Datalog+/- and its data complexity).
- M. Arenas, G. Gottlob and A. Pieris, "Expressive languages for querying the semantic web", ACM Transactions on Database Systems 43(3) (2018), Article 13, [doi:10.1145/3238304](https://doi.org/10.1145/3238304) (warded Datalog+/- and the data and combined complexity of query answering under it).
