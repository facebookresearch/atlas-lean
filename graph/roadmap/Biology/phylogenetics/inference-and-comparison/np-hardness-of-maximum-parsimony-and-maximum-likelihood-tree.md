# NP-hardness of maximum parsimony and maximum likelihood tree reconstruction

The input sequences label the leaves of a phylogenetic tree. In each problem the tree itself is part of the choice.

1. **Maximum parsimony:** given aligned sequences and an integer $k$, deciding whether some tree has parsimony score at most $k$
   is NP-complete (Graham and Foulds 1982; Day, Johnson and Sankoff 1986). The score sums the lengths of the alignment
   columns, counting repeated columns separately. A column's length is the minimum number of edges with different
   endpoint states over all assignments of states to the internal vertices. On a rooted binary tree with an internal
   root and a finite state set, the minimum for a fixed root state is
   [Sankoff's cost](../likelihood-and-parsimony/small-parsimony-problem/sankoff-eq-inf.md) with unit substitution costs.
   In the binary Steiner formulation the observed strings are terminals in the Hamming cube.
2. **Ancestral maximum likelihood:** the decision version is NP-complete for the substitution model in the cited result
   (Addario-Berry, Chor, Hallett, Lagergren, Panconesi and Wareham 2004). Here the tree and ancestral sequences are
   chosen jointly, and the likelihood is that of the complete assignment of sequences to vertices.
3. **Maximum-likelihood trees:** under Neyman's two-state model, let $S$ be a set of binary strings of equal length and
   $L$ a negative threshold. For a tree $T$ with leaves labelled by $S$ and edge substitution probabilities $p$, let
   $\Pr(S \mid T,p)$ be the likelihood of the observed alignment. It is the product of the site probabilities, each
   summed over ancestral states, with the same $p$ at every site. Let $p^*(S,T)$ maximize this likelihood on $T$.
   Deciding whether some $T$ satisfies $\log \Pr(S \mid T,p^*(S,T)) > L$ is NP-hard (Chor and Tuller). The analogous
   problem under the four-state Jukes–Cantor model is also NP-hard.

## Depends on

- [Unit substitution cost](../likelihood-and-parsimony/small-parsimony-problem/unit-cost.md)
- [Length of a character](../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/char-length.md)
- [Parsimony score of an alignment](../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/total-length.md)
- [Steiner problem in phylogeny as a decision problem](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/tree-comparison-and-phylogeny/steiner-problem-in-phylogeny-dec.md)
- [Weight of a tree labeling](../likelihood-and-parsimony/felsenstein-s-pruning-algorithm/weight.md)
- [Probability of an extension in the symmetric model](../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/ext-prob.md)
- [Probability of a character](../likelihood-and-parsimony/models-estimators-and-characters-on-trees/no-common-mechanism-parsimony/char-prob.md)
- [Likelihood of an alignment of independent columns](../likelihood-and-parsimony/phylocsf-coding-classifier/align-lik.md)
- [Jukes–Cantor transition probability](../substitution-models/jukes-cantor-model/jc-prob.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [NP-hardness](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)
- [NP-complete decision problems](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Steiner problem in phylogeny belongs to NP](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/tree-comparison-and-phylogeny/steiner-problem-in-phylogeny-mem-np.md)
- [Steiner problem in phylogeny is NP-complete](../../../TheoryOfComputation/np-completeness/strings-and-puzzles/string-sequence-and-phylogeny-problems/tree-comparison-and-phylogeny/steiner-problem-in-phylogeny-np-complete.md)
- [Exact-size vertex cover is NP-complete](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Expansion

The remaining results need separate statements:

- Equivalence of the binary parsimony bound and the hypercube Steiner bound, and NP-completeness of maximum parsimony
  for the character encodings of the cited results.
- NP-completeness of ancestral maximum likelihood with the substitution model and the decision threshold specified.
- Berman and Karpinski's NP-hardness of gap vertex cover on graphs of maximum degree $3$, with both promise bounds.
- NP-hardness of the two-state and Jukes–Cantor tree problems with explicit finite encodings of the log-likelihood
  threshold $L$, which the source leaves informal.

## Sources

- B. Chor and T. Tuller, *Finding the maximum likelihood tree is hard*, J. ACM 53 (2006), 722–744; author preprint
  (submitted July 2005), Problem 5.1, Theorem 5.12 and Section 5.4 (maximum likelihood, two-state and Jukes–Cantor
  models), Theorem 5.3 (gap vertex cover, after Berman and Karpinski), and Section 1 (the parsimony results of Graham and
  Foulds and of Day, Johnson and Sankoff, and the ancestral maximum likelihood result of Addario-Berry et al., cited
  there). <http://www.cs.tau.ac.il/~bchor/ML.pdf>
