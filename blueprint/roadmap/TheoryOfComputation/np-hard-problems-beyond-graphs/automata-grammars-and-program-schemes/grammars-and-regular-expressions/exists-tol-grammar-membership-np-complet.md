# Membership is NP-complete for some fixed ε-free TOL grammar

Some well-formed, $\varepsilon$-free TOL grammar $G$ has a membership problem that belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof combines two independent results. [SAT reduces to membership for some fixed well-formed, ε-free TOL grammar](exists-fixed-grammar-sat-reduction.md) exhibits an eligible grammar together with a polynomial-time many-one reduction from SAT to its membership problem, in that direction. [Word membership for every fixed well-formed, ε-free TOL grammar belongs to NP](fixed-grammar-mem-np.md) puts membership in NP for every eligible fixed grammar; it is applied to exactly the grammar the reduction exhibits. NP-hardness of SAT then transfers along the reduction.

## Depends on

- [Epsilon Free](epsilon-free.md)
- [TOLGrammar](tolgrammar.md)
- [Well Formed](well-formed-2.md)
- [Membership Dec](membership-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Word membership for every fixed well-formed, ε-free TOL grammar belongs to NP](fixed-grammar-mem-np.md)
- [SAT reduces to membership for some fixed well-formed, ε-free TOL grammar](exists-fixed-grammar-sat-reduction.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AL19] ETOL LANGUAGE MEMBERSHIP, comment ("If `G` is fixed, the problem is in NP and there exist particular grammars for which it is NP-complete, even if `G` is a "TOL grammar" (has no nonterminals) and is `ε`-free").
- J. van Leeuwen, "The membership question for ETOL-languages is polynomially complete", Information Processing Letters 3 (1975), 138-143, doi:10.1016/0020-0190(75)90027-7 (Corollary 3.2).
