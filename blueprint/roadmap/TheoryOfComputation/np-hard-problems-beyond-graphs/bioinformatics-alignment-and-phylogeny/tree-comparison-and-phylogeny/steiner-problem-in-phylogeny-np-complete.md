# STEINER PROBLEM IN PHYLOGENY is NP-complete

The decision problem STEINER PROBLEM IN PHYLOGENY belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STEINER PROBLEM IN PHYLOGENY belongs to NP](steiner-problem-in-phylogeny-mem-np.md), and [SAT reduces to STEINER PROBLEM IN PHYLOGENY](sat-dec-poly-many-one-red-steiner-proble.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STEINER PROBLEM IN PHYLOGENY as a decision problem](steiner-problem-in-phylogeny-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STEINER PROBLEM IN PHYLOGENY belongs to NP](steiner-problem-in-phylogeny-mem-np.md)
- [SAT reduces to STEINER PROBLEM IN PHYLOGENY](sat-dec-poly-many-one-red-steiner-proble.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- L. R. Foulds and R. L. Graham, "The Steiner problem in phylogeny is NP-complete", Advances in Applied Mathematics 3(1) (1982), 43-49, doi:10.1016/S0196-8858(82)80004-3.
- N. Misra, G. Blelloch, R. Ravi, and R. Schwartz, "Generalized Buneman pruning for inferring the most parsimonious multi-state phylogeny", *Journal of Computational Biology* 18(3) (2011), 445–457, doi:10.1089/cmb.2010.0254; preprint arXiv:0910.1830 (maximum parsimony is NP-hard [Foulds and Graham] and, for discrete characters, equivalent to finding a minimum Steiner tree displaying the input taxa).
