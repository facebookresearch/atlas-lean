# Recognizing generalized and fractional hypertreewidth at most two is NP-complete

For finite hypergraphs $H = (V(H), E(H))$ whose hyperedges are nonempty and cover every vertex of $V(H)$, each of the
following decision problems is
[NP-complete](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md):

1. deciding whether the [generalized hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth.md) of $H$
   satisfies $\mathrm{ghw}(H) \le 2$;
2. deciding whether the [fractional hypertree width](fractional-hypertree-decompositions-and-width.md) of $H$ satisfies
   $\mathrm{fhw}(H) \le 2$.

The same holds when the input is a conjunctive query $q$, with $\mathrm{ghw}(q)$ and $\mathrm{fhw}(q)$ defined as the
corresponding widths of its hypergraph $H_q$.

## Depends on

- [Generalized hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth.md)
- [Hypergraph](../generalized-hypertree-decompositions/hypergraph.md)
- [Generalized Hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth-2.md)
- [Fractional hypertree decompositions and width](fractional-hypertree-decompositions-and-width.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Forcing gadget for width-two fractional and generalized hypertree decompositions](width-two-forcing-gadget-for-hypertree-decompositions.md)
- [3SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. Gottlob, M. Lanzinger, R. Pichler and I. Razgon, "Complexity Analysis of Generalized and Fractional Hypertree Decompositions", *Journal of the ACM* 68(5), Article 38 (2021), pp. 38:1–38:50, <https://doi.org/10.1145/3457374>, Section 1 (p. 38:3), Sections 2.1–2.3 (pp. 38:5–38:8), and Section 3, Theorem 3.2, Definition 3.4, Lemmas 3.5 and 3.6, and Claims A–I (pp. 38:10–38:22).
- W. Fischl, G. Gottlob and R. Pichler, "General and Fractional Hypertree Decompositions: Hard and Easy Cases", *Proceedings of the 37th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2018)*, pp. 17–32, <https://doi.org/10.1145/3196959.3196962>, Section 3, Theorem 3.1 (authors' accepted manuscript at <https://ora.ox.ac.uk/objects/uuid:55d7b7e3-ba8d-4167-9fe3-a3f96c9cf1e8/files/m30877e7f97fc81b8dc6dff636ef98938>).
