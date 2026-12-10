# Two tiling reductions to polymorphism existence

Fix one family: cyclic operations indexed by the primes, or WNU operations indexed by the integers at least three. Write $I$ for its index set and $S(\mathbb A,\mathbb B)\subseteq I$ for the arities at which the template admits an operation of that family. From a deterministic Turing machine $M$ on the empty tape, whose only halting state is accepting, one can effectively construct **two** finite promise templates, each with a three-element first structure:

1. For the grid template, $S(\mathbb A,\mathbb B)=I$ if and only if $M$ runs forever.
2. For the slice template, $S(\mathbb A,\mathbb B)$ is empty if $M$ runs forever and contains all sufficiently large members of $I$ if $M$ halts.

## Proof sketch

In the first construction, a tiling of the positive quadrant with a prescribed origin records an infinite run, one configuration per row. In the second, the triangle $\nabla_m$ consists of the positive pairs $(i,j)$ with $i+j\le m$, with its origin and its diagonal $i+j=m$ marked. A boundary tile can fill the unused space after acceptance but cannot erase a nonaccepting head. Thus an accepting run fits in every sufficiently large triangle, while without acceptance none of the relevant triangles can be tiled.

For each index $r$, Larrauri constructs a minion whose homomorphisms into $\mathrm{Pol}(\mathbb A,\mathbb B)$ witness exactly an operation of the chosen family at arity $r$. A homomorphism from their disjoint union witnesses all arities. The grid interpretation on the union tests tilability of the quadrant; the boundary-marked interpretation on component $r$ tests tilability of $\nabla_{r+2}$. The latter construction produces one template for the tile set, not a different template for each $r$.

## Expansion

Separate the machine-to-tiling encodings (Appendices A.1 and A.3) from the finite-template construction (Theorems 8.1–8.2 and Corollary 7.6). For the latter, supply the arity witnesses (Lemmas 9.1 and 9.3), the grid and marked-slice interpretations, and their internality proofs: at arity four for WNU (§9.4) and five for cyclic operations (§9.5). In both cases the interpreted universe and the predicates in the finite description have arity at most three; this is the bound that gives a three-element first structure.

## Depends on

- [Cyclic polymorphisms](cyclic-polymorphism.md)
- [Weak near-unanimity polymorphisms](weak-near-unanimity-polymorphism.md)
- [Halting of a computation](../../../../computability/halting-problem-and-rice-s-theorem/halts.md)

## Proof depends on

- [Minions and minion homomorphisms](../../finite-domain-csp-dichotomy/minions-minion-homomorphisms-pp-constructions.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” arXiv:2504.04639v4 (25 May 2026; listed among the accepted papers of FOCS 2025), Theorems 8.1–8.2 (the reductions in items 1 and 2), Proposition 4.2(2) and Proposition 5.3 with Appendices A.1 and A.3 (the tiling side), §§9.4–9.5 (the interpretations), and Theorem 1.2 with Theorem 7.1 (the three-element first structure).
