# Positive bag relational algebra pushdown, cascade, and annihilator laws

The shared positive relational algebra identities for bag relations (associativity, commutativity,
and empty-bag identity of union; associativity, commutativity, empty-schema unit, and
distributivity over union of natural join; $\sigma_{\mathrm{false}}(R) = \emptyset$ and
$\sigma_{\mathrm{true}}(R) = R$; and commutation of selections with each other and of selections
and projections with union) are stated canonically as the $K = \mathbb{N}$ case of
[RA+ identities hold over every commutative semiring](../../provenance-and-incremental-maintenance/ra-identities-hold-over-every-commutative-semiring.md).

Let $A$ be a type of attributes, $D$ a type of values, and $U, V$ finite sets of attributes in $A$,
with [bag relations and the positive bag relational algebra](../bag-relations-and-bag-relational-algebra.md).
Write $\emptyset_V$ for the empty bag relation on $V$ (zero everywhere). Selection conditions are
built from truth, equality of an attribute with a constant, equality of two attributes, negation,
and conjunction. Beyond the shared commutative-semiring laws linked above, the following
annihilator, cascade, and exact-schema pushdown identities hold for all bag relations $R$ on $U$
and $T$ on $V$:

- **Join annihilator.** $R \bowtie \emptyset_V = \emptyset_{U \cup V}$ and
  $\emptyset_V \bowtie R = \emptyset_{U \cup V}$.
- **Selection cascade.** For selection conditions $c, c'$ whose attributes all lie in $U$,
  $\sigma_c(\sigma_{c'}(R)) = \sigma_{c \land c'}(R)$.
- **Selection pushdown into natural join.** For a selection condition $c$ whose attributes all lie
  in $U$, $\sigma_c(R \bowtie T) = \sigma_c(R) \bowtie T$; symmetrically, for a selection condition
  $c'$ whose attributes all lie in $V$, $\sigma_{c'}(R \bowtie T) = R \bowtie \sigma_{c'}(T)$.
- **Selection pushdown past projection.** For $W \subseteq U$ and a selection condition $c$ whose
  attributes all lie in $W$, $\sigma_c(\pi_W(R)) = \pi_W(\sigma_c(R))$.
- **Projection cascade.** For nested sub-schemas $W_1 \subseteq W_2 \subseteq U$,
  $\pi_{W_1}(\pi_{W_2}(R)) = \pi_{W_1}(R)$.
- **Projection pushdown through natural join.** For $W \subseteq U \cup V$, letting
  $M = (W \cap U) \cup (U \cap V)$ and $N = (W \cap V) \cup (U \cap V)$,
  $\pi_W(R \bowtie T) = \pi_W(\pi_M(R) \bowtie \pi_N(T))$; in particular, whenever
  $U \cap V \subseteq W$, $\pi_W(R \bowtie T) = \pi_{W \cap U}(R) \bowtie \pi_{W \cap V}(T)$.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)

## Proof depends on

- [RA+ identities hold over every commutative semiring](../../provenance-and-incremental-maintenance/ra-identities-hold-over-every-commutative-semiring.md)

## Sources

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, Proceedings of the
  Twenty-Sixth ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2007),
  ACM, 2007, pp. 31-40, <https://doi.org/10.1145/1265530.1265535> (author PDF,
  <https://web.cs.ucdavis.edu/~green/papers/pods07.pdf>: §3, Definition 3.2, Proposition 3.3, the
  specialization to $(\mathbb{N}, +, \cdot, 0, 1)$, and Proposition 3.4 on commutation of
  selections and projections with each other and with joins when applicable, p. 3).
- Y. Amsterdamer, D. Deutch and V. Tannen, *On the Limitations of Provenance for Queries With
  Difference*, 3rd USENIX Workshop on the Theory and Practice of Provenance (TaPP 2011), USENIX,
  2011, pp. 1-5, <https://www.usenix.org/legacy/event/tapp11/tech/final_files/Amsterdamer.pdf>: §2,
  Figure 1(a), identity I8 ($R \bowtie \emptyset = \emptyset$) specialized to
  $(\mathbb{N}, +, \cdot, 0, 1)$, p. 2.
- R. Lawrence, *COSC 404: Database System Implementation, Query Optimization*, University of
  British Columbia Okanagan, lecture slides (commit `c30ff935c05ab79967c52ee21301db697b15a875`,
  March 2023),
  <https://raw.githubusercontent.com/rlawrenc/cosc_404/c30ff935c05ab79967c52ee21301db697b15a875/topics/9_query_optimization/404_9_QueryOptimization.pdf>:
  slides 30 and 33-34 (selection conjunction cascade, selection pushdown into join, projection
  cascade, and bag projection pushdown through join).
- E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing, Lectures 7.2,
  8: Relational Algebra for SQL*, University of Oslo, lecture slides (9 and 11 February 2026),
  <https://www.uio.no/studier/emner/matnat/ifi/IN3020/v26/lecture_slides/in3020_lecture_7to8.pdf>:
  slide 25 (selection pushdown through natural join for bags).
