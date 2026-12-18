# Positive relational algebra identities for bag relations

Let $A$ be a type of attributes and $D$ a type of values, with
[bag relations and the positive bag relational algebra](bag-relations-and-bag-relational-algebra.md)
over finite schemas (finite sets of attributes in $A$). For any finite set of attributes $U$, write
$\emptyset_U$ for the empty bag relation on $U$ (zero everywhere), and write $\mathbf{1}_\emptyset$
for the bag relation on the empty schema $\emptyset$ assigning multiplicity $1$ to the unique empty
tuple. Selection conditions are built from truth ($\mathrm{true}$), equality of an attribute with a
constant, equality of two attributes, negation (giving $\mathrm{false} = \neg \mathrm{true}$), and
conjunction.

The following identities of the positive relational algebra hold for all bag relations on the
indicated finite schemas $U, V, W$:

- **Union.** For all bag relations $R, S, T$ on $U$:
  - $(R \cup S) \cup T = R \cup (S \cup T)$;
  - $R \cup S = S \cup R$;
  - $R \cup \emptyset_U = R$ and $\emptyset_U \cup R = R$.
- **Natural join.** For all bag relations $R$ on $U$, $S$ on $V$, and $T$ on $W$:
  - $(R \bowtie S) \bowtie T = R \bowtie (S \bowtie T)$ (on schema $U \cup V \cup W$);
  - $R \bowtie S = S \bowtie R$ (on schema $U \cup V$);
  - $R \bowtie \mathbf{1}_\emptyset = R$ and $\mathbf{1}_\emptyset \bowtie R = R$ (on schema $U$);
  - $R \bowtie \emptyset_V = \emptyset_{U \cup V}$ and $\emptyset_V \bowtie R = \emptyset_{U \cup V}$;
  - when $S$ and $T$ share the schema $V$, $R \bowtie (S \cup T) = (R \bowtie S) \cup (R \bowtie T)$
    and $(S \cup T) \bowtie R = (S \bowtie R) \cup (T \bowtie R)$ (on schema $U \cup V$).
- **Selection.** For all bag relations $R, S$ on $U$ and $T$ on $V$, and selection conditions
  $c, c'$ whose attributes lie in $U$:
  - $\sigma_{\mathrm{false}}(R) = \emptyset_U$ and $\sigma_{\mathrm{true}}(R) = R$;
  - $\sigma_c(\sigma_{c'}(R)) = \sigma_{c'}(\sigma_c(R)) = \sigma_{c \land c'}(R)$;
  - $\sigma_c(R \cup S) = \sigma_c(R) \cup \sigma_c(S)$;
  - $\sigma_c(R \bowtie T) = \sigma_c(R) \bowtie T$, and symmetrically
    $\sigma_{c''}(R \bowtie T) = R \bowtie \sigma_{c''}(T)$ for any selection condition $c''$ whose
    attributes lie in $V$.
- **Projection.** For all bag relations $R, S$ on $U$ and $T$ on $V$:
  - for $W_1 \subseteq W_2 \subseteq U$, $\pi_{W_1}(\pi_{W_2}(R)) = \pi_{W_1}(R)$;
  - for $W \subseteq U$ and any selection condition $c$ whose attributes lie in $W$,
    $\sigma_c(\pi_W(R)) = \pi_W(\sigma_c(R))$;
  - for $W \subseteq U$, $\pi_W(R \cup S) = \pi_W(R) \cup \pi_W(S)$;
  - for $W \subseteq U \cup V$, with $M = (W \cap U) \cup (U \cap V)$ and
    $N = (W \cap V) \cup (U \cap V)$,
    $\pi_W(R \bowtie T) = \pi_W(\pi_M(R) \bowtie \pi_N(T))$; in particular, whenever
    $U \cap V \subseteq W$, $\pi_W(R \bowtie T) = \pi_{W \cap U}(R) \bowtie \pi_{W \cap V}(T)$.

## Depends on

- [Bag relations and bag relational algebra](bag-relations-and-bag-relational-algebra.md)

## Proof depends on

- [RA+ identities hold over every commutative semiring](../provenance-and-incremental-maintenance/ra-identities-hold-over-every-commutative-semiring.md)

## Sources

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, Proceedings of the
  Twenty-Sixth ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2007),
  ACM, 2007, pp. 31-40, <https://doi.org/10.1145/1265530.1265535> (author PDF,
  <https://web.cs.ucdavis.edu/~green/papers/pods07.pdf>: §3, Definition 3.2, Proposition 3.3, the
  specialization to $(\mathbb{N}, +, \cdot, 0, 1)$, and Proposition 3.4, p. 3).
- Y. Amsterdamer, D. Deutch and V. Tannen, *On the Limitations of Provenance for Queries With
  Difference*, 3rd USENIX Workshop on the Theory and Practice of Provenance (TaPP 2011), USENIX,
  2011, pp. 1-5, <https://www.usenix.org/legacy/event/tapp11/tech/final_files/Amsterdamer.pdf>: §2,
  Figure 1(a), identities I1-I8 specialized to $(\mathbb{N}, +, \cdot, 0, 1)$, p. 2.
- R. Lawrence, *COSC 404: Database System Implementation, Query Optimization*, University of
  British Columbia Okanagan, lecture slides (commit `c30ff935c05ab79967c52ee21301db697b15a875`,
  March 2023),
  <https://raw.githubusercontent.com/rlawrenc/cosc_404/c30ff935c05ab79967c52ee21301db697b15a875/topics/9_query_optimization/404_9_QueryOptimization.pdf>:
  slides 29-30 and 33-34 (bag union, join, selection, and projection pushdown laws).
- E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing, Lectures 7.2,
  8: Relational Algebra for SQL*, University of Oslo, lecture slides (9 and 11 February 2026),
  <https://www.uio.no/studier/emner/matnat/ifi/IN3020/v26/lecture_slides/in3020_lecture_7to8.pdf>:
  slide 25 (join commutativity, associativity, and selection pushdown for bags).
