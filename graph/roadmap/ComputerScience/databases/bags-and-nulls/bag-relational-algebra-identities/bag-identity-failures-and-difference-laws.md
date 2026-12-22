# Failures of set RA identities and laws for bag difference and duplicate elimination

Let $A$ be a type of attributes, $D$ a type of values, and $U$ a finite set of attributes. Over
[bag relations and the positive bag relational algebra](../bag-relations-and-bag-relational-algebra.md)
extended with [bag difference and duplicate elimination](bag-difference-and-duplicate-elimination.md),
write $\emptyset_U$ for the empty bag relation on $U$.

The following set-semantics relational algebra identities fail under bag semantics:

- **Union is not idempotent.** For every nonempty bag relation $R$ on $U$, $R \cup R \ne R$. In
  particular, whenever $\operatorname{Tup}(U)$ is nonempty (which holds whenever $D$ is nonempty,
  and unconditionally when $U = \emptyset$), there exists a bag relation $R$ on $U$ such that
  $R \cup R \ne R$.
- **Natural join is not idempotent.** For every bag relation $R$ on $U$ in which at least one tuple
  has multiplicity at least $2$, $R \bowtie R \ne R$. In particular, whenever
  $\operatorname{Tup}(U)$ is nonempty, there exists a bag relation $R$ on $U$ such that
  $R \bowtie R \ne R$.

In contrast, the following identities involving bag difference and duplicate elimination hold for
every finite schema $U$, all bag relations $R, S, T$ on $U$, every finite schema $V$ and bag
relation $P$ on $V$, and every selection condition $c$ whose attributes lie in $U$:

- $R - \emptyset_U = R$, $R - R = \emptyset_U$, and $\emptyset_U - R = \emptyset_U$;
- $R \cup (S - R) = S \cup (R - S)$;
- $R - (S \cup T) = (R - S) - T$;
- $P \bowtie (S - T) = (P \bowtie S) - (P \bowtie T)$ (on schema $V \cup U$);
- $\sigma_c(R - S) = \sigma_c(R) - \sigma_c(S)$;
- $\delta(\delta(R)) = \delta(R)$.

## Depends on

- [Bag relations and bag relational algebra](../bag-relations-and-bag-relational-algebra.md)
- [Bag difference and duplicate elimination](bag-difference-and-duplicate-elimination.md)

## Sources

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, Proceedings of the
  Twenty-Sixth ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2007),
  ACM, 2007, pp. 31-40, <https://doi.org/10.1145/1265530.1265535> (author PDF,
  <https://web.cs.ucdavis.edu/~green/papers/pods07.pdf>: §3, paragraph following Proposition 3.4,
  p. 3, failure of idempotence of union and of self-join under bag semantics).
- F. Geerts and A. Poggi, *On database query languages for $K$-relations*, Journal of Applied Logic
  8(2), 2010, pp. 173-185, <https://doi.org/10.1016/j.jal.2009.09.001> (author manuscript,
  <https://adrem.uantwerpen.be/bibrem/pubs/GeertsA.pdf>: §3.1.1-3.1.2, Example 3, pp. 5-7, for bag
  difference by truncated subtraction; §3.2.1, pp. 7-8, for $\delta_1$; Example 10, p. 11, for
  squaring of multiplicities under self-join on $\mathcal{K}_{\mathbb{N}}$-relations).
- Y. Amsterdamer, D. Deutch and V. Tannen, *On the Limitations of Provenance for Queries With
  Difference*, 3rd USENIX Workshop on the Theory and Practice of Provenance (TaPP 2011), USENIX,
  2011, pp. 1-5, <https://www.usenix.org/legacy/event/tapp11/tech/final_files/Amsterdamer.pdf>: §3,
  Figure 2(a) (identities I9-I13), the text after Figure 2 on p. 3 (selection distributing over
  difference), Proposition 3.2(i)
  (characterization of $a - b$ as the least $c$ with $a \le b + c$, yielding $a - 0 = a$),
  Corollary 3.3, and the table on p. 4 confirming $(\mathbb{N}, +, \cdot, 0, 1, -)$ satisfies
  A1-A13, pp. 2-4.
- M. Console, P. Guagliardo and L. Libkin, *Fragments of Bag Relational Algebra: Expressiveness and
  Certain Answers*, 22nd International Conference on Database Theory (ICDT 2019), LIPIcs vol. 127,
  Article 8, pp. 8:1-8:16, 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.8>,
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol127-icdt2019/LIPIcs.ICDT.2019.8/LIPIcs.ICDT.2019.8.pdf>:
  §2, p. 8:5 (definitions of additive bag union, truncated bag difference, and duplicate
  elimination).
- R. Lawrence, *COSC 404: Database System Implementation, Query Optimization*, University of
  British Columbia Okanagan, lecture slides (commit `c30ff935c05ab79967c52ee21301db697b15a875`,
  March 2023),
  <https://raw.githubusercontent.com/rlawrenc/cosc_404/c30ff935c05ab79967c52ee21301db697b15a875/topics/9_query_optimization/404_9_QueryOptimization.pdf>:
  slide 36 ($\delta(R) = R$ whenever $R$ has no duplicates, giving $\delta(\delta(R)) = \delta(R)$).
- E. V. Kostylev, *IN3020&4020: Database Systems (2026), Part 1: Query Processing, Lectures 7.2,
  8: Relational Algebra for SQL*, University of Oslo, lecture slides (9 and 11 February 2026),
  <https://www.uio.no/studier/emner/matnat/ifi/IN3020/v26/lecture_slides/in3020_lecture_7to8.pdf>:
  slide 25 (failure of $R \bowtie R = R$ and $R \cup^b R = R$ for bags).
