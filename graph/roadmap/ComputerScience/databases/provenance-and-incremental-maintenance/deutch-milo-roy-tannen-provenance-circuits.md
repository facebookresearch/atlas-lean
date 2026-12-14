# Deutch-Milo-Roy-Tannen: circuits for Datalog provenance

Boolean provenance of Datalog outputs, and provenance in the absorptive semiring Sorp(X), has circuit representations of polynomial size, whereas monotone formula representations can require superpolynomial size and no finite expressions specialize correctly to Why(X).

**Theorem (Deutch, Milo, Roy and Tannen, 2014).** Fix a Datalog program $P$ and an input database $D$ whose facts are annotated by distinct variables $X$. For a commutative $\omega$-continuous semiring $K$, the $K$-provenance of an output (intensional) fact is the sum, over its possibly infinitely many derivation trees, of the products of the annotations of their leaves; a representation of provenance is *faithful* if it denotes exactly this value. $\mathrm{PosBool}(X)$ is the semiring of positive Boolean functions over $X$, $\mathrm{Sorp}(X)$ the absorptive semiring obtained from $\mathbb N[X]$ by the identities $a + a = a$ and $a + a b = a$, and $\mathrm{Why}(X)$ the semiring of sets of sets of variables.

1. There are a Datalog program (transitive closure) and $\mathrm{PosBool}(X)$-databases $D$ such that the $\mathrm{PosBool}(X)$ provenance of the output tuples cannot be represented by monotone Boolean formulas (expressions in $X$ with $\vee$ and $\wedge$) of size polynomial in $\lvert D \rvert$; formulas of size $n^{\Omega(\log n)}$ are needed for $n$-node graphs.
2. There is a faithful Datalog semantics for $\mathrm{PosBool}(X)$-databases that, for every program $P$ and database $D$, annotates each output tuple by a monotone Boolean circuit, all circuits together having size polynomial in $\lvert D \rvert$.
3. It is not possible to annotate the outputs of Datalog programs with finite provenance expressions that specialize to $\mathrm{Why}(X)$ with the same results as the specialization of the provenance power series in $\mathbb N^{\infty}[[X]]$.
4. The $\mathrm{Sorp}(X)$-semantics of Datalog admits a circuit-based representation with polynomial-size overhead.
5. Nevertheless there is a $\mathrm{Why}(X)$-semantics for Datalog, computed by a dedicated construction, that has polynomial-size circuit overhead, is faithful, and commutes with homomorphisms.

## Expansion

Item 1 is the Karchmer–Wigderson lower bound $n^{\Omega(\log n)}$ for monotone formulas computing $s$–$t$ connectivity: the $\mathrm{PosBool}(X)$ provenance of a reachability fact on a complete graph with edge variables is exactly this connectivity function, and $\mathrm{PosBool}(X)$ expressions are monotone formulas; the bound does not concern formulas with negation. Items 2 and 4 build circuits by a layered bottom-up evaluation in which each derived fact receives a gate summing, over its rule instantiations, the products of the gates of the body facts; idempotence and absorption guarantee that derivations of polynomially bounded depth suffice, so polynomially many layers of polynomially many gates represent the whole provenance. Item 3 shows that $\mathrm{Why}(X)$ is not a correct specialization of any finite representation in a semiring that specializes correctly to the more informative power series, while item 5 bypasses this by a fixpoint computation specific to $\mathrm{Why}(X)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Datalog semantics over commutative $\omega$-continuous semirings, derivation trees and provenance power series.
- Absorptive semirings, the semiring $\mathrm{Sorp}(X)$ and the bounded-derivation argument.
- The Karchmer–Wigderson lower bound for monotone formulas computing connectivity.

## Depends on

- [Universality of provenance series for Datalog](universality-of-provenance-series-for-datalog.md)
- [Datalog on K-relations over ω-continuous semirings](datalog-on-k-relations-over-omega-continuous-semirings.md)

## Proof depends on

- [Universality of provenance series for Datalog](universality-of-provenance-series-for-datalog.md)
- [Datalog on K-relations over ω-continuous semirings](datalog-on-k-relations-over-omega-continuous-semirings.md)

## Sources

- D. Deutch, T. Milo, S. Roy and V. Tannen, "Circuits for Datalog provenance", Proceedings of the 17th International Conference on Database Theory (ICDT 2014), pp. 201–212, [doi:10.5441/002/icdt.2014.22](https://doi.org/10.5441/002/icdt.2014.22) (Theorem 1 (monotone formula lower bound), Theorem 2 (PosBool circuits), Theorem 3 (no finite expressions specializing to Why(X)), Theorem 4 (Sorp circuits) and Theorem 5 (Why(X) circuits)).
