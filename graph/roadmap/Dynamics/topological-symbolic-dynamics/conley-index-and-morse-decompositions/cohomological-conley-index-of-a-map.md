# Cohomological Conley index of an isolated invariant set of a homeomorphism

For a homeomorphism, the Conley index of an isolated invariant set is the cohomology of an index pair modulo the generalized kernel of the index map, together with the automorphism that the index map induces on that quotient.

Let $d \ge 1$, let $f : \mathbb{R}^d \to \mathbb{R}^d$ be a homeomorphism, let $N \subseteq \mathbb{R}^d$ be an isolating neighborhood for $f$, and let $S = \mathrm{Inv}(N,f)$, as in [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md). Write $H^*$ for Alexander–Spanier cohomology with a fixed coefficient group.

A pair $P = (P_1,P_2)$ of compact subsets of $N$ with $P_2 \subseteq P_1$ is an *index pair* (in $N$) if

1. for $i = 1, 2$: if $x \in P_i$ and $f(x) \in N$, then $f(x) \in P_i$;
2. if $x \in P_1$ and $f(x) \notin N$, then $x \in P_2$; and
3. $\mathrm{Inv}(N,f) \subseteq \operatorname{int}(P_1 \setminus P_2)$.

For an index pair $P$, let $i_P : (P_1,P_2) \to (P_1 \cup f(P_2),\, P_2 \cup f(P_2))$ be the inclusion and $f_P : (P_1,P_2) \to (P_1 \cup f(P_2),\, P_2 \cup f(P_2))$ the map of pairs given by $f$. The inclusion $i_P$ is an excision for Alexander–Spanier cohomology, so $H^*(i_P)$ is invertible, and the *index map* of $P$ is

$$I_P = H^*(f_P) \circ H^*(i_P)^{-1} : H^*(P_1,P_2) \to H^*(P_1,P_2).$$

Its *generalized kernel* is $\operatorname{gker}(I_P) = \bigcup_{m \ge 1} \ker I_P^m$. The *cohomological Conley index* of $S$ is the pair

$$CH^*(S,f) = \bigl(H^*(P_1,P_2)/\operatorname{gker}(I_P),\ [I_P]\bigr),$$

where $[I_P]$ is the automorphism of the quotient $H^*(P_1,P_2)/\operatorname{gker}(I_P)$ induced by $I_P$.

## Remarks

The source's claims beyond the statement above. Mrozek and Pilarczyk (§3) also define invariant parts, isolating neighborhoods, index pairs and an index map for multivalued maps, and quote Theorem 3.1 (from M. Mrozek, Computers and Mathematics 32 (1996)) on the inheritance of these notions by single-valued selectors. The source states that theorem for a collection of multivalued maps whose defining hypotheses it does not restate, so the multivalued statements are not part of this page. Mischaikow (§5, pp. 15–16) describes A. Szymczak's homotopy version of the index for maps, built from the quotient $N/L$ of an index pair together with the map it induces, up to an equivalence of such pairs; for maps the topology of $N/L$ alone is not an invariant.

## Depends on

- [Isolating neighborhood and isolated invariant set](isolating-neighborhood.md)

## Proof depends on

None.

## Sources

- M. Mrozek and P. Pilarczyk, "The Conley index and rigorous numerics of attracting periodic orbits", in *Variational and Topological Methods in the Study of Nonlinear Phenomena* (Pisa, 2000), Progress in Nonlinear Differential Equations and Their Applications 49, Birkhäuser, Boston (2002), 65–74, §3 (index pair for a homeomorphism, the index map through Alexander–Spanier cohomology, the generalized kernel, the cohomological Conley index).
- K. Mischaikow, "The Conley index theory: a brief introduction", in *Conley Index Theory*, Banach Center Publications 47, Institute of Mathematics, Polish Academy of Sciences, Warszawa (1999), 9–19, §5, pp. 15–16 (discrete index pairs and Szymczak's index for maps; the example $x \mapsto x + 1$ showing that $N/L$ alone is not an invariant), <http://matwbn.icm.edu.pl/ksiazki/bcp/bcp47/bcp4711.pdf>.
