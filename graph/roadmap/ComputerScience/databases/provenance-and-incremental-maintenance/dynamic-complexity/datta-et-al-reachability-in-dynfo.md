# Datta-Kulkarni-Mukherjee-Schwentick-Zeume: reachability is in DynFO

Reachability in directed graphs can be maintained under single-edge insertions and deletions by first-order update formulas over initially empty auxiliary relations, which places it in DynFO and settles a conjecture of Patnaik and Immerman.

**Theorem (Datta, Kulkarni, Mukherjee, Schwentick and Zeume, 2018).** Fix a finite domain $D$. The input is a directed graph $(D, E)$ that starts with $E = \emptyset$ and changes by single-edge insertions and deletions. A *dynamic program* has finitely many auxiliary relation symbols and, for each auxiliary relation $T$ and each kind of change, a first-order update formula $\varphi(\vec{x}, \vec{y})$ over the input and auxiliary relations; after a change on the tuple $\vec{a}$, the new value of $T$ is $\{\vec{b} : (I, A) \models \varphi(\vec{a}, \vec{b})\}$, evaluated in the current state $(I, A)$ with the changed tuple $\vec{a}$ as parameter. A program *maintains* a $k$-ary query $q$ if it has a designated $k$-ary auxiliary relation $Q$ such that, for every non-empty sequence $\alpha$ of changes applied to the empty graph, starting from the state in which every auxiliary relation is empty, the value of $Q$ after $\alpha$ equals $q$ on the resulting graph. $\mathsf{DynFO}$ is the class of queries maintained by such programs with all auxiliary relations initially empty. $\mathsf{DynFO}(+, \times)$ is the same, except that three auxiliary relations are initialized as a linear order on $D$ and the corresponding addition and multiplication relations; all other auxiliary relations are initially empty. Let $\mathrm{Reach}$ be the query returning all pairs $(u, v)$ such that there is a directed path from $u$ to $v$, a path of length $0$ included, so that $(u, u) \in \mathrm{Reach}$ for every $u \in D$. Then:

1. $\mathrm{Reach} \in \mathsf{DynFO}(+, \times)$.
2. $\mathrm{Reach} \in \mathsf{DynFO}$.

The requirement is imposed only after non-empty change sequences. This is the source's convention, so the designated relation $Q$, which is empty before the first change, need not contain the diagonal at that point; from the first change on, an update formula for $Q$ can supply the diagonal through the disjunct $x = y$. The source remarks that one may instead use an extra first-order formula computing the answer from the auxiliary and input structure, with the requirement imposed after every sequence including the empty one. For $\mathrm{Reach}$ that formula can be $x = y \vee \mathrm{ReachPos}(x, y)$ over a maintained relation $\mathrm{ReachPos}$ of pairs joined by a non-empty path, which is correctly empty at the start. The proof below targets the designated relation under non-empty sequences.

## Expansion

The proof (Theorem 5) has four steps. (1) $\mathrm{Reach}$ reduces to the rank of an integer matrix by a bounded-expansion first-order truth-table reduction using arithmetic: with $n = |D|$, $A_G$ the $n \times n$ adjacency matrix (which may have nonzero diagonal entries, since $E$ may contain loops) and $B = (n + 1)I - A_G$, the matrix $\frac{1}{n+1} A_G$ has nonnegative entries and every row sum at most $\frac{n}{n+1} < 1$, so $B$ is strictly diagonally dominant, hence invertible, and $B^{-1} = \frac{1}{n+1} \sum_{i \ge 0} \bigl(\frac{1}{n+1} A_G\bigr)^i$. Therefore $t$ is reachable from $s$ if and only if $(B^{-1})[s, t] \ne 0$, the $i = 0$ term giving the diagonal. This holds if and only if the $(n + 1) \times (n + 1)$ matrix $B^{+st}$ obtained from $B$ by adding the row $e_s^{\top}$ and then the column $e_t$, whose bottom-right entry is $0$, has rank $n + 1$: since $B$ has rank $n$, this rank condition says that $e_t$ is not in the column space of $B$ extended by the row $e_s^{\top}$, that is, that the solution $x = B^{-1} e_t$ has $x[s] \ne 0$. The source writes $B = nI - A_G$, which is invertible for graphs without loops; the shift to $n + 1$ (or, equivalently, ignoring loops, which do not change reflexive reachability) makes the argument valid for every edge relation. (2) That rank reduces to ranks modulo primes of logarithmically many bits. (3) Rank modulo a prime is in $\mathsf{DynFO}$ (Theorem 6), by maintaining a basis of the column space under single-entry changes, each change acting as a rank-one update describable in first-order logic. Steps (1)–(3) give item 1. (4) For every *weakly domain independent* query $q$, that is, one with $q(I) \restriction \mathrm{adom}(I) = q(I \restriction \mathrm{adom}(I))$ for every input $I$, membership in $\mathsf{DynFO}(+, \times)$ implies membership in $\mathsf{DynFO}$ (Proposition 7). The proof builds the arithmetic on an initial segment of the activated elements, those occurring in some change so far, by simulating the given program in threads that are restarted as the set of activated elements grows, without any preprocessing. Reflexive $\mathrm{Reach}$ is weakly domain independent, since restricted to the active domain both sides consist of the same pairs, which gives item 2.

Key unstated prerequisites needed before this node is ready for formalization:

- Dynamic programs, first-order update formulas, the non-empty-sequence maintenance convention, and the classes $\mathsf{DynFO}$ and $\mathsf{DynFO}(+, \times)$.
- Bounded-expansion first-order truth-table reductions and their compatibility with dynamic maintenance.
- The linear-algebra reduction of reachability to matrix rank, and of rational rank to ranks modulo small primes.
- First-order maintenance of rank modulo a prime under single-entry changes (Theorem 6).
- Weak domain independence, activated elements, and the elimination of built-in arithmetic (Proposition 7).

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Datta, R. Kulkarni, A. Mukherjee, T. Schwentick and T. Zeume, "Reachability is in DynFO", *Journal of the ACM* 65(5) (2018), Article 33, [doi:10.1145/3212685](https://doi.org/10.1145/3212685); numbering as in the authors' arXiv version 3, [https://arxiv.org/abs/1502.07467](https://arxiv.org/abs/1502.07467) (§2 for the problem $\mathrm{Reach}$ and weak domain independence; §3.1 for dynamic programs, maintenance after non-empty change sequences with its footnote on the alternative answer formula, and the classes $\mathsf{DynFO}$ and $\mathsf{DynFO}(+, \times)$; Theorem 1 and Theorem 5 with the four-step proof in §4, Theorem 6 and Proposition 7).
