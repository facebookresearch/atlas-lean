# Arya et al. locality gap of local search for k-median

Arya, Garg, Khandekar, Meyerson, Munagala and Pandit show that local search for metric $k$-median that swaps up to $p$ facilities at a time has locality gap exactly $3 + 2/p$, and that local search for facility location with add, drop and swap moves has locality gap $3$.

**Theorem (Arya, Garg, Khandekar, Meyerson, Munagala and Pandit, 2004).** *($k$-median.)* Let $F$ (facilities) and $C$ (clients) be finite sets with a metric $d$ on $F \cup C$, and let $k$ and $p$ be integers with $1 \le p \le k \le |F|$. For $S \subseteq F$ with $|S| = k$ let $\mathrm{cost}(S) = \sum_{j \in C} \min_{i \in S} d(i, j)$, and let $\mathrm{OPT}$ be the minimum cost. Call $S$ *$p$-swap locally optimal* if $\mathrm{cost}(S \setminus A \cup B) \ge \mathrm{cost}(S)$ for all $A \subseteq S$ and $B \subseteq F \setminus S$ with $|A| = |B| \le p$. Then every $p$-swap locally optimal $S$ satisfies

$$
\mathrm{cost}(S) \le \Big(3 + \frac{2}{p}\Big)\,\mathrm{OPT},
$$

and for each fixed $p \ge 1$ the constant $3 + 2/p$ cannot be lowered: the locality gap for $p$-swaps, the supremum of $\mathrm{cost}(S)/\mathrm{OPT}$ over all instances (with $k \ge p$ arbitrary, the number of facilities arbitrary, and $\mathrm{OPT} \gt 0$) and all $p$-swap locally optimal $S$, equals $3 + 2/p$ (in particular $5$ for single swaps). The supremum is attained only as $k$ grows: for instance, when $p = k$ every size-$k$ set is reachable by one swap, so $p$-swap locally optimal sets are optimal.

*(Facility location.)* For a metric UFL instance (facilities with opening costs $f_i \ge 0$, clients, metric connection costs), call a nonempty set $S$ of open facilities locally optimal if no single move, adding one facility, dropping one facility or swapping one open facility for a closed one, decreases the total cost. Then every locally optimal $S$ has cost at most $3\,\mathrm{OPT}$, and the locality gap of this local search equals $3$.

## Expansion

For $k$-median, fix an optimal solution $O$ and a locally optimal $S$, and let $\sigma(j) \in S$ and $\sigma^{\ast}(j) \in O$ be the facilities serving client $j$. For $o \in O$ let $\pi(o) \in S$ be a facility of $S$ nearest to $o$; say $s \in S$ captures $o$ if $\pi(o) = s$. The source chooses a family of swaps $(A, B)$ with $|A| = |B| \le p$ such that every $o \in O$ appears in exactly one $B$ with suitable multipliers, every $s \in S$ is swapped out with total multiplier at most $1 + 1/p$, and, crucially, each facility of $A$ captures only facilities of $B$ (or none). For a swap $(A, B)$, local optimality gives $\mathrm{cost}(S \setminus A \cup B) - \mathrm{cost}(S) \ge 0$. Bound the new cost by an explicit reassignment: a client $j$ with $\sigma^{\ast}(j) \in B$ moves to $\sigma^{\ast}(j)$; a client $j$ with $\sigma(j) \in A$ and $o = \sigma^{\ast}(j) \notin B$ moves to $\pi(o)$, which is still open because $\pi(o) \in A$ would mean that a facility of $A$ captures $o \notin B$. By the triangle inequality and the choice of $\pi(o)$ as nearest to $o$,

$$
d(j, \pi(o)) \le d(j, o) + d(o, \pi(o)) \le d(j, o) + d(o, \sigma(j)) \le 2\,d(j, o) + d(j, \sigma(j)).
$$

Summing all swap inequalities with their multipliers yields $\mathrm{cost}(S) \le (3 + 2/p)\,\mathrm{OPT}$; matching instances with $k \to \infty$ show tightness for fixed $p$. For facility location, the add moves give $C_S \le F_O + C_O$, and the drop and swap moves give $F_S \le F_O + 2C_O$ via a similar pairing, so $F_S + C_S \le 2F_O + 3C_O \le 3\,\mathrm{OPT}$. Accepting only moves that improve the cost by a factor $1 - \varepsilon/\mathrm{poly}(n)$ turns either analysis into a polynomial-time algorithm losing $\varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Metric $k$-median and metric UFL objectives, $p$-swap and add/drop/swap neighbourhoods, and the definition of locality gap.
- The swap construction with capture-respecting swaps and multipliers.
- The reassignment bound via $\pi(o)$ and the triangle inequality.
- Tight instances showing the locality gaps $3 + 2/p$ (for fixed $p$, as $k$ grows) and $3$.

## Depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Proof depends on

- [Formulation and LP lower bound for uncapacitated facility location](../../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md)

## Sources

- V. Arya, N. Garg, R. Khandekar, A. Meyerson, K. Munagala and V. Pandit, "Local search heuristics for k-median and facility location problems", SIAM Journal on Computing 33(3) (2004), 544–562, [https://doi.org/10.1137/s0097539702416402](https://doi.org/10.1137/s0097539702416402) (main theorems on the locality gaps $3 + 2/p$ for $k$-median with $p$-swaps and $3$ for facility location, stated in Section 1; the swap construction and tight examples in the body).
