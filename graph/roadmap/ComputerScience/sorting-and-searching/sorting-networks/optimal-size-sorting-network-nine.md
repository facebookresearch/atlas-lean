# Codish–Cruz-Filipe–Frank–Schneider-Kamp: sorting nine inputs requires 25 comparators

Codish, Cruz-Filipe, Frank and Schneider-Kamp proved by a certified computer search that every comparator network sorting 9 inputs has at least 25 comparators, so the known 25-comparator network is optimal; with Van Voorhis's inequality this also settles 29 comparators as optimal for 10 inputs.

**Theorem (Codish–Cruz-Filipe–Frank–Schneider-Kamp, 2016).** A comparator network on $n$ channels is a finite sequence of comparators $(i, j)$ with $1 \le i < j \le n$, each replacing the values on channels $i$ and $j$ by their minimum and maximum respectively; it sorts if it sorts every input sequence of length $n$ over every totally ordered set with at least two elements. Let $S(n)$ be the least number of comparators of a sorting network on $n$ channels. Then

$$
S(9) = 25 .
$$

The lower bound $S(9) \ge 25$ is established by an exhaustive generate-and-prune search over comparator networks, accompanied by a certificate that can be checked independently; the upper bound is given by a known 25-comparator sorting network on 9 channels. Combining $S(9) \ge 25$ with Van Voorhis's inequality $S(n) \ge S(n-1) + \lceil \log_2 n \rceil$ (for $n \ge 2$) gives $S(10) \ge 25 + 4 = 29$, and since a 29-comparator sorting network on 10 channels is known, $S(10) = 29$.

## Expansion

By the $0$-$1$ principle, a comparator network sorts every input over every totally ordered set (with at least two elements) if and only if it sorts all $2^n$ binary sequences, so a network can be identified with the set of binary words it can output. The proof builds networks comparator by comparator, keeping for each prefix the set of binary output vectors; a prefix is discarded when its output set is subsumed, up to a permutation of channels, by the output set of another prefix with no more comparators, since any completion of the former could be transformed into a completion of the latter. With careful symmetry breaking and subsumption tests the search for $n = 9$ completes and shows that no network with at most $24$ comparators sorts, and the authors provide a certificate of the pruning steps that is checked by independent software. The statement for $10$ inputs is the stated combination with Van Voorhis's inequality, whose proof chooses an input channel from which the maximum passes through at least $\lceil \log_2 n \rceil$ comparators, puts the maximum on it, and removes its path with these comparators, reconnecting the other channels.

Key unstated prerequisites needed before this node is ready for formalization:

- The $0$-$1$ principle for comparator networks.
- The subsumption relation on output sets of comparator-network prefixes and its soundness for pruning.
- Van Voorhis's inequality $S(n) \ge S(n-1) + \lceil \log_2 n \rceil$ and the known optimal-size networks on 9 and 10 channels.

## Depends on

None.

## Proof depends on

- [The 0-1 principle](sorting-networks-and-the-zero-one-principle/sorts-of-sorts-bool.md)

## Sources

- M. Codish, L. Cruz-Filipe, M. Frank and P. Schneider-Kamp, “Sorting nine inputs requires twenty-five comparisons”, *Journal of Computer and System Sciences* 82(3) (2016), 551–563, [doi:10.1016/j.jcss.2015.11.014](https://doi.org/10.1016/j.jcss.2015.11.014) (main theorem).
