# Feasible seat vector

Let $s(0), s(1), \dots$ be a sequence of real numbers, such as a [signpost sequence](signpost-sequence.md), let $v = (v_j)$ assign a real weight to each of finitely many parties, with support $\mathrm{supp}(v) = \{j : v_j > 0\}$, and let $h \in \mathbb{N}$ be a house size. A seat vector $x = (x_j)$, with $x_j \in \mathbb{N}$ seats for party $j$, is *feasible* if $\sum_j x_j = h$ and

- when $s(1) > 0$, every party with a seat has positive weight: $\{j : x_j > 0\} \subseteq \mathrm{supp}(v)$;
- otherwise (for a signpost sequence, when $s(1) = 0$), the parties with a seat are exactly those of positive weight: $\{j : x_j > 0\} = \mathrm{supp}(v)$.

The seat vectors that satisfy the condition on seats and weights form the set $\mathbb{N}^\ell_v$, $\ell$ being the number of parties. The house size assumption, $h \ge \#\mathrm{supp}(v)$ when $s(1) = 0$, is not part of the definition, nor are nonnegative weights; the theorems that need them assume them.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>. Section 3 (vector problems and the house size assumption).
