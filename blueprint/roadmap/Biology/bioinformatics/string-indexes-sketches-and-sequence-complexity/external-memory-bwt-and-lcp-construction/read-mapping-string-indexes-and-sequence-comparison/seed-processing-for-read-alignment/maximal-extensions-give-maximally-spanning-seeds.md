# Maximal extensions give maximally spanning seeds

This page concerns seeding for read alignment with a full-text index of a reference. It asks whether the seeds found from one query position, by maximal backward and forward extensions in both orders, reach as far left and as far right as any exact match that covers that position.

**Setting.** Let $Q$ be the query and $R$ the reference, and let $\Sigma_Q$ and $\Sigma_R$ be the sets of characters of $Q$ and $R$. We assume that every character of $Q$ occurs in $R$: $\Sigma_Q \subseteq \Sigma_R$. A seed is a triple $(q, r, l)$ with $q, r \in \mathbb{N}_0$ and $l \in \mathbb{N}$ (so $l \ge 1$), stating that the query $Q$ on $[q, q + l)$ equals the reference $R$ on $[r, r + l)$. A seed $(q, r, l)$ covers (spans) query position $i$ if $q \le i < q + l$. For a string $s$ let $O_{R,s}$ be the set of positions of the occurrences of $s$ in $R$, where the position of an occurrence is the index of its first character. A full-text index $I_R$ of $R$ (such as an FMD-index) returns $O_{R,c}$ for a single character $c$, and supports, in $O(1)$ each, backward extension, which maps a character $c$ and $O_{R,s}$ to $O_{R,cs}$, and forward extension, which maps them to $O_{R,sc}$; here $cs$ and $sc$ denote string concatenation, and each set $O_{R,s}$ is represented implicitly (for example as a suffix array interval). For a seed set $S$ let $S.\mathrm{begin} = \min\{q\}$ and $S.\mathrm{end} = \max\{q + l\}$ over its seeds $(q, r, l)$.

- $S$ is **maximally spanning** with respect to $i$ if every seed of $S$ covers $i$ and no seed covering $i$ starts before $S.\mathrm{begin}$ or ends after $S.\mathrm{end}$.

**Procedure.** A maximal backward (forward) extension from query position $i$ starts from the character of $Q$ at position $i$ and repeats backward (forward) extension by the next query character to the left (right) while the extension yields a non-empty set of occurrences. The procedure MAXIMALLY-SPANNING$(I_R, Q, i)$ works as follows. From position $i$, extend maximally backwards and then maximally forwards, giving a seed set with a common query interval; repeat in the opposite order; return the union.

**Theorem.** Let $S'$ be the set of all seeds that span query position $i$ ($0 \le q' \le i < q' + l' \le |Q|$) and $S$ the output of the procedure. No seed of $S'$ has $q' < S.\mathrm{begin}$ or $q' + l' > S.\mathrm{end}$; that is, $S$ is maximally spanning for $i$.

## Depends on

- [FM-index backward search](../../../../../../ComputerScience/string-algorithms/burrows-wheeler-transform-and-fm-index/backward-search.md)

## Proof depends on

None.

## Expansion

The theorem follows because a maximal extension stops only when the next character yields no occurrence, so a seed through $i$ reaching further left (or right) would contradict maximality of the backward (forward) phase.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", Nature Communications 10 (2019) 1939, Methods, "Seeding", Corollary 1, <https://doi.org/10.1038/s41467-019-09977-2> (PMC6486643).
