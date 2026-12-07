# Tight closure is a normal form for integer octagons

Over the integers, tightening odd unary diagonal-pair bounds to the greatest even integer below them extends Miné's strong closure into tight closure, giving an $O(N^3)$ exact integer emptiness decision procedure and canonical normal form for $\mathbb{Z}$-octagons.

Let $m^+$ be a coherent $2N \times 2N$ DBM over $\mathbb{I} = \mathbb{Z}$ encoding [octagonal constraints](../octagon-domain.md) over $V = \{v_0, \dots, v_{N-1}\}$, with integer concretization $D^+_{\mathbb{Z}}(m^+) \subseteq \mathbb{Z}^N$ and paired index involution $\bar\imath = i \oplus 1$ (so $m^+_{2k, 2k+1}$ bounds $-2 v_k$ and $m^+_{2k+1, 2k}$ bounds $2 v_k$).

A coherent integer DBM $m^+$ is *tightly closed* if:

1. $m^+_{i i} = 0$ and $m^+_{i j} \le m^+_{i k} + m^+_{k j}$ for all $i, j, k \in \{0, \dots, 2N-1\}$;
2. every finite unary bound $m^+_{i \bar\imath}$ is an even integer ($2 \mid m^+_{i \bar\imath}$);
3. $m^+_{i j} \le \lfloor m^+_{i \bar\imath} / 2 \rfloor + \lfloor m^+_{\bar\jmath j} / 2 \rfloor$ for all $i, j$ (with $\lfloor +\infty / 2 \rfloor = +\infty$).

Define the *tight closure* $(m^+)^\diamond$ in $O(N^3)$ time by: (a) computing the shortest-path closure $n$ of $m^+$ (returning $\bot$ if $n_{i i} < 0$ for some $i$); (b) tightening unary bounds $n'_{i \bar\imath} = 2 \lfloor n_{i \bar\imath} / 2 \rfloor$ for every $i$ (returning $\bot$ if $n'_{i \bar\imath} + n'_{\bar\imath i} < 0$ for some $i$); and (c) setting $(m^+)^\diamond_{i j} = \min\bigl(n_{i j},\, (n'_{i \bar\imath} + n'_{\bar\jmath j}) / 2\bigr)$ for all $i, j$. Then:

1. **Exact integer emptiness.** $D^+_{\mathbb{Z}}(m^+) = \emptyset$ if and only if step (a) finds a strictly negative cycle or step (b) finds $n'_{i \bar\imath} + n'_{\bar\imath i} < 0$ (for example, $2x \le 1$ and $-2x \le -1$ is feasible over $\mathbb{Q}$ at $x = 1/2$, while tight closure rounds to $2x \le 0$ and $-2x \le -2$, detecting $0 + (-2) < 0$).
2. **Canonical normal form.** Whenever $D^+_{\mathbb{Z}}(m^+) \neq \emptyset$, $(m^+)^\diamond$ is tightly closed, satisfies $D^+_{\mathbb{Z}}((m^+)^\diamond) = D^+_{\mathbb{Z}}(m^+)$, and is the unique pointwise least coherent integer DBM with integer concretization $D^+_{\mathbb{Z}}(m^+)$. In particular, for nonempty integer octagons, $D^+_{\mathbb{Z}}(m^+) \subseteq D^+_{\mathbb{Z}}(q^+)$ iff $(m^+)^\diamond \le q^+$ entrywise.

## Depends on

- [Difference-bound matrices and octagons](../../static-analysis/sound-optimal-and-complete-abstractions/difference-bound-matrices-and-octagons.md)
- [Strong closure is a normal form for octagons](../../static-analysis/sound-optimal-and-complete-abstractions/strong-closure-is-a-normal-form-for-octagons.md)
- [Signed concretization of a difference-bound matrix](../octagon-domain.md)

## Proof depends on

- [Strong closure is a normal form for octagons](../../static-analysis/sound-optimal-and-complete-abstractions/strong-closure-is-a-normal-form-for-octagons.md)
- [Emptiness of octagons](../../static-analysis/sound-optimal-and-complete-abstractions/emptiness-of-octagons.md)
- [Coherence of a signed difference-bound matrix](../is-coherent.md)

## Sources

- R. Bagnara, P. M. Hill, and E. Zaffanella, "Weakly-relational shapes for numeric abstractions: improved algorithms and proofs of correctness", *Formal Methods in System Design* 35(3):279–323, 2009, Section 5, <https://doi.org/10.1007/s10703-009-0073-1>
- A. Miné, "The octagon abstract domain", *Higher-Order and Symbolic Computation* 19(1):31–100, 2006, Section 4.4, <https://doi.org/10.1007/s10990-006-8609-1>
