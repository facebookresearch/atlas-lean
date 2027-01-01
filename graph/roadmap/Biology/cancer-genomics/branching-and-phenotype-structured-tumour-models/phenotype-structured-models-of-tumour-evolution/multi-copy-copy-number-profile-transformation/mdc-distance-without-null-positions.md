# The MEDICC distance between profiles without null positions

Let $d(u,v)$ be the [transformation distance](../part-02/distance.md) of copy-number profiles $u,v\in\mathbb N^n$, $n\ge0$, for the [cost function mdc](../part-02/mdc.md), so that events change all positive entries of an interval of positions by $1$ or by $-1$, each at cost $1$, and a null position stays null.

1. If $d(c,u)<\infty$ and $u$ has [no null position](../part-02/no-null-position.md), then $c$ has no null position.
2. If $u$ and $v$ have no null positions, then, with $w=v-u$ and $w_0=w_{n+1}=0$,

    $$
    d(u,v)=\frac12\sum_{i=0}^{n}|w_{i+1}-w_i| ,
    $$

    the [least number of signed intervals](../../../../../Combinatorics/elementary-enumeration/least-signed-interval-decomposition-of-an-integer-vector.md) summing to $w$. For $n=0$ both sides are $0$. An optimal sequence can apply all its amplifications before all its deletions. In particular $d(u,v)=d(v,u)$ and $d(u,v)\le d(u,c)+d(c,v)$ for profiles $c$ without null positions.

## Depends on

- [Transformation distance](../part-02/distance.md)
- [The MEDICC cost function](../part-02/mdc.md)
- [Applying an event](../part-02/apply.md)
- [Profiles without null positions](../part-02/no-null-position.md)
- [Cost of a sequence of events](../part-02/seq-cost.md) and [cost of an event](../part-02/event-cost.md)

## Proof depends on

- [Zero absorption](../part-02/apply-seq-eq-zero.md), for item 1
- [Additivity without null positions](../part-02/apply-seq-eq-add-net-change.md), for the sum of the events of a sequence that ends in a profile without null positions
- [Least number of signed intervals summing to an integer vector](../../../../../Combinatorics/elementary-enumeration/least-signed-interval-decomposition-of-an-integer-vector.md)

## Related results

- [Amp-first reordering](../part-02/apply-seq-eq-of-is-amp-first-reordering.md): the amplifications of a given sequence can be moved to the front without changing its result. Here an optimal sequence is constructed in this order.

## Expansion

- Source check: look for the formula for the MEDICC distance in the literature cited by the source below, with an exact place.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889), sections "Preliminary notions" and "Minimum cost transformations", for the model, as background.
- The statement and its proof are derived here.
