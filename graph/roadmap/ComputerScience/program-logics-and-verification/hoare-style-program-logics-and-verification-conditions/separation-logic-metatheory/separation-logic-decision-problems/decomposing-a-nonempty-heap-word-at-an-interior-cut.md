# Decomposing a nonempty heap word at an interior cut

Use [structures with two fields per cell](progressing-connected-established-entailment.md).
Let $x,y,\hat 0,\hat 1,z$ be distinct variables and let the store $s$ be defined on the first
four. Let $h$ be a heap and let $u,v$ be nonempty binary words.

The structure $(s,h)$ [encodes](heap-segment-encoding-a-binary-word.md) the concatenation $uv$
from $x$ to $y$ if and only if there exist a location $c\ne s(\bot)$ and heaps $h_u,h_v$ such that,
with $s'=s[z\leftarrow c]$,

- $h_u$ and $h_v$ have disjoint domains and their union is exactly $h$;
- $(s',h_u)$ encodes $u$ from $x$ to $z$;
- $(s',h_v)$ encodes $v$ from $z$ to $y$.

The last cell of the first segment points to $c$, the first address allocated by the
second. Only allocated domains must be disjoint. The endpoint $s(y)$ may be allocated
in either segment, and $s(\hat 0)$ and $s(\hat 1)$ may coincide.

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md), for stores and heaps.
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md)

## Proof depends on

None.

## Expansion

Separate restriction to the two sets of allocated addresses from reassembly of the two
location sequences at their common endpoint.

## Sources

The lemma is derived here. The [heap encoding](heap-segment-encoding-a-binary-word.md) supplies
the conventions. For the context of the reduction, see the source named on the page about the
[entailment problem of a binary Greibach grammar](entailment-problem-of-a-greibach-grammar.md) (not read; unverified).
