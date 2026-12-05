# Reconciling decoded pointers by a finite map fold

Scan pointers once. At each occasion, store the first decoded payload and the set of all supporting source pointers. An incompatible later payload rejects the input rather than replacing the earlier one.

Fix a deterministic [release decoder](release-dictionary-decoding.md), decidable equality on occasion keys, payloads and pointers, and a finite input list. The state is either $\mathsf{failed}$ or $\mathsf{ok}(M)$, where $M$ is a finite partial map from occasion keys to `(unit, cell, finite set of pointers)`. Define a left fold with initial state $\mathsf{ok}(\varnothing)$ and the following exhaustive step on pointer $s$:

1. From $\mathsf{failed}$ return $\mathsf{failed}$. If decoding $s$ fails, also return $\mathsf{failed}$.
2. Otherwise the state is $\mathsf{ok}(M)$ and $D(s)=(o,u,v)$. If $M(o)$ is absent, set $M(o)=(u,v,\{s\})$.
3. If $M(o)=(u',v',F)$, test $(u,v)=(u',v')$. On equality set $M(o)=(u,v,F\cup\{s\})$; on inequality return $\mathsf{failed}$. A successful step leaves every other entry unchanged and returns the updated map wrapped in $\mathsf{ok}$.

The output is the terminal state, with no partial map returned on failure. Each recursive call consumes one list element. The definition does not require hashing, sorting, a finite universe of unused keys, or an iteration order on a map.

## Trace

Suppose two source pointers decode to occasion `c`, tile `v`, eight spots. The first creates a singleton source set, the second adds its pointer, and replaying the first does not enlarge that set. Changing the second to a known zero or a missing cell leads to failure; neither is a wildcard. An empty input succeeds with an empty map. Comparing raw counts before decoding instead would reject eight singles versus four pairs.

## Depends on

- [Decoding a row with its release dictionary](release-dictionary-decoding.md)

## Proof depends on

None.

## Sources

- [W3C, *XPath and XQuery Functions and Operators 3.1* (2017), `fn:fold-left` and §17.1.8 `map:put`](https://www.w3.org/TR/2017/REC-xpath-functions-31-20170321/#func-fold-left): a fold threads an accumulator; [`map:put`](https://www.w3.org/TR/2017/REC-xpath-functions-31-20170321/#func-map-put) replaces one binding while retaining the rest. The equality test and set union here specify the accumulator action, not the standard's default duplicate policy.
- [Abiteboul, Hull and Vianu, *Foundations of Databases*, §8.2, Definition 8.2.1](https://webdam.di.ens.fr/Alice/pdfs/Chapter-8.pdf): the guard compares exactly the attributes required to agree on a repeated determinant.
