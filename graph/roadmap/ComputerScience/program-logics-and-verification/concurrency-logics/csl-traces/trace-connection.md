# Connection between global and local traces

Fix a well-formed resource context $\Gamma$. Consider a trace $\alpha$ with
resource actions on names in $\Gamma$. Start with no resources held and
a global state $(s,h)$, with the protected identifiers and free identifiers
of the invariants in the store. Write $s^-=s\setminus O(\Gamma)$ for the
store with all protected identifiers removed, and $\uplus$ for disjoint
union. Suppose

$$
h=h_L\uplus h_R,\qquad s,h_R\models I(\Gamma),
$$

where $I(\Gamma)$ separates the resource invariants. Use the same trace
locally from $(s^-,h_L)$.

- If the global run aborts, a local run aborts.
- If the global run ends in $(s',h')$ with no resources held, then either
  a local run aborts or there is a split $h'=h'_L\uplus h'_R$ such that
  $s',h'_R\models I(\Gamma)$ and a local run ends in $((s')^-,h'_L)$
  with no resources held.

The abort clause includes errors on finite prefixes of infinite traces.
The successful-outcome clause is for finite traces.

## Depends on

- [Action traces of parallel heap commands](command-traces.md)
- [Resource contexts and local validity](local-validity.md)
- [Separating conjunction](../../hoare-style-program-logics-and-verification-conditions/separation-logic/star.md)

## Proof depends on

- The one-action connection property, with the invariant heap for the
  resources not currently held (Brookes, Lemma 26).

## Sources

- S. Brookes, [*A semantics for concurrent separation logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/brookes/www/papers/seplogicrevisedfinal.pdf),
  author copy from the author's CMU page, §13, pp. 62–63,
  Lemma 26 and Corollary 27 (projection, split and outcomes), §§4.3 and
  10.1 (abort on infinite traces).
  Journal version: *Theoretical Computer Science* 375(1–3) (2007),
  pp. 227–270 (not read; unverified).
