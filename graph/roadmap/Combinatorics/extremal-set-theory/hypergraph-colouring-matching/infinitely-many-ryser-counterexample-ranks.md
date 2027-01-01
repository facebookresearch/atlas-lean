# Infinitely many ranks admit intersecting Ryser counterexamples

There are infinitely many positive integers $r$ for which a finite nonempty hypergraph is $r$-uniform and admits a part map to $r$ labels assigning exactly one vertex of each label to every edge, is intersecting, has a vertex cover, and has matching number one and cover number $r>(r-1)\nu$.

## Depends on

- Vertex covers, pairwise disjoint matchings and the finite part map.

## Proof depends on

- [Counterexamples in odd extension degrees](odd-extension-ryser-counterexamples.md)

## Proof outline

Fix one admissible prime and show that arbitrarily large odd degrees yield distinct ranks with the same exact witness predicate.

- A sufficiently large prime congruent to two modulo three, and strict growth of its powers along odd degrees.

## Sources

- [Claimed statement: `OAI.RyserOdd.eventualOddFailures_and_infinite`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RyserOddExtensions.lean#L61-L69)
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/162.md)
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
