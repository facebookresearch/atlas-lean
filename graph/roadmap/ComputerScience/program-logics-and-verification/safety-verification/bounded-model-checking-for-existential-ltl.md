# Bounded model checking for existential LTL

Let $M$ be a Kripke structure whose states are all $n$-bit vectors, with $n\ge0$.
For $n=0$ there is one empty vector. Boolean formulas specify the initial set
(possibly empty), transitions on pairs of states and the truth of each atomic
proposition. Assume that every state has a successor. Let $f$ be an LTL formula.

Write $M\models_k\mathbf E f$ if some path $s_0,\ldots,s_k$ of exactly $k$
transitions starts in the initial set and satisfies $f$ at position zero as
follows. Earlier states may repeat.

- If $s_k\to s_l$ for some $0\le l\le k$, at least one such choice of $l$ must
  give an infinite path satisfying $f$ by repeating $s_l,\ldots,s_k$.
- Only when there is no such edge do we use the finite prefix. Push negations
  to atoms. At position $i$ both next and negated next require $i\lt k$ and
  test the operand or its negation, respectively, at $i+1$. The formula
  $g\,\mathbf U\,h$ needs a witness $j$ with $i\le j\le k$, with $h$ at $j$
  and $g$ from $i$ up to but not including $j$. Its negation needs $\neg g$
  at such a $j$ and $\neg h$ from $i$ through $j$, inclusive. These rules
  interpret negation rather than complementing the finite verdict.

The propositional encoding $[\![M,f]\!]_k$ uses a copy of the state bits at
each position. It conjoins the initial predicate and $k$ transition constraints
with a disjunction: the no-back-edge condition and the prefix translation of
$f$, or, for each $l\le k$, the edge $s_k\to s_l$ and the translation of $f$
for that loop.

Then $M\models\mathbf E f$ (some infinite path from an initial state satisfies
$f$) if and only if $M\models_k\mathbf E f$ for some natural number $k$.
For every natural number $k$, including zero, $[\![M,f]\!]_k$ is satisfiable
if and only if $M\models_k\mathbf E f$.

## Sources

- A. Biere, A. Cimatti, E. Clarke and Y. Zhu, "Symbolic model checking without BDDs", *TACAS 1999*, LNCS 1579, Springer, 1999, Definitions 1 and 4–15, Theorem 9, Theorem 16 and Corollary 17 (not read; unverified), <https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf>
