# Cyclic correspondence reduces to recurrence with one or two lossy channels

Let $M$ be a finite alphabet and $(x_i,y_i)_{1\le i\le n}$ a list of pairs
of words over $M$. Allow $n=0$ and empty words on either side. A solution
consists of $k\ge 1$ indices $i_1,\ldots,i_k$ in $\{1,\ldots,n\}$, with
repetition allowed, and words $u,v$ (possibly empty) such that

$$
x_{i_1}\cdots x_{i_k}=uv,\qquad y_{i_1}\cdots y_{i_k}=vu.
$$

Equivalently, the list gives the images of the index letters under the two
morphisms of the conjugate Post correspondence problem.

Let $P$ be the set of natural numbers coding lists with a solution. Number
the letters from zero. Write the alphabet size and $n$, then, in index order,
each $x_i$ followed by $y_i$, writing a word as its length followed by its
letters. Write each number $r$ as $1^r0$ and prefix the resulting bit string
with a single $1$ to form a binary numeral. Reject zero, incomplete data,
out-of-range letters and trailing bits.

There is a total function $T$ on natural numbers, computable by a finite
multi-stack machine, that outputs the following two-channel recurrent state
problem (RSP) instance. Use the RSP encoding, channels $c,d$, distinct initial
and designated controls $s_0,s_1$, respectively, and no visible actions.

For a malformed code or an empty list, use one message symbol and no
transitions. For a valid nonempty list, use message alphabet $M$ and the
following transitions:

- At $s_0$ allow a loop sending any one letter to either channel and an
  internal move to $s_1$.
- For each pair use a path from $s_1$ back to $s_1$ with operations
  $c!x_i$, $c?y_i$, $d!y_i$, $d?x_i$, in order. Expand sends and receives
  into single letters from left to right, omitting empty words. **If $x_i$
  is empty, prepend one internal move** to the path. In particular a pair of
  empty words gives an internal loop. Every intermediate control is fresh
  and private to its path.

These are all the control transitions. Both channels start empty and messages
can be lost anywhere. There is also a total function $U$ on natural numbers,
computable by a finite multi-stack machine, always producing a valid RSP
instance with exactly one channel. For every natural number $a$,

$$
a\in P \quad\Longleftrightarrow\quad T(a)\in 2\text{-RSP}
\quad\Longleftrightarrow\quad U(a)\in 1\text{-RSP}.
$$

## Depends on

- [Domino (Post correspondence problem)](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [The conjugate Post correspondence problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/conjugate-post-correspondence-problem-is-undecidable.md) for the problem definition only
- [Lossy channel systems](../lossy-channel-systems.md)
- [Operation](../../operation.md)
- [The recurrent state problem for lossy channel systems](../lossy-channel-recurrent-state-problem.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Simulating two lossy channels with one for recurrence](one-channel-simulation.md)
- [Cyclic correspondence and recurrence in the two-channel checker](../two-channel-cyclic-correspondence-checker.md) for nonempty lists of pairs of nonempty words
- [A map to a smaller finite set has a collision](../../../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)
- [Cancelling a shared word up to cyclic shift](../cancellation-up-to-cyclic-shift.md)
- [Recursive functions are Turing-computable](../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

Separate the code translation from the return-path properties of the modified
checker: realizing a solution by a loss-free cycle and extracting one from
repeated visits to $s_1$ when some pair contains an empty word.

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, [*On Bi-infinite and Conjugate Post Correspondence Problems*](https://arxiv.org/abs/2111.04484v3), arXiv:2111.04484v3 (2022), §1, pp. 2–3, the index alphabet convention after Problem 1 and conjugacy in Problem 3.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable Verification Problems for Programs with Unreliable Channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), authors' ICALP 1994 copy, §2, Definition 2.1 and computation conventions; §4, definitions of RSP and cyclic correspondence preceding Theorem 4.1.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable Verification Problems for Programs with Unreliable Channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), Uppsala University revised research report (1996 file), §4.4, pp. 12–14 and Figure 1, p. 27, for the two-channel checker's word operations and initial guesses. The reduction theorem is derived here, including the input coding, paths for empty words and handling of the empty list.
