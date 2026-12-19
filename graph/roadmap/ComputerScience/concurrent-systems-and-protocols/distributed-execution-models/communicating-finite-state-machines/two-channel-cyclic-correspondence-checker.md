# Cyclic correspondence and recurrence in the two-channel checker

Let $M$ be a finite alphabet, let $n\ge 1$, and take $n$ pairs $(x_i,y_i)$
of **nonempty** words over $M$, indexed by $1\le i\le n$. Consider the lossy
channel system with distinct control states $s_0,s_1$, two channels $c,d$,
message alphabet $M$ and no visible actions.

- Initially the control is at $s_0$ and both channels are empty. At $s_0$ the
  system can send any one letter to either channel and stay at $s_0$, or move
  by an internal action to $s_1$.
- For each $i$ there is a path from $s_1$ back to $s_1$ with operations, in order,
  $c!x_i$, $c?y_i$, $d!y_i$, $d?x_i$. A word operation stands for the successive
  sends or receives of its letters from left to right. Each intermediate control
  state is fresh and belongs to just that path.

These are all the control transitions. A channel can also lose a letter at any
position without a control change.

The following conditions are equivalent:

1. The cyclic Post correspondence instance has a solution: for some $m\ge 1$,
   indices $i_1,\ldots,i_m\in\{1,\ldots,n\}$ and words $u,v$ over $M$,
   possibly empty, $x_{i_1}\cdots x_{i_m}=uv$ and $y_{i_1}\cdots y_{i_m}=vu$.
2. Some computation visits $s_1$ infinitely often.
3. Some computation with no message losses visits $s_1$ infinitely often.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)
- [Operation](../operation.md)
- [The recurrent state problem for lossy channel systems](lossy-channel-recurrent-state-problem.md)
- [The conjugate Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/conjugate-post-correspondence-problem-is-undecidable.md) for the problem definition only

## Proof depends on

- [A subsequence bound for a growing channel word](growing-channel-subsequence-bound.md)
- [Mutual circular subsequences are cyclic shifts](mutual-circular-subsequences.md)
- Higman's lemma for the componentwise subsequence order on pairs of channel words.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), *Information and Computation* 130(1) (1996), 71–90 (not read; unverified), read in the copy that the authors' archive lists for this article, a revised research report with its own page numbers: §§4.1–4.4, pp. 9–15. Theorem 4.4 supplies the word order result; §4.3 defines the problem. The checker follows Figure 1 (p. 27) and the descriptions of groups 1–5 on p. 13, for the nonempty words indexed in the construction. The equivalences are in the proof of Theorem 4.6 and the paragraph immediately following it.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), ICALP 1994, LNCS 820, 316–327 (not read; unverified), read in the authors' copy: §4, Theorem 4.2, for the outline of the two-channel construction.
