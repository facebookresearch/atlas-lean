# Pair codes for trace and language equivalence of labeled Petri nets

An ordinary marked Petri net has finitely many places and transitions,
not both sets empty. Its initial marking gives a natural number of tokens
at each place. Each input and output weight is zero or one, with zero
meaning no arc. Label every transition by one letter of a finite alphabet.
Labels may repeat. There are no silent transitions.

A firing consumes the prescribed inputs, which must all be present, and
adds the prescribed outputs. Its letter contributes one symbol to the
word of a firing sequence. For a net $G$, let $\operatorname{Tr}(G)$
consist of the words of all finite firing sequences from the initial
marking. For a final marking $F$, let $L(G,F)$ consist of the words of
such sequences ending at exactly $F$. The empty word is always a trace.
It belongs to the language exactly when $F$ is the initial marking.

Use the natural-number list code and binary convention of
[marking equivalence](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md).
The problem being asked determines which of the two formats to read.

- First give the size $k \ge 0$ of the common alphabet, numbered from $1$
  to $k$. Then give the two nets in order.
- For each net give its own place and transition counts $r,s$, its $r$
  initial token counts, the two $r \times s$ matrices of input and output
  weights in row order, then its $s$ letters in transition order. Use
  increasing indices starting at $1$ throughout.
- For language equivalence include the $r$ final token counts at the end
  of each net's data. For trace equivalence omit them.

Reject missing or excess entries, $r+s=0$, weights above one and letters
out of range. In particular $k=0$ allows only nets with no transitions.
For a valid pair the trace problem asks whether the two trace sets are
equal. The language problem asks whether the two languages are equal.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Marking equivalence of Petri nets](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md) for list coding only

## Proof depends on

None.

## Expansion

Check the two parsing conventions, including empty alphabets, zero places,
different place counts, and the distinction between exact equality and
covering a final marking.

## Sources

The [survey credit](README.md#sources) concerns the labeled nets and the
two word sets. The pair format is a convention here.
