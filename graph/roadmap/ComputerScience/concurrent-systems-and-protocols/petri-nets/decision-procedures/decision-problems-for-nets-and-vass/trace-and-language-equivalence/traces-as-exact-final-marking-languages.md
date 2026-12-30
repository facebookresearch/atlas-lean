# Encoding traces as languages with an exact final marking

There is a total computable reduction from trace equivalence to language
equivalence of ordinary labeled Petri nets, computed by a multi-stack
machine on binary codes. Malformed trace inputs map to malformed
language inputs. On every valid pair $G_1,G_2$ the reduction gives a
valid pair with the following word sets.

Let $C$ be the greater of the initial token totals and $D$ the greater
of the place counts. Use two distinct fresh letters $b,a$ in addition
to the common alphabet. For each $i \in \{1,2\}$ the new net $H_i$
with its designated final marking $F_i$ satisfies

$$
L(H_i,F_i)=
\{\,w b a^{C+D|w|} \mid w\in\operatorname{Tr}(G_i)\,\}.
$$

Here $|w|$ is the length of $w$. Traces include the empty word and may
end at any marking. Acceptance in $H_i$ requires exactly $F_i$.
Every transition still has one letter and every arc has weight one.

## Depends on

- [Pair codes for trace and language equivalence](labeled-net-pair-codes.md)
- [Mapping reductions computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Recursive functions are Turing-computable](../../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

Check the common token total for equal-length runs of the two nets,
the implementation with unit arcs and the exact final marking when the
suffix is empty. Check the composition with the reduction from marking
equivalence to trace equivalence. A source proving correctness of Hack's
original reduction from marking equivalence to language equivalence is
still needed.

## Sources

The encoding and reduction are derived here. The [survey credit](README.md#sources)
concerns the word sets and the attribution of the undecidability result.
This construction is not attributed to Hack.
