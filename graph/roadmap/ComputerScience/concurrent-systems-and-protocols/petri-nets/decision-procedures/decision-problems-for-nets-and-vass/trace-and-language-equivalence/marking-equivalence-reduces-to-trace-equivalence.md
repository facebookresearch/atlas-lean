# Marking equivalence reduces to trace equivalence

There is a total computable map sending each natural number $z$ to a
valid pair of ordinary labeled Petri nets $A_z,B_z$ over a common finite
alphabet, with one letter per firing, such that

$$
z \in E \quad\Longleftrightarrow\quad
\operatorname{Tr}(A_z)=\operatorname{Tr}(B_z).
$$

Here $E$ consists of the valid ordinary marking equivalence codes with
equal reachability sets. An invalid code must give unequal trace sets.
Traces start at the given initial markings and may stop anywhere.
The map on codes is computed by a multi-stack machine on binary inputs.

More precisely, there is a fixed deterministic two-register program
that halts on $(2^z,0)$ exactly when $z$ is outside $E$ and for which
the following map works. In each net put $2^z$ and zero
tokens in two counter places and one token at the starting control
place with bit zero. All other places start empty. Give every branch
of every instruction its own letter, independent of the bit. Use one
further letter for a final step from the halt label.

- An increment adds a token. A positive branch consumes a token of the
  tested counter. Both preserve the bit.
- A zero branch is always available and preserves the counters and bit.
  A second copy with the same letter requires and returns one token of
  the tested counter and sets the bit to one.
- The final step consumes the control token. In $A_z$ it is available
  for either bit and in $B_z$ only for bit one.

All program steps move the control token to the specified successor.
These are all the transitions. Each bit and label combination has its
own control place. All present arcs have weight one.

## Depends on

- [Marking equivalence of Petri nets](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md)
- [Pair codes for trace and language equivalence](labeled-net-pair-codes.md)
- [Two-register Minsky programs](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Mapping reductions computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [A two-register program recognizing failure of marking equivalence](marking-inequivalence-by-a-two-register-program.md)
- [Recursive functions are Turing-computable](../../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Expansion

Check why a false zero branch can be recorded without changing the word
or the counter values, and why a genuine halting word cannot record one.
Check the empty trace and immediate halt. A source proving correctness
of Hack's original reduction from marking equivalence to trace equivalence
is still needed.

## Sources

This reduction is derived here. The [survey credit](README.md#sources)
concerns the conventions and the attribution of the undecidability
result. The construction above is not attributed to Hack.
