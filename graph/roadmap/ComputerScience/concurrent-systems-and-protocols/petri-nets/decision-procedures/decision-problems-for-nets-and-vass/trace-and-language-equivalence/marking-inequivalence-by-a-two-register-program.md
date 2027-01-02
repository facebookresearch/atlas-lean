# A two-register program recognizing failure of marking equivalence

Let $E$ consist of the natural numbers coding pairs of ordinary marked
Petri nets with equal reachability sets on the same indexed places.
Use the ordinary [marking equivalence codes](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md).
Malformed codes do not belong to $E$.

There is a single deterministic two-register Minsky program with fixed
start and halt labels such that for every natural number $z$, starting
with registers $(2^z,0)$, it reaches the halt label if and only if
$z \notin E$. The final register values are unrestricted.

The halt label has no instruction. Every other program label has one
instruction with explicit successors. It either increments one register
or branches on that register, leaving it unchanged at zero and decrementing
it otherwise. The other register stays unchanged.

## Depends on

- [Marking equivalence of Petri nets](../equivalence-language-and-behavioural-properties/marking-equivalence-and-comparison-nets/marking-equivalence.md)
- [Two-register Minsky programs and finite-run reachability](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

- [Reachability in Petri nets is decidable](../../../reachability-is-decidable.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Every partial recursive function is URM-computable](../../../../../../TheoryOfComputation/equivalence-of-models/partrec-to-urm.md)
- [Register bound](../../../../../../TheoryOfComputation/equivalence-of-models/unlimited-register-machines/reg-bound.md)
- [One coded URM step](../../../../../../TheoryOfComputation/equivalence-of-models/unlimited-register-machines/coded-step.md)
- [Prime-exponent simulation by two counters](../../../../../../TheoryOfComputation/turing-machines/universal-machines/tag-and-counter-universality/minsky-k-counter-to-two-counter-prime-encoding.md)

## Expansion

Check that the program halts on malformed codes and runs forever on
valid zero-place pairs. Verify the search for a marking in exactly one
set. Check that the same program works for
every input, including $z=0$, and that its simulation cannot halt inside
an instruction.

## Sources

This recognition result is derived here from the linked reachability
and machine results. The [survey credit](README.md#sources) concerns the
Petri net conventions.
