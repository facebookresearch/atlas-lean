# Finite branching of plain π-reduction modulo structural congruence

Let $P$ be a plain π-term with guarded choices and replication of choices.
Write $[Q]$ for the structural congruence class of $Q$. The successor set
$\{[Q] : P\to Q\}$ is finite. The following procedure gives exactly these
classes, allowing repetitions.

Bring all active restrictions to the outside by scope extrusion, using fresh
bound names to avoid capture. These are the restrictions outside prefixes and
replications. Flatten the parallel composition, omitting inactive processes,
empty choices and empty summands. Keep every replication $!M$, even one with
an empty body. For each $!M$ unfold up to two parallel copies of $M$. Fix
one order of the binders and one choice of fresh names, and leave guarded
continuations as written. Enumerate the following possibilities.

- A whole choice consisting of the single branch $\tau.R$ fires to $R$.
- Two distinct choice occurrences offer an output $\bar a\langle b\rangle.R$
  and an input $a(x).U$. Replace the two choices by $R\parallel U[b/x]$,
  substituting without capture. Both occurrences may come from one replication.

Retain the outer restrictions and the unused components. Take the classes of
all results. Unfolding alone contributes no successor. In particular a silent
summand in a choice with another nonempty summand cannot fire on its own.

## Depends on

- [Plain π-terms](term.md)
- [Annotated π-terms](proc.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [Branch selection](offers.md)
- [Substitution](subst.md)
- [Structural congruence](cong.md)
- [Structural congruence of choices](choice-cong.md)
- [Reduction](reduces.md)
- [Finite branching](../../concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md)

## Proof depends on

- [Lifting free variables](lift.md)
- [Swapping variables](swap.md)
- [Renaming prefixes](rename.md)
- [Renaming processes](rename-2.md)
- [Renaming choices](rename-3.md)

## Expansion

Check both directions of the enumeration. Verify invariance under each
congruence rule, including folding extra copies of a replication, changing
a guarded continuation by congruence, and commuting substitution with
these changes. Check the case of two copies of the same replicated choice.

## Sources

See [Definitions 1 and 2](hierarchy-from-termination.md#sources) for the
congruence and reduction conventions. The finite enumeration is derived here.
