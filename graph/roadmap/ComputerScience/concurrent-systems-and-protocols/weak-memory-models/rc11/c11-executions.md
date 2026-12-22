# C11 executions and event labels

Fix a set of locations, each declared atomic or non-atomic, and values including zero.
Use the C11 model of Batty, Donaldson and Wickerson, §2, with a fixed parallel
composition of sequential threads. The account here omits locks, consume ordering
and unsequenced races.

An *execution* $X=(E,I,\mathit{lbl},\mathit{thd},\mathit{sb})$ records a set $E$ of
event identifiers and a label $\mathit{lbl}(e)$ for each $e\in E$:

- A read or write specifies a location and the value read or written. It is either
  non-atomic or atomic, in the latter case with a memory order.
- An atomic read-modify-write (RMW) is **one** event carrying the location, the value
  read, the value written and a memory order.
- A fence has a memory order but no location or value.

The order tags are relaxed ($\mathrm{RLX}$), acquire ($\mathrm{ACQ}$), release
($\mathrm{REL}$), acquire-release ($\mathrm{AR}$) and sequentially consistent
($\mathrm{SC}$). Among memory accesses, acquire requires a read, release a write
and acquire-release an RMW. Write $R,W,F$ for the sets of events that read, write
or fence, respectively. An RMW belongs to both $R$ and $W$. Write $A$ for the
atomic accesses together with the fences, and use each order tag also for the
subset of $A$ carrying it.

The initial events $I\subseteq E$ consist of one non-atomic write of zero per
location, even for atomic locations. The equivalence relation $\mathit{thd}$ on
$E\setminus I$ groups events by thread. Sequenced-before $\mathit{sb}$ is an
irreflexive, transitive subrelation of $\mathit{thd}$ giving program order.

The program supplies a set of *basic executions* from its thread semantics, before
shared memory constrains the read values. This set is an input to the model, not
defined by the memory axioms.

## Depends on

- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Sources

- M. Batty, A. F. Donaldson and J. Wickerson, [*Overhauling SC Atomics in C11 and OpenCL*](https://johnwickerson.github.io/papers/openclmm.pdf), POPL 2016, authors' copy dated 2015-11-04, §2 opening (scope), §§2.1–2.2, Definitions 1–6 and the paragraph on basic executions, pp. 3–4.
