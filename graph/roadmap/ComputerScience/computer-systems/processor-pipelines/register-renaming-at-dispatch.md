# Register renaming at dispatch

A logical register is a name in the instruction stream. A physical name identifies the storage assigned to a particular version of its value. Register renaming processes instructions in program order and maintains a table giving the current physical name of each logical register.

For each register assignment, take the names of all its sources from the incoming table, even when a source is also the destination. Give the result a new name and change the destination's table entry to that name. Instructions that already have their source names keep them.

A source name given at dispatch denotes one version of a value, the result of one particular assignment (or the initial value), not a storage slot that may later hold another value. Each scheme below keeps that version available until every instruction holding its name has read it.

Smith and Sohi describe two choices of names:

- **Physical registers.** Use a register file larger than the logical one. Remove a free register from a list for each destination. If none is available, dispatch waits. In the retirement-based scheme, return the old register to the list only when the instruction that superseded its mapping has committed. Each reader of the old version either precedes the superseding instruction in program order or is that instruction itself, so by then all of them have committed and read it, and the old version is no longer needed, including for precise state restoration. In the counter-based alternative, the register returns to the list when its logical register has been renamed again and no instruction renamed to it still awaits its read.
- **Reorder buffer entries.** Reserve an entry at the tail for each instruction at dispatch. A source names either its committed register or the entry of the instruction producing the required value. Completion supplies the result to the reserved entry, from which it can be read at any time for use by dependent instructions until commit. Commit transfers the result at the head to the register file and releases the entry in program order. Dispatch waits when the buffer is full. Smith and Sohi do not say how commit updates the table or how a consumer that names an entry obtains the value once the entry is released. This page fixes two conventions: commit resets its destination's table entry to the register file only if that entry still names the committing instruction's buffer entry, so it never replaces a mapping that names a younger producer; and a result is supplied to every dispatched instruction naming its entry no later than the entry's release.

## Depends on

- [Register assignments as state updates](register-assignments-as-state-updates.md)
- [Precise interrupts and in-order retirement](precise-interrupts-and-in-order-retirement.md)

## Proof depends on

None.

## Sources

- J. E. Smith and G. S. Sohi, [*The microarchitecture of superscalar processors*](https://jes.ece.wisc.edu/papers/superscalar.pdf), authors' copy dated 20 August 1995 (own page numbers), §3.2, p. 9 (one physical storage element per value, each value a different point of the sequential execution), pp. 9–10 and Fig. 5 (source and destination mappings, free list, counter method and reclamation at commit), pp. 10–11 and Figs. 6–7 (reorder buffer, reading results for dependent instructions, and source lookup). [*Proceedings of the IEEE* 83(12), 1995, pp. 1609–1624](https://doi.org/10.1109/5.476078) (not read; unverified).
