# Modes of an interactive device

For a task that asks the user to track a device's mode, equip the device with a partition of its state set $Q$. Each block is a *mode*. Writing $M$ for the set of modes, the mode map $\mathrm{mode}:Q\to M$ assigns to each state the block containing it.

The mode describes what the user must track, whereas $\mathrm{obs}(q)$ describes what the display shows in state $q$. A display of the current mode alone uses the modes themselves as its display alphabet, with $\mathrm{obs}(q)=\mathrm{mode}(q)$ for every $q\in Q$.

## Depends on

- [Interactive device state machines](../interactive-device-state-machines.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

None.

## Sources

- M. Heymann and A. Degani, [*Constructing Human-Automation Interfaces: A Formal Approach*](https://cdn.aaai.org/HCI/2002/HCI02-019.pdf), HCI-Aero 2002, p. 120, User's Task and Interface (partition into modes and displayed information), and p. 121, Figures 2–3 (display of the mode alone).
