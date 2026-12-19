# Register renaming removes artificial dependences

Consider a sequence of register assignments renamed in program order, using either physical registers with reclamation at commit or reorder buffer entries. Each source operand must receive the value from the last preceding assignment to its logical register, or the initial value if there is no such assignment.

After renaming, the only register dependences that constrain execution are these producer-to-consumer dependences (read after write). A later assignment need not delay computing its result merely because an earlier instruction reads the same logical register (write after read) or writes it (write after write). This concerns execution, not the order in which results become architecturally visible. It does not remove constraints on memory accesses, control flow or hardware resources.

## Depends on

- [Register assignments as state updates](register-assignments-as-state-updates.md)
- [Register conflicts and data hazards](register-conflicts-and-data-hazards.md)
- [Register renaming at dispatch](register-renaming-at-dispatch.md)
- [Precise interrupts and in-order retirement](precise-interrupts-and-in-order-retirement.md)

## Proof depends on

- [Register renaming at dispatch](register-renaming-at-dispatch.md)

## Sources

- J. E. Smith and G. S. Sohi, [*The microarchitecture of superscalar processors*](https://jes.ece.wisc.edu/papers/superscalar.pdf), authors' copy dated 20 August 1995 (own page numbers), §2, pp. 4–5 and Fig. 2 (producer, hazards, issue constraints and commit), §3.2, pp. 9–11, Figs. 5–7 and the concluding paragraph (the two renaming schemes and the remaining register dependences). [*Proceedings of the IEEE* 83(12), 1995, pp. 1609–1624](https://doi.org/10.1109/5.476078) (not read; unverified).
