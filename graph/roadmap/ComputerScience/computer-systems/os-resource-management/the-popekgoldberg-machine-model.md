# The Popek–Goldberg machine model

Popek and Goldberg state their virtualization theorem for a model of *third-generation machines*. A machine state consists of four parts:
- executable storage;
- a processor mode, *supervisor* or *user*;
- a program counter;
- a relocation-bounds register that confines user-mode memory accesses.

Instructions may *trap*, transferring control to the supervisor. Two classes of instructions matter:
- an instruction is *privileged* if it traps in user mode and does not trap in supervisor mode;
- an instruction is *sensitive* if it is *control-sensitive*, attempting to change the configuration of system resources such as the mode or the relocation register, or *behaviour-sensitive*, behaving differently depending on that configuration.

A *virtual machine monitor* must have three properties:
- **equivalence:** programs run under it as on the original machine, apart from timing and resource availability;
- **efficiency:** a dominant subset of instructions executes directly on the hardware;
- **resource control:** the monitor is in complete control of system resources.

## Depends on

- [Machine state: executable storage and a program status word](machine-state.md)
- [Program status word: mode, relative program counter and relocation-bounds register](psw.md)
- [Supervisor and user modes](mode.md)
- [The relocation and bound fields of the register](reloc-bounds.md)
- [Address validity under relocation and bounds](address-ok.md)
- [Trap shape: the old program status word saved in cell 0 and the new one loaded from cell 1](traps-at.md)
- [Privilege on matched supervisor and user states](privileged.md)
- [Control sensitivity: a change of mode or relocation-bounds register without a memory trap](control-sensitive.md)
- [Behaviour sensitivity under a shift of the accessible memory section](behavior-sensitive.md)
- [Sensitivity as the disjunction of control and behaviour sensitivity](sensitive.md)
- [Innocuous instructions as the complement of the sensitive class](innocuous.md)
- [Window monitor efficiency: direct execution of innocuous instructions](efficiency.md)
- [Window monitor resource control: user-mode traps and allocator execution for control-sensitive instructions](resource-control.md)
- [Single-step equivalence on window-supported guest states](window-equivalence.md)
- [The window monitor with a shared supervisor entry word](is-window-vmm.md)

## Expansion

This page becomes ready once:

- the privilege test specifies how it treats memory traps and the contents of cell 0: the linked definition compares states differing only in mode, excludes memory traps in either state and allows a supervisor-mode trap only if cell 0 already holds the encoded supervisor program status word;
- equivalence is specified for whole program runs, apart from timing and resource availability: the window model compares only the host program status word, visible memory and cell 1 for a single guest step that stays within the window;
- the four-part machine state, the trap mechanism, the classes of privileged, control-sensitive and behaviour-sensitive instructions, and the exact statements of the three monitor properties are checked against the primary paper, which has not been opened; the secondary summary covers only the three properties, in looser wording (efficiency as only minor decreases in speed), and the privileged and sensitive classes (statement prerequisite; source not yet opened).

## Sources

- M. Kasick, G. Willen and M. Cui, *Virtualization*, lecture slides, 15-410 Operating System Design and Implementation, Carnegie Mellon University, 16 April 2007, <https://www.cs.cmu.edu/~410-s07/lectures/L38_Virtualization.pdf>: the three monitor properties (equivalence, efficiency, resource control), the classification of privileged instructions (trap in user mode, not in supervisor mode) and sensitive instructions (change, or behave differently depending on, the system configuration), and the x86 instructions that are sensitive but unprivileged. This is a secondary source.
