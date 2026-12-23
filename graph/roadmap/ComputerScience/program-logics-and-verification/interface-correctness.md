# Interface correctness

Consider a machine and a user interface composed as in
[User model and machine model composition](user-model-and-machine-model-composition.md).
The interface is **correct** for the machine if none of the composite states
reachable from the initial pair is an error state, a blocking state or an
augmenting state. The initial pair is the composite state formed by the
machine's initial state and the user model's initial state. Reachability
includes the initial pair itself and every pair obtained by following a finite
sequence of composite transitions.

## Depends on

- [User model and machine model composition](user-model-and-machine-model-composition.md)

## Sources

- M. Heymann and A. Degani, *Constructing Human-Automation Interfaces: A Formal Approach*, HCI-Aero 2002, “Formal Verification of Interfaces”, pp. 121–122 (the three exclusions on p. 122 and the composite behaviour from the initial pair in Figure 5). <https://cdn.aaai.org/HCI/2002/HCI02-019.pdf>
