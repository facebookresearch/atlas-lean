# Step of the low-event-knowledge semantics

The transition relation on configurations:
a running configuration takes a `CommandStep` with its event, and a running whole-program
`skip` steps to the terminated configuration with the same memory, emitting the termination
event.
Only a whole-program `skip` emits termination; no step leaves a terminated configuration.
