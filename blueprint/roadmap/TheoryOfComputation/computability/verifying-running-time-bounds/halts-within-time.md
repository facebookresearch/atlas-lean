# Bounded single-tape halting

The deterministic machine `tm` halts within `steps` on `w`
if its initial configuration on `w` reaches a configuration with no next state in at most
`steps` transitions. The transition into the halting state counts, and the final tape is
unrestricted.
