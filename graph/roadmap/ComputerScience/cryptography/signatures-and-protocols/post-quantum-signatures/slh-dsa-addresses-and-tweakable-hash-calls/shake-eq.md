# SHAKE256 call equations

The addressed calls hash `PK.seed ‖ ADRS ‖ input`,
using the secret seed as the input to PRF. The message calls hash `SK.prf ‖ opt_rand ‖ M`
and `R ‖ PK.seed ‖ PK.root ‖ M`. Only the last call requests `m` bytes rather than `n`.
