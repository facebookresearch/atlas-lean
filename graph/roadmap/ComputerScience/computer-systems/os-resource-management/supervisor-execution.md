# Supervisor Execution

The control program's own execution is prefix-wise in supervisor mode:
from a VMM-present trap landing on the shared entry PSW (via the codec
round-trip law), the allocator run keeps every prefix in supervisor mode
(it does not return to the guest); the dispatcher run keeps every proper
prefix there, its final state the return boundary, as does each routine's
remaining control-program tail, ending at the guest boundary. A routine's
first instruction is the guest instruction whose trap enters the routine, so
supervisor-mode prefix hygiene from a landing applies to the routine's
remaining control-program tail.
