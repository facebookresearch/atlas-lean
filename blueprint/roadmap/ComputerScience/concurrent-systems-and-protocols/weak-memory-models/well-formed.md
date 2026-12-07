# Well Formed

Instruction and register consistency, separate from `ValidExecution`. Intra-instruction
causality is a strict partial order confined to one instruction. Registers belong to the acting
processor, conflicting register accesses are ordered, and each atomicity set is one complete
instruction containing a memory access. These are the event-structure conventions used for the
finite comparison.
