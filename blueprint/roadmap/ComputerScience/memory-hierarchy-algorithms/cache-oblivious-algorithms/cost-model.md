# Cost Model

The cost model and terminology for finite completed RAM executions.
`execute p input` supplies one list of word addresses per unit-cost RAM instruction, preserving
issue order and repetitions; an instruction without data accesses supplies an empty list.
The executor is supplied independently of the cache configuration.
