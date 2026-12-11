# Streaming Implementation

A finite independent coin tape implementing the machine using `StreamingAlgorithm`.
Only the fresh block at the current position is passed to `step`; the output sees no tape.
On the indexed `passInputs`, positions are distinct and the modular index never wraps.
