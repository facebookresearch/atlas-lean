# Counter Step

One position update with biological transition kernel `Q` and entry-duration
laws `ν`. After emitting the current position, decrement the counter. If it expires,
sample the next biological state using `Q` and its new counter using `ν`.
Counters and biological labels are distinct; zero is an instantaneous boundary,
not an additional emitted position.
