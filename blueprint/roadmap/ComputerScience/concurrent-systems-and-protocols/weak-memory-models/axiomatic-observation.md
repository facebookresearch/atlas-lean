# Axiomatic Observation

The final value at each location comes from its last write, or from the initial valuation
when there is no write. Memory writes use memory order; register writes use program order.
