# Fuel-bounded iteration from a frontier

With decidable state equality, ordered finite
action enumerations and a linearly ordered score, perform at most `fuel` removals. Continue on
an updated frontier, return a terminal step result immediately, and at zero fuel return failure
if no nodes are open and exhaustion otherwise.
