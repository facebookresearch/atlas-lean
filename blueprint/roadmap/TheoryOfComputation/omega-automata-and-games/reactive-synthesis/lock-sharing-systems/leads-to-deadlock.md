# Runs leading to a deadlock

A run leads to a deadlock under a control strategy when no
enabled next action is permitted: no process has a global step from the run's end configuration
whose action its local strategy allows after its local run. The predicate does not ask whether
the run so far respects the strategy; if it does, the run leads to a deadlock exactly when it
cannot be prolonged to a longer run that respects the strategy.
