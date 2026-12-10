# Step

One overlay step of process `i`. The underlying step runs and its basic messages are sent. A
disengaged process other than the root engages through the first delivered basic message, taking
its sender as parent; every other delivered basic message is acknowledged at once (the root and
an engaged process acknowledge all of them). The deficit decreases by the acknowledgements
received and increases by the basic messages sent. When the process is then passive with zero
deficit, it acknowledges its parent and releases it.
