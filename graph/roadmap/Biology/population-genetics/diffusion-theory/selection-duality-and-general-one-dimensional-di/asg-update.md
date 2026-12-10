# Update of the graph state by one event

The effect of one backward event on the graph state. Branching of an active line `i`
replaces it by two fresh lines, the incoming branch taking label `nextFresh` and the
continuing branch taking `nextFresh + 1`. Coalescence of two distinct active lines replaces
them by one fresh parent line. Mutation marks, idle events and events addressing absent
labels leave the state unchanged.
