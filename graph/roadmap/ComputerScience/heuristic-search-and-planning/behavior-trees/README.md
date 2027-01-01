# Behavior trees

In the state-space formulation, a behavior tree is a switched difference equation: at every tick it updates its state and returns Running, Success or Failure. Behavior trees with the same states and the same time step are composed by sequences, fallbacks and parallel compositions. A behavior tree is finite time successful on a set of running states if it succeeds from each of them within a common time and stays in the set until then.

- [Behavior tree](behavior-tree.md)
- [Behavior tree in the state-space formulation](behavior-tree-in-the-state-space-formulation.md)
- [Return status of a behavior tree](return-status.md)
- [Time step of a behavior tree](time-step.md)
- [Sample times of a behavior tree](sample-times.md)
- [State of a behavior tree after a number of ticks](state-after-a-number-of-ticks.md)
- [Running, success and failure regions of a behavior tree](running-success-and-failure-regions.md)
- [Switched composition of two behavior trees](switched-composition.md)
- [Sequence composition of two behavior trees](sequence-composition.md)
- [Fallback composition of two behavior trees](fallback-composition.md)
- [Switch On region](switch-on-region.md)
- [Switch On assoc](switch-on-assoc.md)
- [Parallel compositions of behavior trees](parallel-compositions/README.md)
- [Finite time success of a behavior tree](finite-time-success.md)
- [Finite time success with a time bound](finite-time-successful-within.md)
- [Finite Time Successful iff tick Bound](finite-time-successful-iff-tick-bound.md)
- [Sequence compositions of finite-time-successful behavior trees](sequence-compositions-of-finite-time-successful-behavior-trees.md)
