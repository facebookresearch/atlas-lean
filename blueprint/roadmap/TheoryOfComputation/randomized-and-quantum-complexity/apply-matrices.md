# Sequential application of square matrices to a state vector

The
matrices of the list are applied in order: the head first, the last next.
For `List.ofFn M` this applies `M 0`, then `M 1`, and so on, matching the
order in which `Cslib.Complexity.Classes.applyCircuit` applies circuit gates.
