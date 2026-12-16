# Walk Merged Edges

Emit the current vertex and advance along the earlier edge, adding equal-angle heads.
The budgets count angular tests, vector arithmetic, list operations and both output scalars.
Emit one vertex per step until the fuel runs out or both edge lists are empty. For complete
polygon boundaries and sufficient fuel, the final point is the starting point and is not
repeated.
