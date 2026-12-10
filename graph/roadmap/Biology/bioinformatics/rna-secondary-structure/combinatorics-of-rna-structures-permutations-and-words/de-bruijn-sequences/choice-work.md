# Choice Work

The operation count of the head selection: `N ^ 2` for initializing the capacity matrix, one
per arc for accumulating the unit arcs and one per arc for scanning them to extract the assignment,
plus `runWork` for Edmonds–Karp with fuel one more than the source capacity, from the zero flow.
Word and block labels are atomic, as in the mathematical-operation model.
