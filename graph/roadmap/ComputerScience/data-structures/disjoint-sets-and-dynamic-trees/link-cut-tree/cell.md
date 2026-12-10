# Link-cut vertex record

For any payload type, a cell has three optional handles (left, right and up) and two payload
fields (weight and summary). Neither the cell nor the heap of such records requires a monoid.
These fields alone do not certify a tree, an incoming edge weight or a correct cache. In a
represented forest the up-pointer leads to an auxiliary parent or serves as the path-parent at
an auxiliary root.
