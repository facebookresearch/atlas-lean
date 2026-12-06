# Orientability

Some choice of face reversals makes the mesh `ConsistentlyOriented`. For a
mesh with `ClosedSurface` this is orientability of the closed surface it describes. On a raw mesh it
is only the edge-parity condition, and a failed listed orientation is no obstruction: two copies of
one triangle use the same directed edges, yet reversing one copy gives each direction once.
Orientability fails exactly when some face has a directed edge `(a, b)` that no other face uses in
either direction, while `(b, a)` is absent from that face (`EdgesPaired` fails), or when no flips
meet the parity constraints between faces (`orientable_iff_edgesPaired_and_flipCompatible`). One
face may supply both directions of an edge: the single face `[0, 1]` is orientable. `Valid` faces
never do, so in a `Valid` orientable mesh every edge lies in a second face
(`Orientable.edge_shared_of_valid`), and a boundary edge rules orientability out.
