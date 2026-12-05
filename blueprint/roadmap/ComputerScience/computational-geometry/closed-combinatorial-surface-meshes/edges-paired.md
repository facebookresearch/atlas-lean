# Paired edges

For every directed edge `(a, b)` of a face, either `(b, a)` is also a
directed edge of that face (possibly the same occurrence, when `a = b`), or another face uses the
edge in either direction. This is the part of `Orientable` that does not depend on the flips
(`orientable_iff_edgesPaired_and_flipCompatible`); it fails exactly when some face has a directed
edge `(a, b)` that no other face uses in either direction, while `(b, a)` is absent from that
face.
