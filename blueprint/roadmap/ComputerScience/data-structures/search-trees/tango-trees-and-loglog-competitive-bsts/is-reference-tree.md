# Is Reference Tree

A complete BST on all keys: occupied breadth-first positions are exactly `1, …, n`,
each key occurs once, and left/right descendants are strictly smaller/larger than their root.
`Fin n` represents the source's `[n]` by `key ↦ key.val + 1`. Demaine, Harmon, Iacono and
Pătraşcu (FOCS 2004, Sec. 2) take the reference tree perfect, with `n` one less than a power of
two.
