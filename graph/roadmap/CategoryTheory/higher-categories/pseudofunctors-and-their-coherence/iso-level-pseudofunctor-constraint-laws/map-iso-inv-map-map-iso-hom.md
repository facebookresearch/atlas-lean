# Map₂Iso inv map₂ map₂Iso hom

Mapping a cell conjugated by two isomorphisms is the conjugate of its image.
Stating the three-factor pattern directly lets normalizers fuse a
`map₂Iso.inv`/`map₂`/`map₂Iso.hom` sandwich in one rewrite, rather than
searching the ambient dependent pasting twice with `map₂_comp` in reverse.

Only the `inv`-`hom` orientation is provided; the other three are symmetric
and derivable on demand.
