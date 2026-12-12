# Forked-graph vertices as a sum type

The bijection that sends `Sum.inl x` to `base x` and
`Sum.inr ⟨i, w, hw⟩` to `fork i w hw`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (the vertices of the forked read graph).
