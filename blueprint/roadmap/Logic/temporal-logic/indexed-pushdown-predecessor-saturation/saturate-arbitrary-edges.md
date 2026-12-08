# Saturate Arbitrary Edges

Compute the saturated predecessor edges for arbitrary push words. Closure and duplicate
suppression require `LawfulBEq` on controls, auxiliary states, and stack symbols, so Boolean
equality agrees with Lean equality. The executable accepts raw `BEq` instances but does not
guarantee either property without these laws.

Long pushes are split through dense auxiliary controls. The short-rule worklist runs, then
edges incident to auxiliary controls are discarded. With lawful equality, an enlarged saturated
edge can start at a fresh control but cannot end there, so fuel uses the original state count.
