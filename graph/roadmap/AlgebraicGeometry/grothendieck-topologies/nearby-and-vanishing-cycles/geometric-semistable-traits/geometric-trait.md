# Geometric Trait

Characterized facts about the actual geometric normalization. Only `CommRing R` is
assumed: the maximality of `point` (instance `GeometricTrait.maximal`) and, for a local ring
`R`, its lying over the maximal ideal of `R` (theorem `GeometricTrait.liesOver`) are derived
from `point_eq_maximal`. The discrete valuation ring setting of SGA 7 I, section 2 is a special
case. `[IsAlgClosure K L]` is not used by any field; it is retained because it is the only
binder that keeps `K` a parameter of the structure.
