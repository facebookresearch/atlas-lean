# Conjecture holds

Resolved true: The site records 'yes' (Graham-Selfridge for k = 3; Hunter: a generic projection
of [k]^n into R^2 works, by Hales-Jewett), and the database status is 'proved (Lean)'. The Lean
target (S of collinear points with |S| >= k, A ∩ affineSpan S ⊆ S, S monochromatic) matches the
source's 'a line containing at least k points of A, all the same colour'. The Hales-Jewett
argument checks out: a generic projection keeps each combinatorial line's k points collinear and
puts no other grid point on that line. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: T. F. Bloom, Erdos Problem #1090 (accessed
26 Nov 2026), https://www.erdosproblems.com/1090; formal proof linked from formal-conjectures
erdos_1090,
https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1090.lean. Moved
from `OpenConjectures/Geometry/ErdosProblem1090`.
