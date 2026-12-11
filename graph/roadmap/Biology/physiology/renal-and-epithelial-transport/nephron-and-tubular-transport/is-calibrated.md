# Is Calibrated

The calibration constraints: the geometry is `segmentGeometry`; the outer, inner and total
medullary lengths are 5, 12 and 17 mm, with 17 = 5 + 12; the connecting-tubule length `L` is
positive and the connecting-tubule fraction at distance `x` is `2 ^ (-3.32 * x / L)` for `0 ≤ x ≤
L`; the inner-medullary collecting-duct length `L'` is positive and the ducts per nephron at
distance `x` are `0.1 * (1 - 0.95 * (x / L') ^ 2) * exp (-2.75 * x / L')` for `0 ≤ x ≤ L'`; the
cortical-collecting-duct entrance flow is 10 times the connecting-tubule exit flow, and for each
non-reacting species the entrance flow times the entrance concentration is 10 times the exit flow
times the exit concentration; the filtration rate is 100 nl/min and the proximal pressure 21 mmHg;
the proximal inflow has the solute concentrations and pH of the marked cortical location `c₀` and no
protein; each table observable takes the cortex value of `boundaryValues` at `c₀` and at medullary
depth 0, the boundary value at depth 5 and the papillary-tip value at depth 17, and is the linear
interpolation of these values in depth on [0, 5] and on [5, 17]; every cortical location has the
solute concentrations (ammonia and ammonium excepted), protein and pH of `c₀`; and `Solute` has
fifteen elements. Individual buffer splits and cortical ammonia variation are unspecified.
