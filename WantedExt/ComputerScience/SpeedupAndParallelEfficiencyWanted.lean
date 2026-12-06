/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Parallel.ParallelPerformance

/-!
# Speedup and parallel efficiency
-/

namespace Cslib.Algorithms.Lean.Parallel

/-- **Speedup and parallel efficiency.** For a timing table with positive elapsed times and a
positive processor count, speedup compares the one-processor reference with the run at the same
total input size. Strong efficiency divides speedup by the processor count. Perfect strong
scaling is equivalent both to speedup equalling the processor count and to strong efficiency
being one. Weak efficiency compares the base input on one processor with the proportionally
larger input on all processors; it is one exactly when those elapsed times agree.

The timing table fixes the reference implementation and benchmarking setup. Efficiencies are
dimensionless fractions. Measured speedup may be superlinear.

These clauses assemble the existing definitions and proved scaling equivalences of
`ParallelTiming`.

Sources: V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine,
4 February 2021, slides “Scalability”, “Strong vs Weak Scaling”, “Strong Scaling”, and
“Weak Scaling”, <https://web.eece.maine.edu/~vweaver/classes/ece574_2021s/ece574_lec03.pdf>;
V. Eijkhout, *The Science of Computing*, Chapter 2, Sections 2.2.1.1 and 2.2.5,
<https://theartofhpc.com/istc/parallel.html>. -/
public theorem_wanted speedup_and_parallel_efficiency (timing : ParallelTiming)
    (n : ℕ) (p : ℕ+) :
    timing.speedup n p = timing.elapsed n 1 / timing.elapsed n p ∧
    timing.strongEfficiency n p = timing.speedup n p / (p : ℕ) ∧
    timing.strongEfficiency n p = timing.elapsed n 1 / ((p : ℕ) * timing.elapsed n p) ∧
    (timing.speedup n p = (p : ℕ) ↔
      timing.elapsed n p = timing.elapsed n 1 / (p : ℕ)) ∧
    (timing.strongEfficiency n p = 1 ↔
      timing.elapsed n p = timing.elapsed n 1 / (p : ℕ)) ∧
    timing.weakEfficiency n p = timing.elapsed n 1 / timing.elapsed ((p : ℕ) * n) p ∧
    (timing.weakEfficiency n p = 1 ↔
      timing.elapsed ((p : ℕ) * n) p = timing.elapsed n 1)

end Cslib.Algorithms.Lean.Parallel
