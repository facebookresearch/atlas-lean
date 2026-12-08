/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.StaticAnalysis.MeetOverAllPaths
public import CSLibExt.Languages.StaticAnalysis.WorkList

set_option autoImplicit false

namespace Cslib.StaticAnalysis.Wanted

/-- **The meet-over-all-paths solution versus the fixed-point solution.** In the join
convention, where larger values are less precise, consider a finite control-flow graph `g`
with entry `s`, no predecessors of `s`, and every node reachable from `s`. The transfers
`f n` are monotone and `ι` is the entry input. The lattice's strict orders are well-founded
in both directions, as holds for every finite-height lattice; its carrier need not be finite.

There exist a least fixed-point solution `mfp` of the forward equations and a path solution
`mop`. The forward equations set the entry to `f s ι` and apply each other transfer to the
join of predecessor values. At each node, `mop` is the least upper bound of the values over
all finite paths from `s`, including paths that revisit nodes. Each path applies the transfers
at every node in order, so the zero-edge path has value `f s ι`.

Then `mop ≤ mfp` pointwise. If each transfer preserves binary joins, `mop = mfp`.
Applying the statement to the order dual gives the meet convention and a greatest fixed point.

Sources: A. C. Myers, *The Meet-Over-Paths Criterion*, CS 4120 lecture notes, Cornell
University, Spring 2022, “Dataflow solution”, “Meet-over-paths solution”, and “Distributivity”,
https://courses.cs.cornell.edu/courses/cs4120/2022sp/notes/mop/index.html;
J. B. Kam and J. D. Ullman, “Monotone data flow analysis frameworks”, *Acta Informatica*
7(3):305–317, 1977. -/
theorem_wanted meet_over_all_paths_le_fixed_point {N L : Type*} [Fintype N] [Lattice L]
    [WellFoundedLT L] [WellFoundedGT L] (g : LTS N Unit) (s : N) (f : N → L →o L) (ι : L)
    (hentry : ∀ p, ¬ g.Tr p () s) (hreach : ∀ n, g.CanReach s n) :
    ∃ mfp mop : N → L, IsLeast (Function.fixedPoints (forwardMap g s f ι hreach)) mfp ∧
      (∀ n, IsLUB (pathValues g s (fun j x => f j x) ι n) (mop n)) ∧
      mop ≤ mfp ∧ ((∀ n x y, f n (x ⊔ y) = f n x ⊔ f n y) → mop = mfp)

end Cslib.StaticAnalysis.Wanted
