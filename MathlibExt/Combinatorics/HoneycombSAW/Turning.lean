/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Walks

/-!
# Turns and winding of honeycomb walks

In the standard embedding every step of a walk turns by `±π/3`. The turn at `v`, arriving
from `u` and leaving to `w`, is `+1` (left) or `-1` (right) in units of `π/3`. With the
lattice's direction labels it does not depend on the side of `v`: it is a left turn exactly
when the outgoing label is the incoming label plus two (mod 3).

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

/-- The direction label of the step from `v` to `w`, if they are adjacent. -/
def dirTo (v w : HoneycombVertex) : Option (Fin 3) :=
  (List.finRange 3).find? fun d ↦ step v d = w

/-- The turn at `v` arriving from `u` and leaving to `w`, in units of $\pi/3$. -/
def turn (u v w : HoneycombVertex) : ℤ :=
  match dirTo v u, dirTo v w with
  | some a, some b => if b = a + 2 then 1 else if b = a + 1 then -1 else 0
  | _, _ => 0

/-- The winding of a walk, in units of $\pi/3$: the sum of the turns at its interior vertices. -/
def winding : List HoneycombVertex → ℤ
  | u :: v :: w :: rest => turn u v w + winding (v :: w :: rest)
  | _ => 0

/-- The winding of a closed walk $v_0, \ldots, v_{k-1}$ (with $v_{k-1}$ adjacent to $v_0$), in
units of $\pi/3$: the sum of the turns at all of its vertices. -/
def cycleWinding (l : List HoneycombVertex) : ℤ :=
  match l.getLast?, l.head? with
  | some z, some a => winding (z :: (l ++ [a]))
  | _, _ => 0

/-- The vertex below the origin, $(0, -1, \mathrm{true})$; walks from the origin enter through
it. -/
def below : HoneycombVertex := ⟨0, -1, true⟩

end Combinatorics.HoneycombSAW
