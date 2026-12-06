/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.LineArrangement

public section

namespace Cslib.Algorithms.Lean.Geometry

/-- **Arrangement of lines.** For a finite set `L` of real affine lines, return its
`LineArrangement` with supporting lines exactly `L`. Its vertices are intersections of
distinct supporting lines; its edges are maximal connected pieces of supporting lines with
all vertices removed (open segments, rays, or whole lines); and its faces are connected
components of the complement of the union of the supporting lines, possibly unbounded.
`LineArrangement.IsSimple` means no two distinct supporting lines are parallel and no three
pairwise distinct supporting lines have a common point. No minimum size is imposed on `L`.

Sources: D. Halperin and M. Sharir, *Arrangements*, Chapter 28 of the *Handbook of Discrete
and Computational Geometry*, 3rd ed., 2017, §28.1.1, glossary and line-arrangement example,
https://doi.org/10.1201/9781315119601; D. M. Mount, *CMSC 754: Computational Geometry*,
Spring 2020, Lecture 14, "Line Arrangements",
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
def_wanted arrangement_of_lines (L : Finset AffineLine) :
    { A : LineArrangement // A.lines = L }

end Cslib.Algorithms.Lean.Geometry
