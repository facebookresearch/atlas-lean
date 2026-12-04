/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

public import MathlibExt.Topology.Category.CGWH.Point
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Pointed compactly generated weak Hausdorff spaces

Pointed CGWH spaces are the generic undercategory of the native point
object.  All pointed-object and pointed-morphism data are inherited from
`CategoryTheory.Under`.
-/

@[expose] public section

universe u v

open CategoryTheory

/-- The category of pointed CGWH spaces. -/
abbrev PointedCGWH := Under CGWH.point.{u, v}

namespace PointedCGWH

/-- Forget the selected point of a pointed CGWH space. -/
abbrev pointedToCGWH : PointedCGWH.{u, v} ⥤ CGWH.{u, v} :=
  Under.forget CGWH.point.{u, v}

end PointedCGWH
