/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EvenPolygonZeroError

open InformationTheory

-- At length two the hexagon supports nine messages, but not ten.
example := (even_polygon_zero_error (m := 3) (by decide) 2 9).mpr (by decide)
example := mt (even_polygon_zero_error (m := 3) (by decide) 2 10).mp (by decide)
