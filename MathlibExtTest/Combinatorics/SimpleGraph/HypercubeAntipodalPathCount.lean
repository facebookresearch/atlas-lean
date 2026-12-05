/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public meta import MathlibExt.Combinatorics.SimpleGraph.HypercubeAntipodalPathCount

namespace SimpleGraph

-- In dimension zero the endpoints coincide and only the empty walk counts.
#guard hypercubeAntipodalPathCount 0 == 1

-- In dimension one exactly the single edge connects the two endpoints.
#guard hypercubeAntipodalPathCount 1 == 1

-- The two paths across the square are the two orders of the coordinate flips.
#guard hypercubeAntipodalPathCount 2 == 2

-- The 3-cube has six paths each of lengths 3, 5, and 7, so the count is not 3!.
#guard hypercubeAntipodalPathCount 3 == 18

end SimpleGraph
