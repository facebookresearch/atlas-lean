/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.PathCorrect
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# From PATH instances to compatibility instances: the map

The map `convPath` decodes a bit string as a PATH instance `Path.encodeP s t n E`, all of whose
numbers are unary, and writes the canonical bitstring encoding of the tuple
`pathToCompatibility n E = (n, E, [[0], …, [0]], [0, 1, …, n - 1])`: a graph on `n` vertices with
arcs `E`, every vertex labelled by the one-symbol string `[0]`, and the query `0 1 ⋯ (n - 1)` of
`n` distinct symbols. A bit string that is not a PATH encoding goes to the canonical encoding of
`pathToCompatibility 0 []`, the bits `false, false, false` (`bitEncode_pathToCompatibility_zero`).
On PATH encodings the map gives the instance (`convPath_encodeP`).
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open MetaMathlibExt.BitstringEncoding

/-- **The compatibility instance of a PATH graph.** For a number `n` of vertices and a list `E`
of arcs, the tuple `(n, E, ℓ, q)` with `ℓ` the list of `n` copies of the one-symbol string `[0]`
and `q = [0, 1, …, n - 1]`. -/
def pathToCompatibility (n : ℕ) (es : List (ℕ × ℕ)) :
    ℕ × List (ℕ × ℕ) × List (List ℕ) × List ℕ :=
  (n, es, List.replicate n [0], List.range n)

/-- **The encoding of the empty instance.** The canonical encoding of the compatibility instance
of the PATH graph with no vertices and no arcs is `false, false, false`. -/
theorem bitEncode_pathToCompatibility_zero :
    bitEncode (pathToCompatibility 0 []) = [false, false, false] := rfl

/-- **The PATH-to-compatibility map on bit strings.** A bit string that decodes to a PATH instance
`(s, t, n, E)` goes to the canonical encoding of `pathToCompatibility n E`; every other bit string
goes to `false, false, false`, the canonical encoding of `pathToCompatibility 0 []`. -/
def convPath (x : List Bool) : List Bool :=
  match Path.decodeP x with
  | some (_, _, n, es) => bitEncode (pathToCompatibility n es)
  | none => [false, false, false]

/-- **The map on PATH encodings.** For all `s`, `t`, `n` and every arc list `E`, `convPath` sends
the PATH encoding of `(s, t, n, E)` to the canonical encoding of `pathToCompatibility n E`. -/
theorem convPath_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    convPath (Path.encodeP s t n es) = bitEncode (pathToCompatibility n es) := by
  simp [convPath]

end Cslib.Complexity.Karp
