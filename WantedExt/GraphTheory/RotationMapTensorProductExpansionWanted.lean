/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMapExpansion

@[expose] public section

namespace MathlibExt.GraphTheory.RotationMapTensorProductExpansionWanted

open MathlibExt.Combinatorics

def tensorRot {V V' L L' : Type*} (G : RotationMap V L) (H : RotationMap V' L')
    (p : (V × V') × (L × L')) : (V × V') × (L × L') :=
  let q := G.rot (p.1.1, p.2.1)
  let r := H.rot (p.1.2, p.2.2)
  ((q.1, r.1), (q.2, r.2))

public theorem tensorRot_involutive {V V' L L' : Type*}
    (G : RotationMap V L) (H : RotationMap V' L') :
    Function.Involutive (tensorRot G H) := by
  intro p
  rcases p with ⟨⟨v, v'⟩, i, i'⟩
  simp [tensorRot, G.rot_rot, H.rot_rot]

def tensorProduct {V V' L L' : Type*} (G : RotationMap V L) (H : RotationMap V' L') :
    RotationMap (V × V') (L × L') where
  rot := tensorRot G H
  rot_rot := tensorRot_involutive G H

/-- **Spectral expansion of the tensor product of rotation maps.** For finite vertex and label
types, the tensor product takes one step in each factor simultaneously, on vertices `V × V'`
with labels `L × L'` and degree `|L| · |L'`. Its absolute spectral expansion `walkLambda` is at
most `max G.walkLambda H.walkLambda`, with equality when both vertex and both label types are
nonempty.

Sources: O. Reingold, S. Vadhan and A. Wigderson, *Entropy Waves, the Zig-Zag Graph Product, and
New Constant-Degree Expanders*, Annals of Mathematics (2002); S. Hoory, N. Linial and
A. Wigderson, *Expander Graphs and Their Applications*, Bulletin of the American Mathematical
Society (2006); S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press (2009). -/
public theorem_wanted walkLambda_tensorProduct {V V' L L' : Type*}
    [Fintype V] [Fintype V'] [Fintype L] [Fintype L']
    (G : RotationMap V L) (H : RotationMap V' L') :
    (tensorProduct G H).walkLambda ≤ max G.walkLambda H.walkLambda ∧
      (Nonempty V → Nonempty V' → Nonempty L → Nonempty L' →
        (tensorProduct G H).walkLambda = max G.walkLambda H.walkLambda)

end MathlibExt.GraphTheory.RotationMapTensorProductExpansionWanted
