/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Automorphisms of an elementary abelian group
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.StdRep

@[expose] public section

namespace WantedExt.GroupTheory.AutomorphismGroupElementaryAbelianWanted

/-- Automorphisms of an elementary abelian group: let `p` be prime and `n` a positive
integer, and write `V = 𝔽_p^n` (as `Fin n → ZMod p`). Every group automorphism of `(V, +)`
is `𝔽_p`-linear, and in coordinates this identifies `Aut(V, +)` with `GL_n(𝔽_p)`: some group
isomorphism `Aut(V, +) ≃* GL_n(𝔽_p)` sends each invertible matrix to the automorphism given
by its action on coordinate vectors. The isomorphism is stated via `Multiplicative` since
Lean's `AddAut` is an additive group, whose addition is composition of automorphisms
(`AddAut.add_apply`), so the `≃*` is a group isomorphism for the composition law the page
means. Sources: J. S. Milne, *Group Theory*, version 4.01 (2025), Example 3.1(a), p. 43,
https://www.jmilne.org/math/CourseNotes/GT.pdf; P. J. Cameron, *Notes on finite group theory*,
October 2013, §3.1.2, second example, p. 70 (identification with the general linear group as
an exercise) and §1.2.4, p. 15 (matrix description),
https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf. -/
public theorem_wanted automorphismGroupElementaryAbelian
    (p : ℕ) [Fact p.Prime] (n : ℕ) [NeZero n] :
    (∀ f : AddAut (Fin n → ZMod p), IsLinearMap (ZMod p) ⇑f) ∧
    ∃ e : Multiplicative (AddAut (Fin n → ZMod p)) ≃* GL (Fin n) (ZMod p),
      ∀ (g : GL (Fin n) (ZMod p)) (v : Fin n → ZMod p),
        (Multiplicative.toAdd (e.symm g)) v =
          Matrix.GeneralLinearGroup.stdRep (Fin n) (ZMod p) g v

end WantedExt.GroupTheory.AutomorphismGroupElementaryAbelianWanted
