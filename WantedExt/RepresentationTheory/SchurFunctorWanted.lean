/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import MathlibExt.GroupTheory.SchurWeyl

/-! # Schur functor attached to a symmetric-group representation -/

@[expose] public section

namespace MathlibExt.RepresentationTheory.SchurFunctorWanted

open CategoryTheory
open MathlibExt.GroupTheory.SchurWeylWanted.RepresentationTheory

universe u

/-- **Schur functor.** Let $n$ be a nonnegative integer and $\pi$ a representation of the
symmetric group $S_n$ over a field $k$. The Schur functor attached to $\pi$ is the functor from
$k$-vector spaces to $k$-vector spaces sending $V$ to
$\operatorname{Hom}_{S_n}(\pi, V^{\otimes n})$: the $k$-linear maps intertwining the action
$\pi$ with permutation of the tensor factors. A linear map $f : V \to W$ goes to the map
$\operatorname{Hom}_{S_n}(\pi, V^{\otimes n}) \to
\operatorname{Hom}_{S_n}(\pi, W^{\otimes n})$ given by $\varphi \mapsto f^{\otimes n} \circ
\varphi$.

Source: P. Etingof et al., *Introduction to Representation Theory*, §7.2, Example 7.2.2(8),
https://math.mit.edu/~etingof/reprbook.pdf. -/
def_wanted schurFunctor {k : Type u} [Field k] {n : ℕ} {P : Type u}
    [AddCommGroup P] [Module k P] (π : Representation k (Equiv.Perm (Fin n)) P) :
    { F : Functor (ModuleCat.{u} k) (ModuleCat.{u} k) //
      ∃ hObj : ∀ V : ModuleCat.{u} k,
        F.obj V = ModuleCat.of k (π.IntertwiningMap (symAction k ↥V n)),
        ∀ {V W : ModuleCat.{u} k} (f : V ⟶ W)
          (φ : π.IntertwiningMap (symAction k ↥V n)),
          ((eqToHom (hObj V).symm ≫ F.map f ≫ eqToHom (hObj W)).hom φ).toLinearMap
            = (PiTensorProduct.map (fun _ : Fin n => f.hom)) ∘ₗ φ.toLinearMap }

end MathlibExt.RepresentationTheory.SchurFunctorWanted
