/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multiplication modulo a monic polynomial as a linear endomorphism of `degreeLT`

For `k` a commutative ring and monic `f : k[X]`, the map `p ↦ (q * p) %ₘ f`
is a `k`-linear endomorphism of `degreeLT k f.natDegree`.
-/

@[expose] public section

open Polynomial

variable {k : Type*} [CommRing k] [Nontrivial k]

namespace Polynomial

/-- `k`-linear endomorphism of `degreeLT k f.natDegree` given by `p ↦ (q * p) %ₘ f`. -/
noncomputable def mulModLinear (f : k[X]) (hf : Monic f) (q : k[X]) :
    degreeLT k f.natDegree →ₗ[k] degreeLT k f.natDegree :=
  LinearMap.codRestrict (degreeLT k f.natDegree)
    ((modByMonicHom f).comp ((LinearMap.mulLeft k q).comp (degreeLT k f.natDegree).subtype))
    (fun p => by
      rw [mem_degreeLT]
      have h_lt : degree ((q * (p : k[X])) %ₘ f) < degree f :=
        degree_modByMonic_lt (q * (p : k[X])) hf
      rw [degree_eq_natDegree hf.ne_zero] at h_lt
      exact h_lt)

/-- The underlying polynomial is `(q * p) %ₘ f`, i.e. multiplication by `q`
    followed by monic remainder modulo `f`. -/
@[simp]
theorem mulModLinear_coe (f : k[X]) (hf : Monic f) (q : k[X])
    (p : degreeLT k f.natDegree) :
    ((mulModLinear f hf q p : degreeLT k f.natDegree) : k[X]) = (q * (p : k[X])) %ₘ f :=
  rfl

end Polynomial
