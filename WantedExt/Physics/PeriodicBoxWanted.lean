/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Periodic box data for a massive scalar mode -/

open MeasureTheory Set
open scoped BigOperators

namespace WantedExt.Physics

/-- In units `ℏ = c = 1`, fix `L > 0`, `m > 0` and a nonempty finite set of integer triples
`J` invariant under negation. The spatial torus is the product of three copies of
`AddCircle L = ℝ / (Lℤ)`, with the pushforward of Lebesgue volume on `[0,L)³` and total
mass `V = L³`. Its retained momenta are exactly `K = {2πj/L | j ∈ J}`.

The bundled spatial waves, frequencies and positive-frequency modes satisfy
`bₖ(x) = exp(i k·x) / √V`, `ωₖ = √(m² + ‖k‖²)` and
`uₖ(t,x) = bₖ(x) exp(-i ωₖ t) / √(2ωₖ)`. The spatial exponential is expressed by the
product of the three circle characters, with its formula on every real representative
recorded explicitly. The momentum norm is Euclidean. Periodicity fixes the momentum
spacing; the independently chosen `J` specifies the finite truncation.

Sources: David Tong, *Quantum Field Theory*, §2.1, Eqs. (2.79)–(2.82), and §2.3, periodic
volume before Eq. (2.100),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html;
Michael Dine, *Free Scalar Fields*, §1, Eqs. (2)–(4),
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf. -/
public def_wanted periodicBox_massiveScalarModes (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty)
    (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J) :
    let T := Fin 3 → AddCircle L
    let q : (Fin 3 → ℝ) → T := fun x i => (x i : AddCircle L)
    let cube : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Ico 0 L)
    let μ : Measure T := Measure.map q (volume.restrict cube)
    let V : ℝ := L ^ 3
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / L)
    let K : Set (EuclideanSpace ℝ (Fin 3)) := momentum '' (J : Set (Fin 3 → ℤ))
    Σ b : K → T → ℂ, Σ ω : K → ℝ,
      {u : K → ℝ → T → ℂ //
        μ univ = ENNReal.ofReal V ∧
        (∀ (j : Fin 3 → ℤ) (hj : j ∈ J) (x : T),
          b ⟨momentum j, mem_image_of_mem momentum hj⟩ x =
            (Real.sqrt V : ℂ)⁻¹ * ∏ i, fourier (j i) (x i)) ∧
        (∀ (j : Fin 3 → ℤ) (hj : j ∈ J) (x : Fin 3 → ℝ),
          b ⟨momentum j, mem_image_of_mem momentum hj⟩ (q x) =
            (Real.sqrt V : ℂ)⁻¹ *
              Complex.exp (Complex.I * (∑ i, momentum j i * x i : ℝ))) ∧
        (∀ k : K, ω k = Real.sqrt (m ^ 2 + ‖k.val‖ ^ 2)) ∧
        (∀ (k : K) (t : ℝ) (x : T),
          u k t x = b k x * Complex.exp (-Complex.I * (ω k : ℂ) * (t : ℂ)) /
            (Real.sqrt (2 * ω k) : ℂ))}

end WantedExt.Physics
