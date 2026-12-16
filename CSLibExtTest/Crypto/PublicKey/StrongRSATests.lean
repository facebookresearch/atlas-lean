/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.StrongRSA

/-! # Strong RSA regression checks

The experiment in a one-element group: the excluded exponents `1` and `-1` lose, the exponents
`2` and `0` win. The assumption is the proposition its characterization gives, and it fails for
the one-element group generator as soon as the constant adversary counts as efficient. -/

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Crypto.Framework

/-- A family with one group description, the one-element group. -/
private abbrev Triv : Unit → Type := fun _ => Unit

/-- The generator of the one-element group and its only element. -/
private noncomputable def trivGen : PMF ((i : Unit) × Triv i) := PMF.pure ⟨(), ()⟩

private theorem winProb_triv (e : ℤ) :
    winProb (strongRSAGame Triv trivGen (fun _ g => PMF.pure (g, e))) =
      if e ≠ 1 ∧ e ≠ -1 then 1 else 0 := by
  simp only [strongRSAGame, trivGen, PMF.pure_bind, PMF.pure_map, winProb_pure]
  by_cases h : e ≠ 1 ∧ e ≠ -1 <;> simp [h]

-- The exponents `1` and `-1` are excluded, although `g ^ 1 = g` and `g⁻¹ ^ (-1) = g`.
example : winProb (strongRSAGame Triv trivGen (fun _ g => PMF.pure (g, 1))) = 0 := by
  rw [winProb_triv]; norm_num

example : winProb (strongRSAGame Triv trivGen (fun _ g => PMF.pure (g, -1))) = 0 := by
  rw [winProb_triv]; norm_num

-- Every other exponent wins in the one-element group; the exclusions allow `0`.
example : winProb (strongRSAGame Triv trivGen (fun _ g => PMF.pure (g, 2))) = 1 := by
  rw [winProb_triv]; norm_num

example : winProb (strongRSAGame Triv trivGen (fun _ g => PMF.pure (g, 0))) = 1 := by
  rw [winProb_triv]; norm_num

-- The assumption is the proposition of its characterization.
example {I : Type} (G : I → Type) [∀ i, CommGroup (G i)] [∀ i, Finite (G i)]
    (gen : ℕ → PMF ((i : I) × G i))
    (Efficient : ((n : ℕ) → (i : I) → G i → PMF (G i × ℤ)) → Prop) :
    (strongRSA G gen Efficient).1 ↔
      ∀ A : (n : ℕ) → (i : I) → G i → PMF (G i × ℤ), Efficient A →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n => winProb (strongRSAGame G (gen n) (A n))) :=
  (strongRSA G gen Efficient).2

-- For the one-element group, the assumption fails once the adversary answering `(g, 2)` is
-- efficient: it wins with probability one at every security parameter.
example (Efficient : ((n : ℕ) → (i : Unit) → Triv i → PMF (Triv i × ℤ)) → Prop)
    (h : Efficient fun _ _ g => PMF.pure (g, 2)) :
    ¬ (strongRSA Triv (fun _ => trivGen) Efficient).1 := by
  rw [(strongRSA Triv (fun _ => trivGen) Efficient).2]
  intro hA
  have h0 := hA _ h 0
  simp only [pow_zero, one_mul, winProb_triv] at h0
  norm_num at h0

end Cslib.Crypto.PublicKey.Assumptions
