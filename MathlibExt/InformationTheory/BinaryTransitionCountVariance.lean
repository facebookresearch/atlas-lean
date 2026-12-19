/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InformationTheory

/-- **Exact variance of the transition count in a biased iid binary word.**
Write $m=2p(1-p)$ for the probability of a transition between successive bits. In a word
with $n\ge2$ adjacent pairs, the mean count is $nm$ and its variance is
$(2n-1)m-(3n-2)m^2$. For run-length encoding, adding one to the transition count gives
the number of runs and does not change its variance. The dynamic program below averages
squared accumulated counts under the two possible current bits. Its shifted second moment
is given for all real offsets, so both raw and centered moments are included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.6, p. 266, studies iid Bernoulli runs in a lossless compressor.
The finite variance for unsplit runs is derived here, not the expected length of its capped format.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_transition_count_variance (p : ℝ) (k : ℕ) :
    let E : ℕ → ℝ → ℝ × ℝ := Nat.rec (fun x => (x^2,x^2)) (fun _ prev x =>
      ((1-p)*(prev x).1+p*(prev (x+1)).2, (1-p)*(prev (x+1)).1+p*(prev x).2))
    let m := 2*p*(1-p)
    let n := (k:ℝ)+2
    let M := fun x => (1-p)*(E (k+2) x).1 + p*(E (k+2) x).2
    (∀ x : ℝ, M x = (x+n*m)^2 + (2*n-1)*m - (3*n-2)*m^2) ∧
      M (-(n*m)) = (2*n-1)*m - (3*n-2)*m^2 := by
  intro E m n M
  let moment := fun (j : ℕ) (u x : ℝ) => x^2 + 2*x*(u+((j:ℝ)+1)*m) +
    u+2*((j:ℝ)+1)*m+2*(j:ℝ)*u*m+(j:ℝ)*((j:ℝ)-1)*m^2
  have cond (j : ℕ) (x : ℝ) : E (j+2) x = (moment j p x,moment j (1-p) x) := by
    induction j generalizing x with
    | zero =>
      have e₁ z : E 1 z = ((1-p)*z^2+p*(z+1)^2, (1-p)*(z+1)^2+p*z^2) := rfl
      change ((1-p)*(E 1 x).1 + p*(E 1 (x+1)).2,
        (1-p)*(E 1 (x+1)).1+p*(E 1 x).2) = _
      rw [e₁ x,e₁ (x+1)]; apply Prod.ext <;> norm_num [moment,m] <;> ring
    | succ j ih =>
      change ((1-p)*(E (j+2) x).1+p*(E (j+2) (x+1)).2,
        (1-p)*(E (j+2) (x+1)).1+p*(E (j+2) x).2) = _
      rw [ih x,ih (x+1)]; apply Prod.ext <;> dsimp only [Prod.fst,Prod.snd,moment,m] <;>
        push_cast <;> ring
  have formula x : M x = (x+n*m)^2 + (2*n-1)*m - (3*n-2)*m^2 := by
    dsimp only [M]; rw [cond]; dsimp only [Prod.fst,Prod.snd,moment,n,m]; ring
  exact ⟨formula,by rw [formula]; ring⟩

end InformationTheory
