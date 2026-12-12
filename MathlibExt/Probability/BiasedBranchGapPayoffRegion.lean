/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Root mean and coin bias from conditional sibling gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional good-path probabilities, pp. 59–61. Vadhan chooses bits using conditional
expectations. Reconstruction from numerical sibling gaps and the bounded-payoff feasibility region
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BiasedBranchGapPayoffRegion

/-- **Accumulated payoff displacement along a reverse-stored answer prefix.**
The head is the latest answer. If the conditional right-minus-left gap at the parent is
$g$ and the right branch has chance $p$, the left child moves down by $pg$ and the right
child up by $(1-p)g$ from the parent mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional good-path probabilities, pp. 59–61. Vadhan uses conditional means on fair
computation paths. Displacements for prescribed gaps and a variable coin bias are defined here.
-/
def displacement (p : ℝ) (g : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b::w => displacement p g w+((if b then 1 else 0)-p)*g w

/-- **All leaf-pair constraints characterize the admissible range of coin biases.**
In a complete finite-depth binary tree, fix signed conditional gaps at all proper prefixes.
For an initial mean $m$, bounded leaf scores exist precisely when $m$ plus each path
displacement lies in the unit interval. If the initial mean is also unknown, every ordered
pair of leaf displacements must differ by at most one; this suffices. The feasible biases
in the unit interval are closed under interpolation, including the deterministic endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional good-path probabilities, pp. 59–61. Vadhan uses child means to derandomize a
binary computation. The compatible root means and bias interval for exact observed sibling gaps
are proved here. -/
theorem region (n : ℕ) (g : List Bool → ℝ) :
    let leaf := fun x : Fin n → Bool ↦ List.ofFn x
    let ok := fun m p ↦ ∃ V : List Bool → ℝ,V []=m ∧
      (∀ w,w.length<n → V (true::w)-V (false::w)=g w ∧
        (1-p)*V (false::w)+p*V (true::w)=V w) ∧
          ∀ x,0 ≤ V (leaf x) ∧ V (leaf x) ≤ 1
    let bound := fun p ↦ ∀ x y,displacement p g (leaf x)-displacement p g (leaf y) ≤ 1
    (∀ m p,ok m p ↔ ∀ x,0 ≤ m+displacement p g (leaf x) ∧ m+displacement p g (leaf x) ≤ 1) ∧
      (∀ p,(∃ m,ok m p) ↔ bound p) ∧
      ∀ p q θ : ℝ,bound p → bound q → 0 ≤ θ → θ ≤ 1 → bound (θ*p+(1-θ)*q) := by
  classical
  intro leaf ok bound
  have form m p : ok m p ↔
      ∀ x,0 ≤ m+displacement p g (leaf x) ∧ m+displacement p g (leaf x) ≤ 1 := by
    constructor
    · rintro ⟨V,root,step,lim⟩
      have path (w : List Bool) (le : w.length ≤ n) : V w=m+displacement p g w := by
        induction w with
        | nil => simpa [displacement] using root
        | cons b w ih =>
          have lt : w.length<n := by simpa using le
          obtain ⟨d,h⟩ := step w lt; have v := ih lt.le
          cases b <;> dsimp [displacement]
          · linear_combination h-p*d+v
          · linear_combination h+(1-p)*d+v
      intro x; have b := lim x; rw [path (leaf x) (by simp [leaf])] at b; exact b
    · intro b; refine ⟨fun w ↦ m+displacement p g w,by simp [displacement],?_,b⟩
      intro w _; dsimp [displacement]; constructor <;> ring
  have feasible p : (∃ m,ok m p) ↔ bound p := by
    constructor
    · rintro ⟨m,h⟩ x y; have a := (form m p).mp h x; have b := (form m p).mp h y; linarith
    · intro h; obtain ⟨z,_,small⟩ := Finset.exists_min_image Finset.univ
        (fun x ↦ displacement p g (leaf x)) Finset.univ_nonempty
      use -displacement p g (leaf z); apply (form ..).mpr; intro x
      have lo := small x (Finset.mem_univ x); have hi := h x z; constructor <;> linarith
  have aff p q θ w : displacement (θ*p+(1-θ)*q) g w=
      θ*displacement p g w+(1-θ)*displacement q g w := by
    induction w with
    | nil => simp [displacement]
    | cons b w ih => dsimp only [displacement]; rw [ih]; ring
  refine ⟨form,feasible,?_⟩; intro p q θ hp hq pos cap x y
  rw [aff,aff]; have u := hp x y; have v := hq x y
  nlinarith only [mul_nonneg pos (sub_nonneg.mpr u),
    mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr v)]

end MathlibExt.Probability.BiasedBranchGapPayoffRegion
