/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Moving a prime through the rational idele coordinates

The rational adele ring has the concrete model consisting of the real factor and the
restricted product of the p-adic fields relative to their integer subrings. The moving
coordinate sequence lies in the product of all the integer subrings, where convergence
is coordinatewise. Its inverses never enter this open neighborhood of one.

## References

* William Stein, *Algebraic Number Theory, a Computational Approach*, Example 19.1.3,
  pp. 195–196, <https://wstein.org/books/ant/ant.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter Set RestrictedProduct
open scoped Topology RestrictedProduct

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

private abbrev K (p : Nat.Primes) := ℚ_[p.val]
private noncomputable abbrev O (p : Nat.Primes) := PadicInt.subring p.val
private abbrev F := Πʳ p : Nat.Primes, [K p, O p]
private noncomputable def move (p : Nat.Primes) : (ℝ × F)ˣ where
  val := (1, mulSingle O p (p.val:K p))
  inv := (1, mulSingle O p (p.val:K p)⁻¹)
  val_inv := by
    ext q; · simp
    change RestrictedProduct.mulSingle O p _ q * RestrictedProduct.mulSingle O p _ q = 1
    by_cases e : q=p
    · subst q; simp [p.prop.ne_zero]
    · rw [mulSingle_eq_of_ne _ _ e,mulSingle_eq_of_ne _ _ e,one_mul]
  inv_val := by
    ext q; · simp
    change RestrictedProduct.mulSingle O p _ q * RestrictedProduct.mulSingle O p _ q = 1
    by_cases e : q=p
    · subst q; simp [p.prop.ne_zero]
    · rw [mulSingle_eq_of_ne _ _ e,mulSingle_eq_of_ne _ _ e,one_mul]

/-- **A moving prime converges among rational adeles but its inverse does not.**
At each rational prime $p$, let $x_p$ be the unit adele with component $p$ at $p$ and $1$
everywhere else. In the adele topology $x_p\to1$ but $x_p^{-1}$ does not tend to one. Thus
inversion is not continuous for the topology on ideles induced by the adele ring.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, Example 19.1.3,
p. 196, <https://wstein.org/books/ant/ant.pdf>. -/
public theorem moving_prime_idele :
    letI (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
    let A := ℝ × (Πʳ p : Nat.Primes, [ℚ_[p.val], PadicInt.subring p.val])
    ∃ x : Nat.Primes → Aˣ,
      (∀ p, (x p).val.1 = 1 ∧ (x p).val.2 p = (p.val : ℚ_[p.val]) ∧
        ∀ q ≠ p, (x p).val.2 q = 1) ∧
      Tendsto (fun p ↦ (x p).val) cofinite (𝓝 1) ∧
      ¬ Tendsto (fun p ↦ ((x p)⁻¹).val) cofinite (𝓝 1) := by
  dsimp only; let A := ℝ × F
  refine ⟨move, fun p ↦ ⟨rfl,mulSingle_eq_same ..,fun q h ↦ mulSingle_eq_of_ne _ _ h⟩,?_,?_⟩
  · let z (p : Nat.Primes) : ∀ q : Nat.Primes, ℤ_[q.val] := Pi.mulSingle p (p.val:ℤ_[p.val])
    have lim : Tendsto z cofinite (𝓝 1) := by
      apply tendsto_pi_nhds.mpr; intro q
      apply tendsto_const_nhds.congr'
      filter_upwards [show {q}ᶜ ∈ (cofinite : Filter Nat.Primes) by simp] with p h
      change (1:ℤ_[q.val]) =
        Pi.mulSingle (M := fun r : Nat.Primes ↦ ℤ_[r.val]) p (p.val:ℤ_[p.val]) q
      exact (Pi.mulSingle_eq_of_ne (M := fun r : Nat.Primes ↦ ℤ_[r.val]) (Ne.symm h) _).symm
    let T := structureMap K (fun p ↦ (O p : Set (K p))) cofinite
    have cont : Continuous T := (isEmbedding_structureMap ..).continuous
    have rep (p : Nat.Primes) : T (z p)=(move p).val.2 := by
      ext q
      change ((Pi.mulSingle (M := fun r : Nat.Primes ↦ ℤ_[r.val]) p
        (p.val:ℤ_[p.val]) q : ℤ_[q.val]) : K q) =
        mulSingle O p (p.val:K p) q
      by_cases eq : q=p
      · subst q; rw [Pi.mulSingle_eq_same,mulSingle_eq_same]; rfl
      · rw [Pi.mulSingle_eq_of_ne eq,mulSingle_eq_of_ne _ _ eq]; rfl
    have one : T 1=1 := rfl
    have l := (cont.tendsto 1).comp lim
    have l' : Tendsto (fun p ↦ (move p).val.2) cofinite (𝓝 1) := by
      rw [one] at l; exact l.congr (fun p ↦ rep p)
    exact tendsto_const_nhds.prodMk_nhds l'
  · intro h
    have openO (p : Nat.Primes) : IsOpen (O p : Set (K p)) := by
      change IsOpen {a : K p | ‖a‖ ≤ 1}
      simpa only [Metric.closedBall, dist_eq_norm_sub, sub_zero] using
        IsUltrametricDist.isOpen_closedBall (0 : K p) one_ne_zero
    have U := isOpen_forall_mem (R := K) openO
    have near := (continuous_snd.tendsto (1:A)).comp h |>.eventually
      (U.mem_nhds (show ∀ p : Nat.Primes, (1:F).1 p ∈ O p from fun p ↦ (O p).one_mem))
    obtain ⟨p,hp⟩ := near.exists
    have bad := hp p; change ‖mulSingle O p (p.val:K p)⁻¹ p‖ ≤ 1 at bad
    rw [mulSingle_eq_same,norm_inv,Padic.norm_p,inv_inv] at bad
    exact (not_le_of_gt p.prop.one_lt) (by exact_mod_cast bad)

end MathlibExt.NumberTheory
