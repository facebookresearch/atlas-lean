/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Nat.Totient

/-!
# Counting power roots modulo a prime

## References

* K. Conrad, *Cyclicity of $(\mathbb Z/(p))^\times$*, §2.
-/

namespace ZMod

private lemma card_power_fiber {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] [DecidableEq G]
    (k : ℕ) (a : G) :
    Nat.card {x : G // x ^ k = a} =
      if a ^ (Nat.card G / (Nat.card G).gcd k) = 1 then (Nat.card G).gcd k else 0 := by
  classical
  let n := Nat.card G
  let d := n.gcd k
  let t := n / d
  let f : G →* G := powMonoidHom k
  let g : G →* G := powMonoidHom t
  have ht : t ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hfg : f.range = g.ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨x, rfl⟩
      change (x ^ k) ^ t = 1
      obtain ⟨l, hl⟩ := Nat.gcd_dvd_right n k
      have he : k*t = n*l := calc
        k*t = (d*l)*t := congrArg (· * t) hl
        _ = (t*d)*l := by ring
        _ = _ := by rw [show t*d=n from Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
      rw [← pow_mul, he, pow_mul, pow_card_eq_one', one_pow]
    · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker]
      exact (Nat.gcd_eq_right ht).le
  change Nat.card {x : G // f x = a} = if g a = 1 then d else 0
  by_cases ha : g a = 1
  · rw [ite_eq_left ha]
    obtain ⟨y, rfl⟩ : a ∈ f.range := hfg ▸ ha
    exact (Nat.card_congr (f.fiberEquivKer y)).trans (IsCyclic.card_powMonoidHom_ker G k)
  · rw [ite_eq_right ha]
    have : IsEmpty {x : G // f x = a} := ⟨fun ⟨x,hx⟩ => ha
      (show a ∈ g.ker from hfg ▸ (show a ∈ f.range from ⟨x, hx⟩))⟩
    exact Nat.card_of_isEmpty

/-- **Power congruence count modulo a prime.** For $p$ prime, $k>0$ and $a\bmod p$, put
$d=\gcd(p-1,k)$. There is one solution of $x^k=a$ if $a=0$. For nonzero $a$ there are
$d$ solutions if $a^{(p-1)/d}=1$ and no solutions otherwise.

Source: K. Conrad, [*Cyclicity of $(\mathbb Z/(p))^\times$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/cyclicmodp.pdf), §2, Theorem 2.6, p. 3. The fiber count is derived here by applying the power map to that cyclic group of order $p-1$. -/
public theorem card_pow_eq_prime {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k) (a : ZMod p) :
    Nat.card {x : ZMod p // x ^ k = a} = if a = 0 then 1 else
      if a ^ ((p - 1) / (p - 1).gcd k) = 1 then (p - 1).gcd k else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    simp only [ite_true, pow_eq_zero_iff hk.ne']
    exact Nat.card_unique
  · rw [ite_eq_right ha]
    let u := Units.mk0 a ha
    let E : {x : (ZMod p)ˣ // x ^ k = u} ≃ {x : ZMod p // x ^ k = a} :=
      { toFun := fun x => ⟨(x.val : ZMod p), by simpa [u] using congrArg Units.val x.property⟩
        invFun := fun x => ⟨Units.mk0 x.val (fun hx => ha (by
          simpa [hx, hk.ne'] using x.property.symm)),
          Units.ext (by simpa [u] using x.property)⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun x => by ext; rfl }
    rw [← Nat.card_congr E, card_power_fiber, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
    have he (r : ℕ) : u ^ r = 1 ↔ a ^ r = 1 := Units.ext_iff
    simp only [he]

end ZMod
