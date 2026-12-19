/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Exterior-power conductors of radical splitting fields
-/
namespace RadicalExteriorInertia
open Finset
private def prime (b : Bool) : ℕ :=
  if b then 7 else 5

private def act (p a b x : ℕ) : ℕ :=
  (a * x + b) % p

private def orbitLen (p a b x : ℕ) : ℕ :=
  (((List.range p).map (· + 1)).find? fun k => (act p a b)^[k] x = x).getD 0

private def order (p a : ℕ) : ℕ :=
  (((List.range p).map (· + 1)).find? fun k => a ^ k % p = 1).getD 0

private def cycles (p a b d : ℕ) : ℕ :=
  ((range p).filter fun x => orbitLen p a b x = d).card

private lemma parts :
    ∀ s : Bool,
      let p := prime s
      ∀ a : Fin (p - 1),
        ∀ b : Fin p,
          ∀ j : Fin p,
            let u := a.val + 1
            let d := j.val + 1
            cycles p u b.val d =
              (if u = 1 then (if d = (if b.val = 0 then 1 else p) then p else 0)
              else (if d = 1 then 1 else if d = order p u then p - 1 else 0)) :=
  by decide +kernel

private def tr (p a b j : ℕ) : ℤ :=
  if a = 1 then (if b = 0 then (p - 1).choose j else (-1) ^ j)
  else
    let d := order p a
    if d ∣ j then (-1) ^ (j + j / d) * (((p - 1) / d).choose (j / d) : ℕ) else 0

private def wild (p j : ℕ) : ℤ :=
  (∑ b ∈ range p, tr p 1 b j) / p

private def allInv (p j : ℕ) : ℤ :=
  (∑ a ∈ range (p - 1), ∑ b ∈ range p, tr p (a + 1) b j) / ((p : ℤ) * ((p : ℤ) - 1))

private def sw (p j : ℕ) : ℤ :=
  (p : ℤ) * (((p - 1).choose j : ℤ) - wild p j) / ((p : ℤ) - 1)

private def ac (p j : ℕ) : ℤ :=
  sw p j + ((p - 1).choose j : ℤ) - allInv p j

private def out (b : Bool) (j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  if b then
    ([(1, 1, 0, 0), (0, 0, 7, 13), (3, 0, 14, 29), (2, 1, 21, 40), (3, 1, 14, 28),
              (0, 0, 7, 13), (1, 0, 0, 1)] :
            List (ℤ × ℤ × ℤ × ℤ))[j]?.getD
      0
  else
    ([(1, 1, 0, 0), (0, 0, 5, 9), (2, 0, 5, 11), (0, 0, 5, 9), (1, 0, 0, 1)] :
            List (ℤ × ℤ × ℤ × ℤ))[j]?.getD
      0

private def subs (p j : ℕ) : ℕ :=
  (((range p).erase 0).powersetCard j |>.filter fun u => (∑ x ∈ u, x) % p = 0).card

private lemma numbers :
    ∀ b : Bool,
      let p := prime b
      ∀ i : Fin p,
        let j := i.val
        (wild p j, allInv p j, sw p j, ac p j) = out b j ∧ (subs p j : ℤ) = wild p j :=
  by decide +kernel

private def diff (p : ℕ) : ℕ :=
  (p * (p - 1) - 1) + ∑ _i ∈ range p, (p - 1)

private lemma geom {O K : Type*} [CommRing O] [Field K] (inc : O →+* K) (z : O) (α : K)
    (a b : ℕ) (nα : α ≠ 0) (nz : inc z ≠ 0) :
    let Z := inc z
    let π := (Z - 1) / α
    ((Z ^ a - 1) / (Z ^ b * α) - π) * (Z ^ b * α) =
      (Z - 1) * inc ((∑ i ∈ range a, z ^ i) - z ^ b) := by
  intro Z π; dsimp [Z, π]; rw [map_sub, map_sum, map_pow]; simp_rw [map_pow]
  field_simp; linear_combination -(geom_sum_mul (inc z) a)

private lemma ram {p : ℕ} [Fact p.Prime] {O K : Type*} [CommRing O] [Field K]
    (inc : O →+* K) (red : O →+* ZMod p) (z : O) (α : K) (v : K → ℤ)
    (mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (u : ∀ x : O, red x ≠ 0 → inc x ≠ 0 ∧ v (inc x) = 0) (hz : red z = 1)
    (ht : inc z - 1 ≠ 0) (hζ : v (inc z - 1) = p) (hα : α ≠ 0) (hv : v α = (p : ℤ) - 1)
    (a b : Fin p) (h : a.val ≠ 1 ∨ b.val ≠ 0) :
    let Z := inc z
    let π := (Z - 1) / α
    v π = 1 ∧
      v ((Z ^ a.val - 1) / (Z ^ b.val * α) - π) =
        (if a.val = 1 then (p : ℤ) + 1 else 1) := by
  let Z := inc z; let π := (Z - 1) / α; let δ := (Z ^ a.val - 1) / (Z ^ b.val * α) - π
  have zu (n : ℕ) : Z ^ n ≠ 0 ∧ v (Z ^ n) = 0 := by
    simpa only [map_pow] using u (z ^ n) (by simp [hz])
  have vπ : v π = 1 := by
    have e : π * α = Z - 1 := div_mul_cancel₀ _ hα
    have n : π ≠ 0 := div_ne_zero ht hα; have m := mul π α n hα; rw [e, hζ, hv] at m
    omega
  let g := ∑ i ∈ range a.val, z ^ i; let w := g - z ^ b.val
  have rg : red g = (a.val : ZMod p) := by simp [g, hz]
  have eq : δ * (Z ^ b.val * α) = (Z - 1) * inc w :=
    geom inc z α _ _ hα (by simpa using (zu 1).1)
  have unitGeom {j : Fin p} (hj : j.val ≠ 0) :
    inc (∑ i ∈ range j.val, z ^ i) ≠ 0 ∧ v (inc (∑ i ∈ range j.val, z ^ i)) = 0 := by
    apply u
    simpa [hz] using
      (show (j.val : ZMod p) ≠ 0 by
        intro e; apply hj; have ee := congrArg ZMod.val e
        simpa only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] using ee)
  have e : inc w ≠ 0 ∧ v (inc w) = (if a.val = 1 then (p : ℤ) else 0) := by
    by_cases a1 : a.val = 1
    · obtain hb | hb := h; · contradiction
      have neg : v (-1) = 0 ∧ (-1 : K) ≠ 0 := by
        have d := u (-1) (by simp)
        simpa using d.symm
      have same : inc w = (-1) * ((Z - 1) * inc (∑ i ∈ range b.val, z ^ i)) := by
        dsimp [w, g]; rw [a1]; simp [Z, mul_comm (inc z - 1), geom_sum_mul]
      obtain ⟨gn, gv⟩ := unitGeom hb; rw [same, ite_eq_left a1]
      exact
        ⟨mul_ne_zero neg.2 (mul_ne_zero ht gn), by
          rw [mul _ _ neg.2 (mul_ne_zero ht gn), mul _ _ ht gn, gv, neg.1, hζ]; ring⟩
    · rw [ite_eq_right a1]; apply u; rw [map_sub, map_pow, hz, one_pow, rg]
      apply sub_ne_zero.mpr; intro h1
      have c : ((a.val : ZMod p).val) = 1 := by rw [h1, ZMod.val_one]
      exact a1 ((ZMod.val_natCast_of_lt a.isLt).symm.trans c)
  have n : δ ≠ 0 := fun h0 => mul_ne_zero ht e.1 (eq.symm.trans (by rw [h0, zero_mul]))
  have m := mul δ (Z ^ b.val * α) n (mul_ne_zero (zu _).1 hα)
  rw [eq, mul _ _ ht e.1, mul _ _ (zu _).1 hα, (zu _).2, hζ, hv, e.2] at m
  refine ⟨vπ, ?_⟩; change v δ = _; split_ifs at * <;> omega

/-- **Exterior-power conductors for two radical splitting fields.**
Let $p=5$ or $7$ and $L=\mathbf Q_p(\zeta,\alpha)$ with $\alpha^p=p$ and
$\zeta$ a primitive $p$th root. The group acts on the roots of $X^p-p$ by the affine
permutations $x\mapsto ax+b$ on $\mathbf F_p$. Remove the constant line from the
complex permutation representation to obtain $V$. In degrees $j=0,\ldots,p-1$,
the Artin conductors of $\bigwedge^j V$ are $0,9,11,9,1$ at five and
$0,13,29,40,28,13,1$ at seven. The Swan conductors are $0,5,5,5,0$ and
$0,7,14,21,14,7,0$, respectively. The different exponents in $L$ are $39$ and $83$.

Use the Eisenstein degrees $p,p-1$, which are coprime: with the valuation normalized
in $L$ one has $v(\alpha)=p-1$, $v(\zeta-1)=p$ and $\zeta\equiv1$ in the residue field.
For $\pi=(\zeta-1)/\alpha$, the quotient $\sigma\pi/\pi$ has residue $a$.
If $a=1$ and $b\ne0$, then $v(\sigma\pi-\pi)=p+1$; if $a\ne1$, it is one.
By the uniformizer criterion the full group occurs at zero, the translations at
indices one through $p$, and the trivial group thereafter. Use the different sum
and the conductor formula as the weighted sum of codimensions of invariant spaces.

An affine permutation of multiplier order $d>1$ has one fixed point and $(p-1)/d$
cycles of length $d$. Its exterior character polynomial after removing the constant
line is $(1-(-T)^d)^{(p-1)/d}$. A nonidentity translation has polynomial
$(1+T^p)/(1+T)$. Averaging the coefficients gives the full and wild invariants;
the wild dimension also counts the $j$-element subsets of $\mathbf F_p^\times$ with sum zero.

Source: posed as exercises in A. Obus, [Arizona Winter School 2012 problem sets](https://swc-math.github.io/aws/2012/2012ObusProblemSets.pdf#page=6),
Set 2, Problems 6 and 13, pp. 3–4, and Set 3, Problems 2–5, pp. 5–6. The exercises
ask for ramification and the faithful representation. The exterior powers are derived here.
-/
public theorem exterior_power_conductors_of_two_prime_radical_splitting_fields :
    ∀ s : Bool,
      let p := if s then 7 else 5
      let per (a b x : ℕ) := (a * x + b) % p
      let d (a : ℕ) := (((List.range p).map (· + 1)).find? fun k => a ^ k % p = 1).getD 0
      let tr (a b j : ℕ) : ℤ :=
        if a = 1 then (if b = 0 then (p - 1).choose j else (-1) ^ j)
        else
          if d a ∣ j then (-1) ^ (j + j / d a) * (((p - 1) / d a).choose (j / d a) : ℕ)
          else 0
      let wild (j : ℕ) : ℤ := (∑ b ∈ range p, tr 1 b j) / p
      let full (j : ℕ) : ℤ :=
        (∑ a ∈ range (p - 1), ∑ b ∈ range p, tr (a + 1) b j) / ((p : ℤ) * ((p : ℤ) - 1))
      let sw (j : ℕ) : ℤ := (p : ℤ) * (((p - 1).choose j : ℤ) - wild j) / ((p : ℤ) - 1)
      (∀ (O K : Type) [CommRing O] [Field K] (inc : O →+* K) (red : O →+* ZMod p) (z : O)
          (α : K) (v : K → ℤ),
          (∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) →
            (∀ x : O, red x ≠ 0 → inc x ≠ 0 ∧ v (inc x) = 0) →
              red z = 1 →
                inc z - 1 ≠ 0 →
                  v (inc z - 1) = p →
                    α ≠ 0 →
                      v α = (p : ℤ) - 1 →
                        ∀ a b : Fin p,
                          a.val ≠ 1 ∨ b.val ≠ 0 →
                            let Z := inc z
                            let π := (Z - 1) / α
                            v π = 1 ∧
                              v ((Z ^ a.val - 1) / (Z ^ b.val * α) - π) =
                                (if a.val = 1 then (p : ℤ) + 1 else 1)) ∧
        (∀ a : Fin (p - 1),
            ∀ b j : Fin p,
              let u := a.val + 1
              let n := j.val + 1
              ((range p).filter fun x =>
                    (((List.range p).map (· + 1)).find? fun k =>
                            (per u b.val)^[k] x = x).getD
                        0 =
                      n).card =
                (if u = 1 then (if n = (if b.val = 0 then 1 else p) then p else 0)
                else (if n = 1 then 1 else if n = d u then p - 1 else 0))) ∧
          (∀ i : Fin p,
              let j := i.val
              (wild j, full j, sw j, sw j + ((p - 1).choose j : ℤ) - full j) =
                  (if s then
                    ([(1, 1, 0, 0), (0, 0, 7, 13), (3, 0, 14, 29), (2, 1, 21, 40),
                              (3, 1, 14, 28), (0, 0, 7, 13), (1, 0, 0, 1)] :
                            List (ℤ × ℤ × ℤ × ℤ))[j]?.getD
                      0
                  else
                    ([(1, 1, 0, 0), (0, 0, 5, 9), (2, 0, 5, 11), (0, 0, 5, 9),
                              (1, 0, 0, 1)] :
                            List (ℤ × ℤ × ℤ × ℤ))[j]?.getD
                      0) ∧
                (((((range p).erase 0).powersetCard j).filter fun u =>
                        (∑ x ∈ u, x) % p = 0).card :
                    ℤ) =
                  wild j) ∧
            (p * (p - 1) - 1) + (∑ _i ∈ range p, (p - 1)) = (if s then 83 else 39) := by
  intro s p per d tr wild full sw; refine ⟨?_, parts s, numbers s, ?_⟩
  · intro O K _ _ inc red z α v
    let instRadicalPrime : Fact p.Prime := ⟨by cases s <;> decide⟩
    exact @ram p instRadicalPrime O K _ _ inc red z α v
  · cases s <;> decide


end RadicalExteriorInertia
