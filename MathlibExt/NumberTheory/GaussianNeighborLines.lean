/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian directions fixed by complex multiplication at a prime

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 22, proof of Theorem 22.5.
-/

namespace GaussianInt
variable {K : Type*} [Field K]

private def line (c : K) : Submodule K (K × K) where
  carrier := {v | v.2 = c*v.1}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change _ + _ = c*(_+_); rw [mul_add]; exact congrArg₂ _ ha hb
  smul_mem' := by intro s v hv; change s*v.2 = c*(s*v.1); change v.2 = _ at hv; rw [hv]; ring

private abbrev Lines (K : Type*) [Field K] := {L : Submodule K (K × K) //
  Module.finrank K L = 1 ∧ ∀ v ∈ L, (-v.2,v.1) ∈ L}

private def ofRoot (r : {c : K // c^2 = -1}) : Lines K := by
  refine ⟨line r.1,finrank_eq_one_iff'.mpr ?_,?_⟩
  · refine ⟨⟨(1,r.1),by change _ = _*1; simp⟩,?_,?_⟩
    · intro e; exact one_ne_zero (congrArg (fun v : line r.1 => v.1.1) e)
    · intro w; refine ⟨w.1.1,Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact mul_one _
      · exact (mul_comm ..).trans w.2.symm
  · intro v hv; change v.2 = r.1*v.1 at hv; change v.1 = r.1*(-v.2)
    rw [hv]; linear_combination v.1*r.2

private lemma bij : Function.Bijective (ofRoot (K := K)) := by
  constructor
  · intro a b h
    have hL := congrArg Subtype.val h; change line a.1 = line b.1 at hL
    have hp : (1,a.1) ∈ line a.1 := by change _ = _ * 1; simp
    rw [hL] at hp; change a.1 = b.1*1 at hp; exact Subtype.ext (by simpa using hp)
  · rintro ⟨L,hr,hs⟩
    obtain ⟨v,hv,gen⟩ := finrank_eq_one_iff'.mp hr
    let a := v.1.1
    let b := v.1.2
    have coords : v.1 = (a,b) := rfl
    have mem : (a,b) ∈ L := coords ▸ v.2
    obtain ⟨s,he⟩ := gen ⟨(-b,a),hs _ mem⟩
    have e₁ := congrArg (fun w : L => w.1.1) he; have e₂ := congrArg (fun w : L => w.1.2) he
    change s*v.1.1 = -b at e₁; change s*v.1.2 = a at e₂; rw [coords] at e₁ e₂
    change s*a = -b at e₁; change s*b = a at e₂
    have ha : a ≠ 0 := by
      intro ha; have hb : b = 0 := by simpa [ha] using e₁.symm
      exact hv (Subtype.ext (by rw [coords,ha,hb]; rfl))
    have hh : (b/a)^2 = -1 := by field_simp; linear_combination b*e₁-a*e₂
    refine ⟨⟨b/a,hh⟩,Subtype.ext ?_⟩
    change line (b/a) = L
    ext ⟨x,y⟩; change y = b/a*x ↔ _; constructor
    · intro h; have hmem := L.smul_mem (x/a) mem
      convert hmem using 1; ext <;> dsimp <;> field_simp [ha] at *; grind
    · intro h; obtain ⟨k,hk⟩ := gen ⟨(x,y),h⟩
      have e := congrArg Subtype.val hk
      change k • v.1 = (x,y) at e; rw [coords] at e
      obtain ⟨ex,ey⟩ := Prod.mk.inj e; change k*a=x at ex; change k*b=y at ey
      rw [←ex,←ey]; field_simp

/-- **Slope parametrization of quarter-turn invariant lines.**
For a field $K$, each line in $K^2$ stable under $(x,y)\mapsto(-y,x)$ has a unique slope
$c\in K$ with $c^2=-1$, and its points are exactly $(x,cx)$ for $x\in K$. Conversely each
such slope gives a stable line, including in characteristic two.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 22](https://math.mit.edu/classes/18.783/2025/LectureNotes22.pdf), Fall 2025, Theorem 22.5, p. 3, for the stable-sublattice criterion. The coordinate bijection is derived here for the Gaussian action. -/
public theorem quarter_turn_stable_lines {K : Type*} [Field K] :
    ∃ e : {r : K // r ^ 2 = -1} ≃ {L : Submodule K (K × K) // Module.finrank K L = 1 ∧
        ∀ v ∈ L, (-v.2, v.1) ∈ L}, ∀ r x y, (x, y) ∈ (e r).1 ↔ y = r.1 * x :=
  ⟨Equiv.ofBijective _ bij,fun _ _ _ => Iff.rfl⟩

private lemma twoCount : ((Finset.univ : Finset (ZMod 2)).filter fun x => x^2 = -1).card = 1 := by
  decide

/-- **Prime directions in the Gaussian lattice stable under multiplication by the imaginary unit.**
Let $p$ be prime. On $\mathbb Z[i]/p\mathbb Z[i]\cong\mathbb F_p^2$, multiplication by $i$
is $(x,y)\mapsto(-y,x)$. Its invariant one-dimensional subspaces are exactly the graphs
$y=cx$ for $c^2=-1$. They correspond to the $i$-stable index-$p$ neighbors of the Gaussian
lattice by inverse image modulo $p$. There is one direction for $p=2$, two for
$p\equiv1\pmod4$, and none for $p\equiv3\pmod4$. This counts lines, not distinct $j$-values.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 22](https://math.mit.edu/classes/18.783/2025/LectureNotes22.pdf), Fall 2025, proof of Theorem 22.5, p. 3. The Gaussian coordinate parametrization and count are derived here. -/
public theorem gaussian_cm_stable_neighbor_lines (p : ℕ) [hp : Fact p.Prime] :
    Nat.card {L : Submodule (ZMod p) (ZMod p × ZMod p) // Module.finrank (ZMod p) L = 1 ∧
      ∀ v ∈ L, (-v.2, v.1) ∈ L} = if p = 2 then 1 else if p % 4 = 1 then 2 else 0 := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij (K := ZMod p)))]
  by_cases h : p = 2
  · subst p; rw [ite_eq_left rfl, Nat.card_eq_fintype_card,Fintype.card_subtype]; exact twoCount
  rw [ite_eq_right h, Nat.card_eq_fintype_card,Fintype.card_subtype]
  have he := legendreSym.card_sqrts p h (-1)
  have ho : p % 2 ≠ 0 := by obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two h; omega
  simp only [Int.cast_neg,Int.cast_one,Set.toFinset_ofPred,legendreSym.at_neg_one h,
    ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right ho] at he
  split <;> rename_i eq <;> simp only [eq,↓reduceIte] at he <;> omega

end GaussianInt
