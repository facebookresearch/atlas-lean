/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Torsion-free groups of generalized periodic elements (Kourovka Notebook Problem 3.11)

The Archive asks whether there exists a finitely generated torsion-free group all of whose
elements are generalized periodic. The proof constructs such a group in a product of three
infinite dihedral groups.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue (2026), Archive of Solved Problems, Problem 3.11 (Yu. M. Gorchakov).
  The solution entry records V. A. Churkin’s example and four-conjugate identity (1973),
  which the affine proof uses: <https://arxiv.org/html/1401.0300v49#p1505>.
* A. P. Goryushkin, *Example of a finitely generated G-periodic torsion-free group*,
  Siberian Mathematical Journal 14 (1973), no. 1, 146–148, the original construction
  cited by the Archive: <https://doi.org/10.1007/BF00967275>.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.11 (Yu. M.
Gorchakov). UnsolvedMath record UM-00700165 (`KOU-3.11`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11Wanted

open DihedralGroup

private abbrev AffineTriple := DihedralGroup 0 × DihedralGroup 0 × DihedralGroup 0

private def a : AffineTriple := (r 1, sr 1, sr 0)
private def b : AffineTriple := (sr 0, r 1, sr 1)

private def exponentParity : DihedralGroup 0 →* Multiplicative (ZMod 2) where
  toFun
    | r i | sr i => Multiplicative.ofAdd (ZMod.castHom (dvd_zero 2) (ZMod 2) i)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom (dvd_zero 2) (ZMod 2) 0) = 1
    rw [map_zero]
    rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      apply Multiplicative.toAdd.injective <;>
      change (ZMod.castHom (dvd_zero 2) (ZMod 2)) _ = _ + _ <;>
      simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

private def reflection : DihedralGroup 0 →* Multiplicative (ZMod 2) where
  toFun
    | r _ => Multiplicative.ofAdd 0
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      rfl

private def witnessGroup : Subgroup AffineTriple := Subgroup.closure {a, b}

-- The cyclic parity relations record the translation exponents modulo two, and the
-- last relation says that an even number of coordinates are reflected.
private lemma witness_parity {g : AffineTriple} (hg : g ∈ witnessGroup) :
    exponentParity g.1 = reflection g.2.1 ∧
    exponentParity g.2.1 = reflection g.2.2 ∧
    exponentParity g.2.2 = reflection g.1 ∧
    reflection g.2.2 = reflection g.1 * reflection g.2.1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · decide
    · obtain rfl := Set.mem_singleton_iff.mp hx
      decide
  | one => simp
  | mul x y _ _ hx hy =>
    simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2,
      hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, mul_mul_mul_comm]
  | inv x _ hx => simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, mul_comm]

private lemma rotation_eq_zero_of_finOrder {i : ZMod 0} (h : IsOfFinOrder (r i)) : i = 0 := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [r_pow, DihedralGroup.one_def, r.injEq] at he
  exact (mul_eq_zero.mp he).resolve_right (by simpa using hn.ne')

private lemma witness_torsion_free (g : witnessGroup) (h : IsOfFinOrder g) : g = 1 := by
  have hg := witness_parity g.property
  have h' := witnessGroup.subtype.isOfFinOrder h
  have h₁ := (MonoidHom.fst (DihedralGroup 0) _).isOfFinOrder h'
  have h₂ := ((MonoidHom.fst (DihedralGroup 0) (DihedralGroup 0)).comp
    (MonoidHom.snd (DihedralGroup 0) _)).isOfFinOrder h'
  have h₃ := ((MonoidHom.snd (DihedralGroup 0) (DihedralGroup 0)).comp
    (MonoidHom.snd (DihedralGroup 0) _)).isOfFinOrder h'
  change IsOfFinOrder g.val.1 at h₁
  change IsOfFinOrder g.val.2.1 at h₂
  change IsOfFinOrder g.val.2.2 at h₃
  let flip := Multiplicative.ofAdd (1 : ZMod 2)
  have hflip : flip ≠ 1 := by decide
  have mustReflect (d : DihedralGroup 0) (hd : IsOfFinOrder d)
      (hp : exponentParity d = flip) : reflection d = flip := by
    cases d with
    | sr i => rfl
    | r i =>
      exfalso
      apply hflip
      change flip = Multiplicative.ofAdd (0 : ZMod 2)
      simpa only [rotation_eq_zero_of_finOrder hd, exponentParity, MonoidHom.coe_mk,
        OneHom.coe_mk, map_zero] using hp.symm
  have noFirst : reflection g.val.1 ≠ flip := by
    intro hx
    have hz := mustReflect _ h₃ (hg.2.2.1.trans hx)
    have hy := mustReflect _ h₂ (hg.2.1.trans hz)
    have hbad : flip ≠ flip * flip := by decide
    exact hbad (by simpa only [hx, hy, hz] using hg.2.2.2)
  have noSecond : reflection g.val.2.1 ≠ flip :=
    fun hy => noFirst (mustReflect _ h₁ (hg.1.trans hy))
  have noThird : reflection g.val.2.2 ≠ flip :=
    fun hz => noSecond (mustReflect _ h₂ (hg.2.1.trans hz))
  have eqOne (d : DihedralGroup 0) (hd : IsOfFinOrder d) (hn : reflection d ≠ flip) : d = 1 := by
    cases d with
    | r i => rw [rotation_eq_zero_of_finOrder hd, r_zero]
    | sr i => exact (hn rfl).elim
  exact Subtype.ext (Prod.ext (eqOne _ h₁ noFirst)
    (Prod.ext (eqOne _ h₂ noSecond) (eqOne _ h₃ noThird)))

-- In each coordinate at least one generator reflects. Conjugation by a reflection
-- negates a translation, so the four conjugates of a square cancel coordinatewise.
private lemma square_conjugates (g : AffineTriple) :
    g ^ 2 * (a⁻¹ * g ^ 2 * a) * (b⁻¹ * g ^ 2 * b) *
      ((a * b)⁻¹ * g ^ 2 * (a * b)) = 1 := by
  rcases g with ⟨x, y, z⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [a, b, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Prod.pow_fst,
      Prod.pow_snd, Prod.fst_one, Prod.snd_one]
  · cases x <;> simp only [sq, DihedralGroup.one_def, r_mul_r, r_mul_sr, sr_mul_r,
      sr_mul_sr, inv_r, inv_sr, r.injEq, sub_eq_add_neg] <;> abel
  · cases y <;> simp only [sq, DihedralGroup.one_def, r_mul_r, sr_mul_r,
      sr_mul_sr, inv_r, inv_sr, r.injEq, sub_eq_add_neg] <;> abel
  · cases z <;> simp only [sq, DihedralGroup.one_def, r_mul_r, sr_mul_r,
      sr_mul_sr, inv_r, inv_sr, r.injEq, sub_eq_add_neg] <;> abel

/-!
The formal statement requires the group to be nontrivial and the list of conjugates to be nonempty:
the trivial group would otherwise qualify vacuously, and the empty product is `1`.
Torsion-free means that every nonidentity element has infinite order.
-/

/-- Kourovka 3.11 (Yu. M. Gorchakov): there is a non-trivial finitely generated torsion-free
group all of whose elements `g` are generalized periodic: `x₁⁻¹ g x₁ ⋯ xₙ⁻¹ g xₙ = 1` for some
`n ≥ 1` and `x₁, …, xₙ`. -/
def existsFGTorsionFreeGeneralizedPeriodic : Prop :=
  ∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.FG G ∧ (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
    ∀ g : G, ∃ (n : ℕ) (x : Fin n → G), 1 ≤ n ∧
      ((List.finRange n).map fun i => (x i)⁻¹ * g * x i).prod = 1

/-- **Existence of a finitely generated torsion-free generalized periodic group (Kourovka 3.11).**
There is a non-trivial finitely generated torsion-free group in which every element is generalized
periodic. The construction uses integral affine transformations and the identity
$x^2(x^2)^a(x^2)^b(x^2)^{ab}=1$ recorded by V. A. Churkin in the Kourovka Archive,
<https://arxiv.org/html/1401.0300v49#p1505>. The Archive also cites the construction in
A. P. Goryushkin, *Example of a finitely generated G-periodic torsion-free group*,
Siberian Mathematical Journal 14 (1973), 146–148. -/
public theorem existsFGTorsionFreeGeneralizedPeriodic_holds :
    existsFGTorsionFreeGeneralizedPeriodic := by
  classical
  have ha : a ∈ witnessGroup := Subgroup.subset_closure (by simp)
  have hb : b ∈ witnessGroup := Subgroup.subset_closure (by simp)
  let A : witnessGroup := ⟨a, ha⟩
  let B : witnessGroup := ⟨b, hb⟩
  have hA : A ≠ 1 := by
    intro h
    have hp := congrArg (fun g : witnessGroup => g.val.2.1) h
    change sr 1 = (1 : DihedralGroup 0) at hp
    simp [DihedralGroup.one_def, -r_zero] at hp
  refine ⟨witnessGroup, inferInstance, ⟨⟨A, 1, hA⟩⟩, ?_, ?_, ?_⟩
  · exact (Group.fg_iff_subgroup_fg _).mpr <|
      (Subgroup.fg_iff _).mpr ⟨{a, b}, rfl, by simp⟩
  · exact fun g hne hg => hne (witness_torsion_free g hg)
  · intro g
    refine ⟨8, ![1, 1, A, A, B, B, A * B, A * B], by decide, ?_⟩
    have hsq : g ^ 2 * (A⁻¹ * g ^ 2 * A) * (B⁻¹ * g ^ 2 * B) *
        ((A * B)⁻¹ * g ^ 2 * (A * B)) = 1 := Subtype.ext (square_conjugates g.val)
    convert hsq using 1
    simp [List.finRange_succ, pow_two]
    group

end MathlibExt.GroupTheory.GeneralizedPeriodicTorsionFreeKourovka3Problem11Wanted
