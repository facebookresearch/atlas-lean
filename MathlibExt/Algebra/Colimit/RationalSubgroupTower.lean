/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Colimit.IntegerDegreeTower
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Degree towers for additive subgroups of the rationals

Filter a subgroup by its intersections with the lattices of multiples of $1/n!$. Each
intersection is cyclic, and the resulting colimit lands in the original subgroup of the
rationals. This concerns the coefficient groups, not a construction of a topological telescope.
-/

public noncomputable section

open CategoryTheory Limits AddSubgroup

namespace IntegerDegreeTower

structure Coordinates (H : AddSubgroup ℚ) where
  degree : ℕ → ℤ
  generator : ℕ → H
  next (n : ℕ) : degree n • generator (n + 1) = generator n
  covers (x : H) : ∃ (n : ℕ) (z : ℤ), z • generator n = x
  kill (n : ℕ) : generator n = 0 → degree n = 0

namespace Coordinates

variable {H : AddSubgroup ℚ} (c : Coordinates H)

abbrev cocone : Cocone (diagram c.degree) :=
  coconeOfMaps c.degree (ModuleCat.of ℤ H) (fun n => LinearMap.toSpanSingleton ℤ H (c.generator n))
    fun n z => by
      change z • c.generator n = (c.degree n * z) • c.generator (n + 1)
      rw [mul_comm, mul_smul, c.next]

lemma leg (n : ℕ) (z : ℤ) : c.cocone.ι.app n z = z • c.generator n := rfl

def isColimit : IsColimit c.cocone := by
  apply isColimitOfReflects (forget (ModuleCat ℤ))
  apply Types.FilteredColimit.isColimitOf'
  · intro x; obtain ⟨n, z, h⟩ := c.covers x; exact ⟨n, z, h.symm⟩
  · intro n x y h
    change ℤ at x y
    change x • c.generator n = y • c.generator n at h
    by_cases hz : c.generator n = 0
    · refine ⟨n + 1, homOfLE (Nat.le_succ n), ?_⟩
      change (diagram c.degree).map _ x = (diagram c.degree).map _ y
      rw [successor]; change c.degree n * x = c.degree n * y; rw [c.kill n hz, zero_mul, zero_mul]
    · have hv : (c.generator n : ℚ) ≠ 0 := fun he => hz (Subtype.ext he)
      have he := congrArg Subtype.val h
      change (x : ℚ) * (c.generator n : ℚ) = (y : ℚ) * (c.generator n : ℚ) at he
      have eq : x = y := Int.cast_injective (mul_right_cancel₀ hv he)
      subst y; exact ⟨n, 𝟙 _, rfl⟩

def iso : colimit (diagram c.degree) ≅ ModuleCat.of ℤ H :=
  (colimit.isColimit _).coconePointUniqueUpToIso c.isColimit

lemma iso_stage (n : ℕ) (z : ℤ) : c.iso.hom (colimit.ι (diagram c.degree) n z) =
    z • c.generator n := ConcreteCategory.congr_hom
  ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom c.isColimit n) z

def weightedSum : Free →ₗ[ℤ] H := Finsupp.linearCombination ℤ c.generator

lemma weightedSum_single (n : ℕ) (z : ℤ) :
    c.weightedSum (Finsupp.single n z) = z • c.generator n := Finsupp.linearCombination_single ..

private lemma read_factor : c.weightedSum = (presentationIso _ c.isColimit).hom.hom.comp
    (difference c.degree).range.mkQ := by
  apply Finsupp.lhom_ext; intro n z
  rw [weightedSum, Finsupp.linearCombination_single]
  exact (presentationIso_stage c.degree c.isColimit n z).symm

/-- **Vanishing of a finite sum in a rational degree presentation.** An integral linear
combination of the chosen rational stage generators vanishes exactly when its finitely
supported coefficient vector is a finite sum of the successive stage relations. Its relation
vector is then unique, even when the presented subgroup is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, printed p. 311, for the direct-sum presentation in Example 3F.1.
Uniqueness of the relation vector is derived here. -/
theorem weightedSum_eq_zero_iff (x : Free) :
    c.weightedSum x = 0 ↔ ∃! y, difference c.degree y = x := by
  rw [c.read_factor]
  let e := (presentationIso _ c.isColimit).toLinearEquiv
  change e (Submodule.Quotient.mk x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, hy, fun y' hy' => injective_difference c.degree (hy'.trans hy.symm)⟩
  · rintro ⟨y, hy, _⟩; exact ⟨y, hy⟩

end Coordinates

/-- **Filtering a rational subgroup by factorial denominators.** At stage $n$, take the
intersection of the chosen additive subgroup of $\mathbb Q$ with the integer multiples of
$1/n!$. These are cyclic subgroups with their actual embeddings in the rationals.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for realization by cyclic
stages. The specific factorial filtration of an arbitrary subgroup is chosen here. -/
def lattice (H : AddSubgroup ℚ) (n : ℕ) : AddSubgroup ℚ := H ⊓ zmultiples (n.factorial : ℚ)⁻¹

private lemma chooseGen (H : AddSubgroup ℚ) (n : ℕ) :
    ∃ g : ℚ, 0 ≤ g ∧ zmultiples g = lattice H n := by
  have hc : IsAddCyclic (lattice H n) := AddSubgroup.isAddCyclic_of_le
    (show lattice H n ≤ zmultiples (n.factorial : ℚ)⁻¹ from inf_le_right)
  obtain ⟨g, h⟩ := (lattice H n).isAddCyclic_iff_exists_zmultiples_eq.mp hc
  rcases le_total 0 g with hp | hn
  · exact ⟨g, hp, h⟩
  · exact ⟨-g, neg_nonneg.mpr hn, zmultiples_neg.trans h⟩

private def gen (H : AddSubgroup ℚ) (n : ℕ) := (chooseGen H n).choose
private lemma gen_spec (H : AddSubgroup ℚ) (n : ℕ) :
    0 ≤ gen H n ∧ zmultiples (gen H n) = lattice H n := (chooseGen H n).choose_spec

lemma lattice_mono (H : AddSubgroup ℚ) : Monotone (lattice H) := by
  apply monotone_nat_of_le_succ; intro n
  apply inf_le_inf_left; apply zmultiples_le.mpr
  refine ⟨(n + 1 : ℕ), ?_⟩
  change ((n + 1 : ℕ) : ℚ) * ((n + 1).factorial : ℚ)⁻¹ = _
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast; field_simp

lemma mem_inverseLattice (q : ℚ) (b : ℕ) (hb : 0 < b) :
    q ∈ zmultiples (b : ℚ)⁻¹ ↔ q.den ∣ b := by
  constructor
  · rintro ⟨z, hz⟩
    change (z : ℚ) * (b : ℚ)⁻¹ = q at hz
    have e : q = Rat.divInt z (b : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_mul_inv, hz]
    have hd := Rat.den_dvd z (b : ℤ); rw [← e] at hd; exact_mod_cast hd
  · rintro ⟨k, hk⟩
    refine ⟨q.num * k, ?_⟩
    change (((q.num * k : ℤ) : ℚ) * (b : ℚ)⁻¹) = q
    refine Eq.trans ?_ (Rat.num_div_den q)
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul]
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hk' : k ≠ 0 := by rintro rfl; simp_all
    have h₂ : (k : ℚ) ≠ 0 := by exact_mod_cast hk'
    field_simp

private lemma mem_stage (q : ℚ) : q ∈ zmultiples (q.den.factorial : ℚ)⁻¹ :=
  (mem_inverseLattice _ _ (Nat.factorial_pos _)).mpr (Nat.dvd_factorial q.den_pos le_rfl)

private lemma gen_mem (H : AddSubgroup ℚ) (n : ℕ) : gen H n ∈ lattice H n :=
  (gen_spec H n).2 ▸ mem_zmultiples _

private lemma oneStep (H : AddSubgroup ℚ) (n : ℕ) :
    ∃ z : ℤ, z • gen H (n + 1) = gen H n := by
  change gen H n ∈ zmultiples _; rw [(gen_spec H _).2]
  exact lattice_mono H (Nat.le_succ n) (gen_mem H n)

private def mult (H : AddSubgroup ℚ) (n : ℕ) : ℤ :=
  if gen H n = 0 then 0 else (oneStep H n).choose

/-- **Every additive subgroup of the rationals is an integer degree colimit.** There is a
tower of copies of $\mathbb Z$ with integer multiplication maps whose colimit is the given
subgroup itself. At stage $n$ the integer $z$ maps to $z$ times the nonnegative generator
of the factorial lattice. The zero subgroup is allowed, with all transition maps zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for existence of an integer
tower. The choice of generators and the resulting coordinates are derived here. -/
def subgroupTower (H : AddSubgroup ℚ) : Coordinates H where
  generator n := ⟨gen H n, (gen_mem H n).1⟩
  degree := mult H
  next n := by
    apply Subtype.ext; change mult H n • gen H (n + 1) = gen H n
    unfold mult; split_ifs with hz
    · simp [hz]
    · exact (oneStep H n).choose_spec
  covers x := by
    have hx : (x : ℚ) ∈ lattice H x.val.den := ⟨x.property, mem_stage x⟩
    rw [← (gen_spec H _).2] at hx
    obtain ⟨z, h⟩ := hx
    exact ⟨x.val.den, z, Subtype.ext h⟩
  kill n h := ite_eq_left (congrArg Subtype.val h)

lemma subgroupTower_lattice (H : AddSubgroup ℚ) (n : ℕ) :
    zmultiples ((subgroupTower H).generator n : ℚ) = lattice H n := (gen_spec H n).2

def subgroupIso (H : AddSubgroup ℚ) :
    colimit (diagram (subgroupTower H).degree) ≅ ModuleCat.of ℤ H :=
  (subgroupTower H).iso

/-- **Detecting individual stages inside a rational subgroup.** Under the colimit comparison,
a rational is the image of an integer at stage $n$ precisely when it belongs to the chosen
subgroup and its reduced denominator divides $n!$. This describes the image in the original
rational coordinates without choosing representatives in a quotient.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for the subgroup realization.
The exact stage image of this factorial filtration is derived here. -/
theorem subgroup_stage_iff (H : AddSubgroup ℚ) (n : ℕ) (q : ℚ) :
    (∃ z : ℤ, ((subgroupIso H).hom (colimit.ι (diagram (subgroupTower H).degree) n z) : ℚ) = q) ↔
      q ∈ H ∧ q.den ∣ n.factorial := by
  let g : ℚ := (subgroupTower H).generator n
  trans q ∈ zmultiples g
  · apply exists_congr; intro z
    exact (congrArg Subtype.val ((subgroupTower H).iso_stage n z)).congr_left
  change q ∈ zmultiples ((subgroupTower H).generator n : ℚ) ↔ _
  rw [subgroupTower_lattice]; change (_ ∧ _) ↔ _
  exact and_congr_right fun _ => mem_inverseLattice q _ (Nat.factorial_pos n)

private lemma gen_pos (H : AddSubgroup ℚ) (hH : H ≠ ⊥) (n : ℕ) : 0 < gen H n := by
  apply lt_of_le_of_ne (gen_spec H n).1; intro hz
  obtain ⟨q, hq⟩ := ne_bot_iff_exists_ne_zero.mp hH
  let a := q.val.num
  have ha : (a : ℚ) = q.val.den • (q : ℚ) := by
    have he := Rat.num_div_den q.val
    rw [div_eq_iff (by exact_mod_cast q.val.den_ne_zero)] at he
    simpa only [nsmul_eq_mul, mul_comm] using he
  have hm : (a : ℚ) ∈ H := ha ▸ H.nsmul_mem q.property _
  have hin : (a : ℚ) ∈ lattice H n := ⟨hm, (mem_inverseLattice _ _ (Nat.factorial_pos _)).mpr
    (by simp [a])⟩
  rw [← (gen_spec H n).2, ← hz, zmultiples_zero_eq_bot] at hin
  have h0 : (a : ℚ) = 0 := hin
  apply hq; apply Subtype.ext; change (q : ℚ) = 0
  rw [← Rat.num_div_den q.val]; change (a : ℚ) / _ = _; rw [h0, zero_div]

/-- **Positive degrees for a nonzero rational subgroup.** When the subgroup is nonzero,
every map in its factorial-lattice tower is multiplication by a strictly positive integer.
In particular each transition is injective; no such restriction is imposed on the zero subgroup.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.1, printed p. 311, for the tower realization.
Positivity for this concrete realization is derived here. -/
theorem subgroupTower_positive (H : AddSubgroup ℚ) (hH : H ≠ ⊥) (n : ℕ) :
    0 < (subgroupTower H).degree n := by
  have h := congrArg Subtype.val ((subgroupTower H).next n)
  change ((subgroupTower H).degree n : ℚ) * gen H (n + 1) = gen H n at h
  have hp := (mul_pos_iff_of_pos_right (gen_pos H hH (n + 1))).mp (h ▸ gen_pos H hH n)
  exact_mod_cast hp

lemma subgroupTower_bot (n : ℕ) : (subgroupTower ⊥).degree n = 0 :=
  (subgroupTower ⊥).kill n (Subsingleton.elim ..)

end IntegerDegreeTower
