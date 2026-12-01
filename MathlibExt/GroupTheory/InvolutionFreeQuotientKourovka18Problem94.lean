/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.Atoms
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Ring

/-!
# Involutions in quotients by a normal closure (Kourovka Notebook Problem 18.94)

We use the Klein bottle group in the form ℤ ⋊ ℤ, with the second generator acting by
inversion on the first factor. The elements `a = (0, 1)` and `b = (1, 1)` have the same square.
Killing `a` makes the image of `b` square to one, and its odd first coordinate detects it
in the quotient.

For Problem 1.38, the same group is an `N⁰`-group but not an `Ñ`-group. Cyclic subgroups
of translations are normal. For a generator with nonzero second coordinate, adjoin translations
by multiples of `2 ^ i` to its cyclic subgroup. The resulting normal tower meets in that cyclic
subgroup. Elements whose first coordinate is divisible by three form a nonnormal maximal subgroup.

## References

* E. I. Khukhro and V. D. Mazurov (eds.),
  *Unsolved Problems in Group Theory: The Kourovka Notebook*, 21st issue,
  arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.38
  (Sh. S. Kemkhadze), https://arxiv.org/html/1401.0300v49#p1402. The archive attributes the
  negative answer to Yu. I. Merzlyakov (1973) and gives a free-group example; here we use
  a Klein bottle group instead.
* M. I. Kargapolov and Ju. I. Merzljakov, *Fundamentals of the Theory of Groups*, Graduate Texts
  in Mathematics 62, Springer (1979), §22.1, for the definition of an `Ñ`-group.
* Khukhro and Mazurov, *The Kourovka Notebook*, same edition, Archive of Solved Problems,
  Problem 18.94 (A. I. Sozutov), https://arxiv.org/html/1401.0300v49#p2044, for the examples
  resolving that question.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InvolutionFreeQuotientKourovka18Problem94Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.94 (A. I.
Sozutov). UnsolvedMath record UM-00701523 (`KOU-18.94`), dataset ulamai/UnsolvedMath v1.8.0.

Without involutions means `g² = 1 → g = 1`; `⟨(aⁿ)^G⟩` is the normal closure of `aⁿ`.
-/

/-- **Sozutov's question on involutions in quotients (Kourovka 18.94).** This is the statement
that whenever $G$ is a group without involutions (if $g^2 = 1$ then $g = 1$), $a \in G$ is not the
square of any element of $G$, and $n$ is an odd natural number, the quotient of $G$ by the normal
closure of $a^n$ has no involutions: every element $y$ of the quotient with $y^2 = 1$ is $1$. -/
def involutionFreeQuotientByNonSquarePower : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, g ^ 2 = 1 → g = 1) → ∀ a : G, (¬ ∃ x : G, x ^ 2 = a) →
    ∀ n : ℕ, Odd n → ∀ y : G ⧸ Subgroup.normalClosure {a ^ n}, y ^ 2 = 1 → y = 1

private abbrev inversionAction : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  zpowersHom _ (MulEquiv.inv _)

private abbrev KleinBottle := Multiplicative ℤ ⋊[inversionAction] Multiplicative ℤ

private theorem kleinBottle_sq_eq_one (g : KleinBottle) (hg : g ^ 2 = 1) : g = 1 := by
  rw [sq] at hg
  have hr := congrArg (fun x : KleinBottle ↦ x.right.toAdd) hg
  change g.right.toAdd + g.right.toAdd = 0 at hr
  have hr' : g.right = 1 := show g.right.toAdd = 0 by omega
  apply SemidirectProduct.ext _ hr'
  have hl := congrArg SemidirectProduct.left hg
  simp only [SemidirectProduct.mul_left, hr', map_one, MulAut.one_apply,
    SemidirectProduct.one_left] at hl
  change g.left.toAdd + g.left.toAdd = 0 at hl
  change g.left.toAdd = 0
  omega

/-- Inversion preserves parity, so the first coordinate modulo two is a homomorphism. -/
private def leftParity : KleinBottle →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.left.toAdd : ZMod 2)
  map_one' := rfl
  map_mul' g h := by
    have hinv : (MulEquiv.inv (Multiplicative ℤ) : MulAut _) ^ (2 : ℤ) = 1 := by
      ext x
      exact inv_inv x
    change ((g.left.toAdd + ((inversionAction g.right) h.left).toAdd : ℤ) : ZMod 2) =
      (g.left.toAdd : ZMod 2) + (h.left.toAdd : ZMod 2)
    rw [Int.cast_add]
    congr 1
    rcases Int.even_or_odd' g.right.toAdd with ⟨k, hk | hk⟩
    · simp [inversionAction, hk, zpow_mul, hinv]
    · simp [inversionAction, hk, zpow_add, zpow_mul, hinv,
        ZMod.neg_eq_self_mod_two]

/--
**Quotients by the normal closure of an odd power of a non-square can have involutions.** There
exist a group $G$ without involutions (if $g^2 = 1$ then $g = 1$), an element $a \in G$ that is
not the square of any element of $G$, and an odd natural number $n$ such that the quotient of $G$
by the normal closure of $a^n$ contains an involution, that is, an element $y \ne 1$ with
$y^2 = 1$. This answers Kourovka Problem 18.94 in the negative.

Besides an example of V. I. Trofimov, the group $G = \langle a, b \mid a^2 = b^2 \rangle$ with
$n = 1$ is an example: its quotient by the normal closure of $a$ has order $2$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.94 (A. I.
Sozutov); resolution: V. I. Trofimov (example), as recorded in the Kourovka Archive, Problem 18.94,
Kourovka Archive, Problem 18.94: No, not always, by an example of V. I. Trofimov; another example: G
= ⟨a, b | a² = b²⟩ modulo ⟨a^G⟩ has order 2, https://arxiv.org/abs/1401.0300v49.
-/
theorem involutionFreeQuotientByNonSquarePower_refuted :
    ¬ involutionFreeQuotientByNonSquarePower := by
  let a : KleinBottle := ⟨1, Multiplicative.ofAdd 1⟩
  let b : KleinBottle := ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩
  have ha : ¬ ∃ x : KleinBottle, x ^ 2 = a := by
    rintro ⟨x, hx⟩
    rw [sq] at hx
    have hr := congrArg (fun g : KleinBottle ↦ g.right.toAdd) hx
    change x.right.toAdd + x.right.toAdd = 1 at hr
    omega
  have hab : b ^ 2 = a ^ 2 := rfl
  let N := Subgroup.normalClosure ({a ^ 1} : Set KleinBottle)
  let q := QuotientGroup.mk' N
  have hqa : q a = 1 := (QuotientGroup.eq_one_iff a).2 (Subgroup.subset_normalClosure (by simp))
  have hqb : q b ^ 2 = 1 := by rw [← map_pow, hab, map_pow, hqa, one_pow]
  intro h
  have hb := h KleinBottle kleinBottle_sq_eq_one a ha 1 odd_one (q b) hqb
  have hN : N ≤ leftParity.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (by rw [pow_one]; rfl))
  have hparity := hN ((QuotientGroup.eq_one_iff b).1 hb)
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hparity

end MathlibExt.GroupTheory.InvolutionFreeQuotientKourovka18Problem94Wanted

namespace MathlibExt.GroupTheory.InvolutionFreeQuotientKourovka18Problem94Wanted

open Subgroup SemidirectProduct

private theorem inversionAction_eq (n a : Multiplicative ℤ) :
    inversionAction n a = a ∨ inversionAction n a = a⁻¹ := by
  have hinv : (MulEquiv.inv (Multiplicative ℤ) : MulAut _) ^ (2 : ℤ) = 1 := by
    ext x
    exact inv_inv x
  rcases Int.even_or_odd' n.toAdd with ⟨k, hk | hk⟩
  · exact Or.inl (by simp [inversionAction, hk, zpow_mul, hinv])
  · exact Or.inr (by simp [inversionAction, hk, zpow_add, zpow_mul, hinv])

private abbrev tr : Multiplicative ℤ →* KleinBottle := SemidirectProduct.inl

private abbrev height : KleinBottle →* Multiplicative ℤ := SemidirectProduct.rightHom

private theorem conj_tr (x : KleinBottle) (a : Multiplicative ℤ) :
    x * tr a * x⁻¹ = tr (inversionAction x.right a) := by
  symm
  apply eq_mul_inv_iff_mul_eq.mpr
  symm
  apply SemidirectProduct.ext <;> simp [mul_comm]

private def translations (d : ℤ) : Subgroup KleinBottle :=
  (zpowers (Multiplicative.ofAdd d)).map tr

private theorem mem_translations (d : ℤ) (x : KleinBottle) :
    x ∈ translations d ↔ x.right = 1 ∧ d ∣ x.left.toAdd := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha
    refine ⟨right_inl _, n, ?_⟩
    rw [left_inl]
    change n * d = d * n
    exact mul_comm _ _
  · rintro ⟨hr, n, hn⟩
    refine ⟨(Multiplicative.ofAdd d) ^ n, zpow_mem_zpowers _ _, ?_⟩
    apply SemidirectProduct.ext
    · rw [left_inl]
      change n * d = x.left.toAdd
      rw [mul_comm, ← hn]
    · rw [right_inl, hr]

private instance translations_normal (d : ℤ) : (translations d).Normal := by
  constructor
  intro x hx y
  obtain ⟨a, ha, rfl⟩ := hx
  rw [conj_tr]
  apply mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  rcases inversionAction_eq y.right a with h | h
  · rwa [h]
  · rw [h]
    exact (zpowers _).inv_mem ha

private theorem translations_antitone {d e : ℤ} (h : d ∣ e) : translations e ≤ translations d :=
  fun x hx ↦ let ⟨hr, hl⟩ := (mem_translations e x).mp hx
    (mem_translations d x).mpr ⟨hr, h.trans hl⟩

private theorem zpowers_eq_translations (g : KleinBottle) (hg : g.right = 1) :
    zpowers g = translations g.left.toAdd := by
  rw [translations, MonoidHom.map_zpowers]
  congr 1
  apply SemidirectProduct.ext <;> simp [hg]

private def cyclicTower (g : KleinBottle) (i : ℕ) : Subgroup KleinBottle :=
  translations (2 ^ i) ⊔ zpowers g

private theorem cyclicTower_antitone (g : KleinBottle) : Antitone (cyclicTower g) := by
  intro i j hij
  exact sup_le_sup_right (translations_antitone (pow_dvd_pow 2 hij)) _

private theorem mem_cyclicTower {g x : KleinBottle} {i : ℕ} :
    x ∈ cyclicTower g i ↔ ∃ n : ℤ, x * (g ^ n)⁻¹ ∈ translations (2 ^ i) := by
  rw [cyclicTower, mem_sup_of_normal_left]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hb
    exact ⟨n, by simpa [mul_assoc] using ha⟩
  · rintro ⟨n, hn⟩
    exact ⟨x * (g ^ n)⁻¹, hn, g ^ n, zpow_mem_zpowers _ _, by simp⟩

private theorem height_eq_iff (x y : KleinBottle) :
    (x * y⁻¹).right = 1 ↔ x.right = y.right := by
  change height (x * y⁻¹) = 1 ↔ height x = height y
  rw [map_mul, map_inv, mul_inv_eq_one]

private theorem cyclicTower_zero_normal (g : KleinBottle) : (cyclicTower g 0).Normal := by
  have heq : cyclicTower g 0 = (zpowers g.right).comap height := by
    ext x
    simp only [mem_cyclicTower, mem_translations, pow_zero, one_dvd, and_true, height_eq_iff,
      mem_comap, mem_zpowers_iff]
    change (∃ n : ℤ, height x = height (g ^ n)) ↔ ∃ n : ℤ, _
    simp only [map_zpow]
    exact exists_congr (fun _ ↦ eq_comm)
  rw [heq]
  infer_instance

private theorem tr_conj (a : Multiplicative ℤ) (x : KleinBottle) :
    tr a * x * (tr a)⁻¹ = tr (a * (inversionAction x.right a)⁻¹) * x := by
  rw [← map_inv]
  apply SemidirectProduct.ext <;> simp [mul_comm, mul_assoc]

private theorem cyclicTower_step (g : KleinBottle) (i : ℕ) :
    ((cyclicTower g (i + 1)).subgroupOf (cyclicTower g i)).Normal := by
  rw [normal_subgroupOf_iff_le_normalizer (cyclicTower_antitone g (Nat.le_succ i))]
  change translations (2 ^ i) ⊔ zpowers g ≤ normalizer (cyclicTower g (i + 1) : Set KleinBottle)
  refine sup_le ?_ (le_sup_right.trans le_normalizer)
  have hconj {z x : KleinBottle} (hz : z ∈ translations (2 ^ i))
      (hx : x ∈ cyclicTower g (i + 1)) : z * x * z⁻¹ ∈ cyclicTower g (i + 1) := by
    obtain ⟨a, ha, rfl⟩ := hz
    rw [tr_conj]
    apply (cyclicTower g (i + 1)).mul_mem _ hx
    refine (le_sup_left : translations (2 ^ (i + 1)) ≤ cyclicTower g (i + 1)) ?_
    have ha' : (2 : ℤ) ^ i ∣ a.toAdd := by
      simpa only [left_inl] using ((mem_translations (2 ^ i) (tr a)).1 ⟨a, ha, rfl⟩).2
    apply (mem_translations _ _).2
    refine ⟨right_inl _, ?_⟩
    simp only [left_inl]
    rcases inversionAction_eq x.right a with h | h
    · rw [h]
      simp
    · obtain ⟨k, hk⟩ := ha'
      rw [h, inv_inv, pow_succ]
      change (2 : ℤ) ^ i * 2 ∣ a.toAdd + a.toAdd
      exact ⟨k, by rw [hk]; ring⟩
  intro z hz
  exact mem_normalizer_iff.mpr fun x ↦ ⟨hconj hz, fun hx ↦ by
    simpa [mul_assoc] using hconj ((translations (2 ^ i)).inv_mem hz) hx⟩

private theorem iInf_cyclicTower (g : KleinBottle) (hg : g.right ≠ 1) :
    (⨅ i, cyclicTower g i) = zpowers g := by
  refine le_antisymm ?_ (le_iInf fun _ ↦ le_sup_right)
  intro x hx
  have hxi := mem_iInf.mp hx
  obtain ⟨n, hn⟩ := mem_cyclicTower.mp (hxi 0)
  have heq : ∀ i, x * (g ^ n)⁻¹ ∈ translations (2 ^ i) := by
    intro i
    obtain ⟨m, hm⟩ := mem_cyclicTower.mp (hxi i)
    have hright : (g ^ m).right = (g ^ n).right :=
      ((height_eq_iff _ _).1 ((mem_translations _ _).1 hm).1).symm.trans
        ((height_eq_iff _ _).1 ((mem_translations _ _).1 hn).1)
    change height (g ^ m) = height (g ^ n) at hright
    rw [map_zpow, map_zpow] at hright
    have hmul := congrArg Multiplicative.toAdd hright
    change m * g.right.toAdd = n * g.right.toAdd at hmul
    rwa [mul_right_cancel₀ (show g.right.toAdd ≠ 0 from hg) hmul] at hm
  let y := x * (g ^ n)⁻¹
  have hyl : y.left.toAdd = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((mem_translations _ _).1 (heq y.left.toAdd.natAbs)).2
    change y.left.toAdd.natAbs < ((2 : ℤ) ^ y.left.toAdd.natAbs).natAbs
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  have hy : y = 1 :=
    SemidirectProduct.ext (show y.left = 1 from hyl) ((mem_translations _ _).1 hn).1
  exact mem_zpowers_iff.mpr ⟨n, ((mul_inv_eq_one.mp hy)).symm⟩

private def multiplesOfThree : Subgroup KleinBottle :=
  translations 3 ⊔ (inr : Multiplicative ℤ →* KleinBottle).range

private theorem mem_multiplesOfThree (x : KleinBottle) :
    x ∈ multiplesOfThree ↔ (3 : ℤ) ∣ x.left.toAdd := by
  rw [multiplesOfThree, mem_sup_of_normal_left]
  constructor
  · rintro ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩
    simpa using ((mem_translations _ _).1 ha).2
  · intro hx
    exact ⟨tr x.left, (mem_translations _ _).2 ⟨right_inl _, by simpa using hx⟩,
      inr x.right, ⟨_, rfl⟩, inl_left_mul_inr_right _⟩

private theorem sameCoset_iff_left_mod_three (x y : KleinBottle) :
    (x : KleinBottle ⧸ multiplesOfThree) = y ↔ (x.left.toAdd : ZMod 3) = y.left.toAdd := by
  let z := x⁻¹ * y
  have h : y.left.toAdd = x.left.toAdd + (inversionAction x.right z.left).toAdd := by
    have hz : x * z = y := by simp [z]
    rw [← hz, mul_left]
    rfl
  rw [QuotientGroup.eq, mem_multiplesOfThree, ZMod.intCast_eq_intCast_iff_dvd_sub]
  change (3 : ℤ) ∣ z.left.toAdd ↔ 3 ∣ y.left.toAdd - x.left.toAdd
  rw [h, add_sub_cancel_left]
  rcases inversionAction_eq x.right z.left with h' | h'
  · rw [h']
  · rw [h']
    change (3 : ℤ) ∣ z.left.toAdd ↔ 3 ∣ -z.left.toAdd
    simp

private theorem multiplesOfThree_index : multiplesOfThree.index = 3 := by
  let f : KleinBottle ⧸ multiplesOfThree → ZMod 3 :=
    Quotient.lift (fun x : KleinBottle ↦ (x.left.toAdd : ZMod 3))
      (fun x y h ↦ (sameCoset_iff_left_mod_three x y).1 (Quotient.sound h))
  have hfi : Function.Injective f := fun a b ↦
    QuotientGroup.induction_on a (fun x ↦ QuotientGroup.induction_on b (fun y ↦
      (sameCoset_iff_left_mod_three x y).2))
  have hfs : Function.Surjective f := by
    intro a
    refine ⟨QuotientGroup.mk (tr (Multiplicative.ofAdd (a.val : ℤ))), ?_⟩
    change ((a.val : ℤ) : ZMod 3) = a
    simp
  rw [index_eq_card, Nat.card_congr (Equiv.ofBijective f ⟨hfi, hfs⟩), Nat.card_zmod]

private theorem multiplesOfThree_not_normal : ¬ multiplesOfThree.Normal := by
  let a := tr (Multiplicative.ofAdd 1)
  let b : KleinBottle := inr (Multiplicative.ofAdd 1)
  intro h
  have hb : b ∈ multiplesOfThree := (mem_multiplesOfThree b).2 (by simp [b])
  have hc := (mem_multiplesOfThree _).1 (h.conj_mem b hb a)
  change (3 : ℤ) ∣ (2 : ℤ) at hc
  norm_num at hc

end MathlibExt.GroupTheory.InvolutionFreeQuotientKourovka18Problem94Wanted

namespace MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted

/-- A normal system of `G` (Kurosh and Chernikov): a set of subgroups that is a chain under
inclusion, contains the join and the meet of each of its subsets (so it contains `⊥ = sSup ∅` and
`⊤ = sInf ∅`), and in which the lower member `A` of every jump `A < B` (no member strictly between)
is normal in `B`. -/
def IsNormalSystem {G : Type} [Group G] (S : Set (Subgroup G)) : Prop :=
  IsChain (· ≤ ·) S ∧ (∀ T ⊆ S, sSup T ∈ S ∧ sInf T ∈ S) ∧
    ∀ A ∈ S, ∀ B ∈ S, A < B → (∀ C ∈ S, ¬ (A < C ∧ C < B)) → (A.subgroupOf B).Normal

/-- `G` is an `N⁰`-group: every cyclic subgroup is a member of some normal system of `G`. -/
def IsNZeroGroup (G : Type) [Group G] : Prop :=
  ∀ g : G, ∃ S : Set (Subgroup G), IsNormalSystem S ∧ Subgroup.zpowers g ∈ S

/-- `G` is an `Ñ`-group: every subgroup is a member of some normal system of `G`. -/
def IsNTildeGroup (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, ∃ S : Set (Subgroup G), IsNormalSystem S ∧ H ∈ S

/-- Kourovka 1.38 (Sh. S. Kemkhadze): every `N⁰`-group is an `Ñ`-group. -/
def nZeroGroupIsNTildeGroup : Prop :=
  ∀ (G : Type) [Group G], IsNZeroGroup G → IsNTildeGroup G

open Subgroup

/-- **Normal systems from descending sequences.** A descending sequence of subgroups starting
at the whole group and normal at each successor step, together with its intersection and the
trivial subgroup, is a normal system. -/
theorem IsNormalSystem.of_antitone {G : Type} [Group G] (K : ℕ → Subgroup G)
    (hK : Antitone K) (hzero : K 0 = ⊤)
    (hstep : ∀ i, ((K (i + 1)).subgroupOf (K i)).Normal) :
    IsNormalSystem (insert ⊥ (insert (⨅ i, K i) (Set.range K))) := by
  classical
  let L := ⨅ i, K i
  let S := insert (⊥ : Subgroup G) (insert L (Set.range K))
  change IsChain (· ≤ ·) S ∧ _
  have hL : ∀ i, L ≤ K i := iInf_le K
  have htop : (⊤ : Subgroup G) ∈ S := by
    rw [← hzero]
    exact Or.inr (Or.inr ⟨0, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · have hrange : IsChain (· ≤ ·) (Set.range K) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact (le_total i j).elim (fun h ↦ Or.inr (hK h)) (fun h ↦ Or.inl (hK h))
    have hmid := hrange.insert (a := L) (by rintro _ ⟨i, rfl⟩ _; exact Or.inl (hL i))
    exact hmid.insert (by intro B hB hne; exact Or.inl bot_le)
  · intro T hT
    let I : Set ℕ := K ⁻¹' T
    have hcases (B : Subgroup G) (hB : B ∈ T) : B = ⊥ ∨ B = L ∨ ∃ i ∈ I, K i = B := by
      rcases hT hB with h | h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i, show K i ∈ T by rw [hi]; exact hB, hi⟩)
    refine ⟨?_, ?_⟩
    · by_cases hI : I.Nonempty
      · have hm : sInf I ∈ I := csInf_mem hI
        have hmax : IsGreatest T (K (sInf I)) := by
          refine ⟨hm, ?_⟩
          intro B hB
          rcases hcases B hB with rfl | rfl | ⟨i, hi, rfl⟩
          · exact bot_le
          · exact hL _
          · exact hK (csInf_le (OrderBot.bddBelow I) hi)
        rw [isLUB_iff_sSup_eq.mp hmax.isLUB]
        exact hT hm
      · by_cases hLT : L ∈ T
        · have hmax : IsGreatest T L := ⟨hLT, fun B hB ↦ by
            rcases hcases B hB with rfl | rfl | ⟨i, hi, _⟩
            · exact bot_le
            · exact le_rfl
            · exact (hI ⟨i, hi⟩).elim⟩
          rw [isLUB_iff_sSup_eq.mp hmax.isLUB]
          exact Or.inr (Or.inl rfl)
        · have hsup : sSup T ≤ ⊥ := sSup_le fun B hB ↦ by
            rcases hcases B hB with rfl | rfl | ⟨i, hi, _⟩
            · exact le_rfl
            · exact (hLT hB).elim
            · exact (hI ⟨i, hi⟩).elim
          rw [bot_unique hsup]
          exact Or.inl rfl
    · by_cases hbot : (⊥ : Subgroup G) ∈ T
      · rw [bot_unique (sInf_le hbot)]
        exact Or.inl rfl
      have hLinf : L ≤ sInf T := le_sInf fun B hB ↦ by
        rcases hcases B hB with rfl | rfl | ⟨i, _, rfl⟩
        · exact (hbot hB).elim
        · exact le_rfl
        · exact hL i
      by_cases hLT : L ∈ T
      · rw [le_antisymm (sInf_le hLT) hLinf]
        exact Or.inr (Or.inl rfl)
      by_cases hTne : T.Nonempty
      · have hI : I.Nonempty := by
          obtain ⟨B, hB⟩ := hTne
          rcases hcases B hB with rfl | rfl | ⟨i, hi, _⟩
          · exact (hbot hB).elim
          · exact (hLT hB).elim
          · exact ⟨i, hi⟩
        by_cases hb : BddAbove I
        · obtain ⟨b, hb⟩ := hb
          have hf : I.Finite := (Set.finite_Iio (b + 1)).subset fun i hi ↦ Nat.lt_succ_of_le (hb hi)
          obtain ⟨m, hm⟩ := hf.exists_maximal hI
          have hmin : IsLeast T (K m) := by
            refine ⟨hm.1, ?_⟩
            intro B hB
            rcases hcases B hB with rfl | rfl | ⟨i, hi, rfl⟩
            · exact (hbot hB).elim
            · exact (hLT hB).elim
            · exact hK (by
                rcases le_total i m with h | h
                · exact h
                · exact hm.2 hi h)
          rw [isGLB_iff_sInf_eq.mp hmin.isGLB]
          exact hT hm.1
        · have hInf : sInf T ≤ L := le_iInf fun i ↦ by
            have hj : ∃ j ∈ I, i ≤ j := by
              by_contra! hj
              exact hb ⟨i, fun j hj' ↦ (hj j hj').le⟩
            obtain ⟨j, hj, hij⟩ := hj
            exact (sInf_le (show K j ∈ T from hj)).trans (hK hij)
          rw [le_antisymm hInf hLinf]
          exact Or.inr (Or.inl rfl)
      · rw [Set.not_nonempty_iff_eq_empty.mp hTne, sInf_empty]
        exact htop
  · intro A hA B hB hab hjump
    rcases hA with rfl | hA
    · infer_instance
    have hAB : A ≤ B := hab.le
    rcases hB with rfl | rfl | ⟨i, rfl⟩
    · exact (not_lt_of_ge bot_le hab).elim
    · rcases hA with rfl | ⟨i, rfl⟩
      · exact (lt_irrefl _ hab).elim
      · exact (not_lt_of_ge (hL i) hab).elim
    have hex : ∃ n, K n < K i := by
      rcases hA with rfl | ⟨j, rfl⟩
      · by_contra! h
        apply hab.not_ge
        exact le_iInf fun j ↦ (le_total i j).elim
          (fun hij ↦ by
            by_contra hle
            exact h j (lt_of_le_not_ge (hK hij) hle))
          (fun hj ↦ hK hj)
      · exact ⟨j, hab⟩
    have hn : K (Nat.find hex) < K i := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro he
      rw [he, hzero] at hn
      exact not_lt_of_ge le_top hn
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hj] at hn
    have hij : i ≤ j := by
      by_contra! h
      exact hn.not_ge (hK (show j + 1 ≤ i by omega))
    have heq : K j = K i := by
      refine le_antisymm (hK hij) ?_
      by_contra h
      have hmin := Nat.find_min' hex (lt_of_le_not_ge (hK hij) h)
      omega
    have hlow : A ≤ K (j + 1) := by
      rcases hA with rfl | ⟨k, rfl⟩
      · exact hL _
      · apply hK
        have hk := Nat.find_min' hex hab
        omega
    have hAe : A = K (j + 1) := by
      by_contra hne
      exact hjump _ (Or.inr (Or.inr ⟨j + 1, rfl⟩)) ⟨lt_of_le_of_ne hlow hne, hn⟩
    rw [hAe, ← heq]
    exact hstep j

/-- **Maximal subgroups of an `Ñ`-group are normal.** A maximal proper subgroup in a normal
system must have a normal jump to the whole group. -/
theorem IsNTildeGroup.normal_of_isCoatom {G : Type} [Group G] (hG : IsNTildeGroup G)
    {M : Subgroup G} (hM : IsCoatom M) : M.Normal := by
  obtain ⟨S, hS, hMS⟩ := hG M
  have htop : (⊤ : Subgroup G) ∈ S := by
    simpa using (hS.2.1 ∅ (Set.empty_subset S)).2
  have hN := hS.2.2 M hMS ⊤ htop hM.1.lt_top (by
    intro B _ h
    exact h.2.ne (hM.2 B h.1))
  exact (normalizer_eq_top_iff).1 (top_unique ((normal_subgroupOf_iff_le_normalizer le_top).1 hN))

private theorem kleinBottle_isNZeroGroup :
    IsNZeroGroup InvolutionFreeQuotientKourovka18Problem94Wanted.KleinBottle := by
  open InvolutionFreeQuotientKourovka18Problem94Wanted in
  intro g
  by_cases hg : g.right = 1
  · let C := zpowers g
    have hC : C.Normal := by
      change (zpowers g).Normal
      rw [zpowers_eq_translations g hg]
      infer_instance
    let K : ℕ → Subgroup KleinBottle
      | 0 => ⊤
      | _ + 1 => C
    have hK : Antitone K := by
      apply antitone_nat_of_succ_le
      intro i
      cases i with
      | zero => exact le_top
      | succ i => exact le_rfl
    have hi : (⨅ i, K i) = C := by
      refine le_antisymm (iInf_le K 1) (le_iInf fun i ↦ ?_)
      cases i with
      | zero => exact le_top
      | succ i => exact le_rfl
    refine ⟨_, .of_antitone K hK rfl (fun i ↦ ?_), ?_⟩
    · cases i <;> exact normal_subgroupOf
    · change C ∈ _
      rw [← hi]
      exact Or.inr (Or.inl rfl)
  · let K : ℕ → Subgroup KleinBottle
      | 0 => ⊤
      | i + 1 => cyclicTower g i
    have hK : Antitone K := by
      apply antitone_nat_of_succ_le
      intro i
      cases i with
      | zero => exact le_top
      | succ i => exact cyclicTower_antitone g (Nat.le_succ i)
    have hi : (⨅ i, K i) = zpowers g := by
      rw [← iInf_cyclicTower g hg]
      refine le_antisymm (le_iInf fun i ↦ iInf_le K (i + 1)) (le_iInf fun i ↦ ?_)
      cases i with
      | zero => exact le_top
      | succ i => exact iInf_le _ i
    refine ⟨_, .of_antitone K hK rfl (fun i ↦ ?_), ?_⟩
    · cases i with
      | zero =>
        let hN := cyclicTower_zero_normal g
        exact normal_subgroupOf
      | succ i => exact cyclicTower_step g i
    · rw [← hi]
      exact Or.inr (Or.inl rfl)

/--
**Not every `N⁰`-group is an `Ñ`-group (Kourovka 1.38).** There is a group in which every cyclic
subgroup belongs to some normal system but not every subgroup does. The negative answer of
Yu. I. Merzlyakov (1973) is recorded under Sh. S. Kemkhadze's Problem 1.38 in the Archive of Solved
Problems, https://arxiv.org/html/1401.0300v49#p1402. Here the counterexample is the Klein bottle
group. For the `Ñ`-group convention, see Kargapolov and Merzljakov,
*Fundamentals of the Theory of Groups*, §22.1 (the Notebook's reference for `Ñ` in Problem 8.15).
-/
theorem nZeroGroupIsNTildeGroup_refuted : ¬ nZeroGroupIsNTildeGroup := by
  open InvolutionFreeQuotientKourovka18Problem94Wanted in
  intro h
  exact multiplesOfThree_not_normal ((h KleinBottle kleinBottle_isNZeroGroup).normal_of_isCoatom
    (isCoatom_of_index_prime (multiplesOfThree_index ▸ Nat.prime_three)))

end MathlibExt.GroupTheory.NZeroGroupNTildeGroupKourovka1Problem38Wanted
