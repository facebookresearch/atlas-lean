/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-!
# Local embeddability of one-relator groups (Kourovka Notebook Problem 3.15)

For Problem 3.15(a), the one-relator group $\mathrm{BS}(2,3)$ is not locally embeddable into
finite groups. An action on $\mathbb{Z}^2$ distinguishes two words that must agree under any
product-preserving map of a specified finite subset into a finite group.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue, Archive of Solved Problems, Problem 3.15(a) (M. I. Kargapolov),
  https://arxiv.org/html/1401.0300v49#p1508. It records Yu. I. Merzlyakov's (1969)
  finite-submodel obstruction for $\mathrm{BS}(2,3)$; here the words are separated by permutations.
* A. I. Budkin and V. A. Gorbunov, *Quasivarieties of algebraic systems*, Algebra and Logic **14**
  (1975), no. 2, 73–84, https://doi.org/10.1007/BF01668420, cited by the Archive for the negative
  answers to Problem 3.15.
* Gilbert Baumslag and Donald Solitar, *Some two-generator one-relator non-Hopfian groups*,
  Bulletin of the American Mathematical Society **68** (1962), no. 3, 199–201,
  https://doi.org/10.1090/S0002-9904-1962-10745-9, the source for the group in Merzlyakov's
  example. The formal proof does not need its non-Hopfian property.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted

/-- `G` is `U`-embeddable in the class of finite groups (locally embeddable into finite groups):
every finite subset `M` of `G` admits a map into a finite group that is injective on `M` and
preserves every product `x y` with `x, y, x y ∈ M`. -/
def IsLocallyEmbeddableIntoFinite (G : Type) [Group G] : Prop :=
  ∀ M : Finset G, ∃ (A : Type) (_ : Group A) (_ : Finite A) (f : G → A),
    Set.InjOn f (M : Set G) ∧ ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M → f (x * y) = f x * f y

/-- Kourovka 3.15(a) (M. I. Kargapolov): every group with one defining relation is
`U`-embeddable in the class of finite groups. -/
def oneRelatorGroupsLocallyEmbeddable : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)), IsLocallyEmbeddableIntoFinite (PresentedGroup {r})

open scoped Pointwise

/-- **Local embeddings reflect the partial multiplication table.** A group is locally embeddable
into finite groups iff every finite subset admits an injection into a finite group that preserves
and reflects each equation $xy=z$ among elements of the subset. -/
theorem isLocallyEmbeddableIntoFinite_iff_mul_eq {G : Type} [Group G] :
    IsLocallyEmbeddableIntoFinite G ↔
      ∀ M : Finset G, ∃ (A : Type) (_ : Group A) (_ : Finite A) (f : G → A),
        Set.InjOn f (M : Set G) ∧
          ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, f x * f y = f z ↔ x * y = z := by
  classical
  constructor
  · intro h M
    let N := M ∪ M * M
    have hMN : M ⊆ N := Finset.subset_union_left
    obtain ⟨A, _, _, f, hi, hm⟩ := h N
    refine ⟨A, inferInstance, inferInstance, f, hi.mono hMN, ?_⟩
    intro x hx y hy z hz
    have hxy : x * y ∈ N := Finset.mem_union_right _ (Finset.mul_mem_mul hx hy)
    rw [← hm x (hMN hx) y (hMN hy) hxy]
    exact ⟨fun he ↦ hi hxy (hMN hz) he, congrArg f⟩
  · intro h M
    obtain ⟨A, _, _, f, hi, hm⟩ := h M
    exact ⟨A, inferInstance, inferInstance, f, hi, fun x hx y hy hxy ↦
      ((hm x hx y hy (x * y) hxy).2 rfl).symm⟩

/- **Stable-letter permutation for $\mathrm{BS}(2,3)$.** Reindex the orbits of translation
by two on $\mathbb{Z}^2$ as the orbits of translation by three. The first coordinate's quotient
is unchanged and the residue and second coordinate encode the orbit. -/
private def stable23 : Equiv.Perm (ℤ × ℤ) where
  toFun p := (3 * (p.1 / 2) + (2 * p.2 + p.1 % 2) % 3, (2 * p.2 + p.1 % 2) / 3)
  invFun p := (2 * (p.1 / 3) + (3 * p.2 + p.1 % 3) % 2, (3 * p.2 + p.1 % 3) / 2)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> dsimp <;> omega

/- **Action of the stable letter.** The remainder modulo two and the second coordinate encode
an orbit index, which is decoded by division by three. -/
private theorem stable23_apply (x y : ℤ) :
    stable23 (x, y) = (3 * (x / 2) + (2 * y + x % 2) % 3, (2 * y + x % 2) / 3) := rfl

/- **Action of the inverse stable letter.** The remainder modulo three and the second coordinate
encode an orbit index, which is decoded by division by two. -/
private theorem stable23_symm_apply (x y : ℤ) :
    stable23.symm (x, y) = (2 * (x / 3) + (3 * y + x % 3) % 2, (3 * y + x % 3) / 2) := rfl

private abbrev relator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 ^ 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1 ^ 3)⁻¹

private abbrev BS23Presentation := PresentedGroup ({relator} : Set (FreeGroup (Fin 2)))

/-- **The Baumslag–Solitar group $\mathrm{BS}(2,3)$.** This is the presented group
$\langle a,b \mid a b^2 a^{-1} = b^3\rangle$. -/
@[no_expose] def BS23 : Type := BS23Presentation

@[no_expose] instance : Group BS23 := inferInstanceAs (Group BS23Presentation)

private abbrev shift : Equiv.Perm (ℤ × ℤ) :=
  Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)

private theorem stable_mul_shift_sq : stable23 * shift ^ 2 = shift ^ 3 * stable23 := by
  apply Equiv.ext
  rintro ⟨x, y⟩
  change stable23 (x + 1 + 1, y) =
    ((stable23 (x, y)).1 + 1 + 1 + 1, (stable23 (x, y)).2)
  rw [stable23_apply, stable23_apply]
  apply Prod.ext <;> dsimp <;> omega

private theorem bs23_relation : (PresentedGroup.of 0 : BS23Presentation) * PresentedGroup.of 1 ^ 2 =
    PresentedGroup.of 1 ^ 3 * PresentedGroup.of 0 := by
  apply eq_mul_of_mul_inv_eq
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (x := FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ^ 2 * (FreeGroup.of 0)⁻¹)
    (y := FreeGroup.of 1 ^ 3) (Set.mem_singleton relator)
  simpa only [map_mul, map_inv, map_pow, PresentedGroup.of] using h

private theorem bs23_conj_not_commute :
    ¬ Commute
      ((PresentedGroup.of 0 : BS23Presentation) * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹)
      (PresentedGroup.of 1) := by
  let gen : Fin 2 → Equiv.Perm (ℤ × ℤ) := fun i ↦ if i = 0 then stable23 else shift
  let rep : BS23Presentation →* Equiv.Perm (ℤ × ℤ) := PresentedGroup.toGroup (f := gen) (by
    rintro _ rfl
    simp only [relator, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
    simp [gen, stable_mul_shift_sq])
  have ha : rep (PresentedGroup.of 0) = stable23 := by
    simp [rep, gen, PresentedGroup.toGroup.of]
  have hb : rep (PresentedGroup.of 1) = shift := by
    simp [rep, gen, PresentedGroup.toGroup.of]
  intro h
  have he := congrArg (fun g : BS23Presentation ↦ rep g (0, 0)) h.eq
  simp only [map_mul, map_inv, ha, hb, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at he
  norm_num [shift, Equiv.prodCongr_apply, Equiv.coe_addRight, stable23_symm_apply,
    stable23_apply] at he

-- In a finite group the common order of the conjugate powers is already the order of b.
private theorem finite_conj_commute {A : Type} [Group A] [Finite A] {a b : A}
    (h : a * b ^ 2 = b ^ 3 * a) : Commute (a * b * a⁻¹) b := by
  have hconj : MulAut.conj a (b ^ 2) = b ^ 3 := by
    rw [MulAut.conj_apply, h, mul_inv_cancel_right]
  let d := orderOf (b ^ 2)
  have hd : 0 < d := orderOf_pos _
  have h₂ : (b ^ 2) ^ d = 1 := pow_orderOf_eq_one _
  have h₃ : (b ^ 3) ^ d = 1 := by
    rw [← hconj, ← map_pow, h₂, map_one]
  have h₂' : (b ^ d) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h₂]
  have h₃' : (b ^ d) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h₃]
  have hbd : b ^ d = 1 := by simpa only [pow_succ _ 2, h₂', one_mul] using h₃'
  have hodd : d % 2 = 1 := by
    by_contra hn
    have he : 2 * (d / 2) = d := by omega
    have hp : (b ^ 2) ^ (d / 2) = 1 := by rw [← pow_mul, he, hbd]
    have hle : d ≤ d / 2 := orderOf_le_of_pow_eq_one (by omega) hp
    omega
  have hb : b = (b ^ 2) ^ (d / 2 + 1) := by
    rw [← pow_mul, show 2 * (d / 2 + 1) = d + 1 by omega, pow_succ, hbd, one_mul]
  have hc : a * b * a⁻¹ = (b ^ 3) ^ (d / 2 + 1) := by
    calc
      a * b * a⁻¹ = MulAut.conj a b := rfl
      _ = MulAut.conj a ((b ^ 2) ^ (d / 2 + 1)) := congrArg (MulAut.conj a) hb
      _ = (b ^ 3) ^ (d / 2 + 1) := by rw [map_pow, hconj]
  rw [hc]
  exact ((Commute.refl b).pow_left 3).pow_left _

/-- **The Baumslag–Solitar group $\mathrm{BS}(2,3)$ is not LEF.** Some finite subset of this group
admits no injective map into a finite group that preserves its products. -/
theorem bs23_not_locally_embeddable : ¬ IsLocallyEmbeddableIntoFinite BS23 := by
  change ¬ IsLocallyEmbeddableIntoFinite BS23Presentation
  classical
  intro h
  let a : BS23Presentation := PresentedGroup.of 0
  let b : BS23Presentation := PresentedGroup.of 1
  let c := a * b * a⁻¹
  -- Include the factors and products needed for the relator and the two separated words.
  let M : Finset BS23Presentation := {1, a, a⁻¹, b, b ^ 2, b ^ 3, a * b ^ 2, b ^ 3 * a,
    a * b, c, c * b, b * c}
  obtain ⟨A, _, _, f, hinj, htable⟩ := isLocallyEmbeddableIntoFinite_iff_mul_eq.mp h M
  have hmul (x : BS23Presentation) (hx : x ∈ M) (y : BS23Presentation) (hy : y ∈ M)
      (hxy : x * y ∈ M) : f (x * y) = f x * f y := ((htable x hx y hy (x * y) hxy).2 rfl).symm
  have h1 : f 1 = 1 := by
    have he := hmul 1 (by simp [M]) 1 (by simp [M]) (by simp [M])
    exact mul_left_cancel (by simpa only [mul_one, one_mul] using he.symm)
  have hi : f a⁻¹ = (f a)⁻¹ := by
    have he := hmul a (by simp [M]) a⁻¹ (by simp [M]) (by simp [M])
    rw [mul_inv_cancel, h1] at he
    exact eq_inv_of_mul_eq_one_right he.symm
  have h2 : f (b ^ 2) = f b ^ 2 := by
    simpa only [pow_two] using
      (hmul b (by simp [M]) b (by simp [M]) (by simp [M, ← pow_two]))
  have h3 : f (b ^ 3) = f b ^ 3 := by
    rw [pow_succ _ 2, hmul _ (by simp [M]) _ (by simp [M]) (by simp [M, ← pow_succ]),
      h2, ← pow_succ]
  have hrel : f a * f b ^ 2 = f b ^ 3 * f a := by
    calc
      f a * f b ^ 2 = f (a * b ^ 2) := by rw [← h2, hmul _ (by simp [M]) _ (by simp [M])
        (by simp [M])]
      _ = f (b ^ 3 * a) := congrArg f bs23_relation
      _ = f b ^ 3 * f a := by rw [hmul _ (by simp [M]) _ (by simp [M]) (by simp [M]), h3]
  have hc : f c = f a * f b * (f a)⁻¹ := by
    dsimp only [c]
    rw [hmul _ (by simp [M]) _ (by simp [M]) (by simp [M, c]),
      hmul _ (by simp [M]) _ (by simp [M]) (by simp [M]), hi]
  have hcb := hmul c (by simp [M]) b (by simp [M]) (by simp [M])
  have hbc := hmul b (by simp [M]) c (by simp [M]) (by simp [M])
  apply bs23_conj_not_commute
  apply hinj (x₁ := c * b) (x₂ := b * c) (by simp [M]) (by simp [M])
  rw [hcb, hbc, hc]
  exact (finite_conj_commute hrel).eq

/--
**One-relator groups need not be locally embeddable into finite groups (Kourovka 3.15(a)).**
The one-relator group $\langle a,b \mid a b^2 a^{-1} = b^3\rangle$ is not locally embeddable
into finite groups. Source: E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in
Group Theory: The Kourovka Notebook*, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 3.15 (M. I. Kargapolov), https://arxiv.org/abs/1401.0300v49. The Archive cites
A. I. Budkin and V. A. Gorbunov, Algebra and Logic 14 (1975), 73-84, and records Yu. I. Merzlyakov's
example using this group (1969).
-/
public theorem oneRelatorGroupsLocallyEmbeddable_refuted :
    ¬ oneRelatorGroupsLocallyEmbeddable := by
  intro h
  exact bs23_not_locally_embeddable (h 2 relator)

end MathlibExt.GroupTheory.OneRelatorLocallyEmbeddableFiniteKourovka3Problem15Wanted
