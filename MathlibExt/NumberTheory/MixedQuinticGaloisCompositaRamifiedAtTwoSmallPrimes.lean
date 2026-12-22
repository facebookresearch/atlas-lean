/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Recovery of the two normal factors in mixed quintic composita
-/

namespace MixedQuintics
open Function
private abbrev S :=
  Equiv.Perm (Fin 5)

private abbrev A :=
  alternatingGroup (Fin 5)

private lemma cs : Nat.card S = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide

private lemma ca : Nat.card A = 60 := by
  have h : 2 * Nat.card A = Nat.card S := two_mul_nat_card_alternatingGroup; rw [cs] at h
  omega

private lemma lower (H : Subgroup S) [H.Normal] (ne : H ≠ ⊥) : 60 ≤ Nat.card H := by
  have i : A ≤ H :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simp) (H.nontrivial_iff_ne_bot.mpr ne)
  rw [← ca]
  exact
    Nat.card_le_card_of_injective (Subgroup.inclusion i) (Subgroup.inclusion_injective i)

private lemma smallRange {G : Type*} [Group G] (f : S →* G) (ne : ¬Injective f) :
    Nat.card f.range ≤ 2 := by
  have l := lower f.ker (fun h => ne (f.ker_eq_bot_iff.mp h))
  have p := Subgroup.card_ker_mul_card_range f; rw [cs] at p; by_contra! bad
  have h := Nat.mul_le_mul l (show 3 ≤ Nat.card f.range by omega); omega

private lemma noSur (f : S →* A) : ¬Surjective f := by
  intro h
  have ni : ¬Injective f := by
    intro i; have := Nat.card_le_card_of_injective f i
    rw [cs, ca] at this; omega
  have le := smallRange f ni
  rw [MonoidHom.range_eq_top.mpr h, Subgroup.card_top, ca] at le; omega

private lemma lift {G X Y : Type*} [Group G] [Group X] [Group Y] (f : G →* X) (g : G →* Y)
    (s : Surjective f) (le : f.ker ≤ g.ker) : ∃ h : X →* Y, h.comp f = g := by
  let φ := f.liftOfSurjective s ⟨g, le⟩; exact ⟨φ, MonoidHom.liftOfRightInverse_comp ..⟩

private lemma independent {G : Type*} [Group G] (a : G →* A) (s : G →* S)
    (ha : Surjective a) (hs : Surjective s) : Surjective (a.prod s) := by
  let H := s.ker.map a; let normH : H.Normal := (inferInstance : s.ker.Normal).map a ha
  have all : H = ⊤ := by
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (N := H) (by simp) with h | h
    · obtain ⟨f, eq⟩ := lift s a hs ((s.ker.map_eq_bot_iff).mp h)
      exact
        False.elim
          (noSur f
            (fun x => by obtain ⟨y, rfl⟩ := ha x; exact ⟨s y, DFunLike.congr_fun eq y⟩))
    · exact h
  rintro ⟨x, y⟩; obtain ⟨v, hv⟩ := hs y
  have mem : x * (a v)⁻¹ ∈ H := all.symm ▸ Subgroup.mem_top _; obtain ⟨u, hu, eq⟩ := mem
  refine ⟨u * v, Prod.ext ?_ ?_⟩
  · change a (u * v) = x; rw [map_mul, eq, inv_mul_cancel_right]
  · change s (u * v) = y; rw [map_mul, s.mem_ker.mp hu, one_mul, hv]

private abbrev leftHom :=
  MonoidHom.inl A S

private abbrev rightHom :=
  MonoidHom.inr A S

private lemma factor {G : Type*} [Group G] (f : A × S →* G) (x : A) (y : S) :
    f (x, y) = f (x, 1) * f (1, y) := by rw [← map_mul]; simp

private lemma rightNormal {G : Type*} [Group G] (f : A × S →* G) (sur : Surjective f) :
    (f.comp rightHom).range.Normal := by
  rw [MonoidHom.range_comp]
  have e : rightHom.range = (MonoidHom.fst A S).ker := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro h; exact ⟨z.2, Prod.ext (show 1 = z.1 from h.symm) rfl⟩
  rw [e]; exact (inferInstance : (MonoidHom.fst A S).ker.Normal).map f sur

private lemma firstKernel (f : A × S →* A) (sur : Surjective f) :
    f.ker = (MonoidHom.fst A S).ker := by
  let g := f.comp rightHom; let gNorm : g.range.Normal := rightNormal f sur
  have tr : g.range = ⊥ :=
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (N := g.range)
          (by simp)).resolve_right
      (fun eq => noSur g (MonoidHom.range_eq_top.mp eq))
  have one (y : S) : f (1, y) = 1 := by
    have m : g y ∈ g.range := ⟨y, rfl⟩; rw [tr] at m
    exact m
  have right (x : A) (y : S) : f (x, y) = f (x, 1) := by rw [factor, one, mul_one]
  have onto : Surjective (f.comp leftHom) := by
    intro x; obtain ⟨⟨u, v⟩, rfl⟩ := sur x
    exact ⟨u, (right u v).symm⟩
  have inj := (Finite.injective_iff_surjective).mpr onto; ext ⟨x, y⟩
  change f (x, y) = 1 ↔ x = 1; rw [right]
  exact
    ⟨fun h => inj (h.trans (map_one (f.comp leftHom)).symm), fun h => by
      subst x
      exact map_one f⟩

private lemma secondKernel (f : A × S →* S) (sur : Surjective f) :
    f.ker = (MonoidHom.snd A S).ker := by
  let g := f.comp rightHom; let gNorm : g.range.Normal := rightNormal f sur
  have inj : Injective g := by
    by_contra ni; have sz := smallRange g ni
    have tr : g.range = ⊥ := by by_contra ne; have := lower g.range ne; omega
    have one (y : S) : f (1, y) = 1 := by
      have m : g y ∈ g.range := ⟨y, rfl⟩
      rw [tr] at m; exact m
    have onto : Surjective (f.comp leftHom) := by
      intro x; obtain ⟨⟨u, v⟩, rfl⟩ := sur x
      exact ⟨u, by change f (u, 1) = f (u, v); rw [factor f u v, one, mul_one]⟩
    have h := Nat.card_le_card_of_surjective _ onto; rw [cs, ca] at h; omega
  have onto := Finite.surjective_of_injective inj
  have center (x : A) : f (x, 1) = 1 := by
    apply (by decide +kernel : ∀ z : S, (∀ t : S, z * t = t * z) → z = 1); intro t
    obtain ⟨y, rfl⟩ := onto t; change f (x, 1) * f (1, y) = f (1, y) * f (x, 1)
    rw [← map_mul, ← map_mul]; simp
  ext ⟨x, y⟩; change f (x, y) = 1 ↔ y = 1; rw [factor, center, one_mul]
  exact ⟨fun h => inj (h.trans (map_one g).symm), fun h => by subst y; exact map_one f⟩

private lemma recover {Γ : Type*} [Group Γ] (a b : Γ →* A) (s t : Γ →* S)
    (ha : Surjective a) (hb : Surjective b) (hs : Surjective s) (ht : Surjective t)
    (eq : a.ker ⊓ s.ker = b.ker ⊓ t.ker) : a.ker = b.ker ∧ s.ker = t.ker := by
  let u := a.prod s; have onto : Surjective u := independent a s ha hs
  have k : u.ker = b.ker ⊓ t.ker := (a.ker_prod s).trans eq
  obtain ⟨l, le⟩ := lift u b onto (k ▸ inf_le_left)
  obtain ⟨r, re⟩ := lift u t onto (k ▸ inf_le_right)
  have sl : Surjective l := by
    intro x; obtain ⟨v, rfl⟩ := hb x
    exact ⟨u v, DFunLike.congr_fun le _⟩
  have sr : Surjective r := by
    intro x; obtain ⟨v, rfl⟩ := ht x
    exact ⟨u v, DFunLike.congr_fun re _⟩
  constructor
  · ext v; change a v = 1 ↔ b v = 1; rw [← le]
    exact (SetLike.ext_iff.mp (firstKernel l sl) (u v)).symm
  · ext v; change s v = 1 ↔ t v = 1; rw [← re]
    exact (SetLike.ext_iff.mp (secondKernel r sr) (u v)).symm

private lemma pairs {Γ X Y : Type*} [Group Γ] (a : X → Γ →* A) (s : Y → Γ →* S)
    (ha : ∀ i, Surjective (a i)) (hs : ∀ j, Surjective (s j))
    (da : Injective fun i => (a i).ker) (ds : Injective fun j => (s j).ker) :
    Injective (fun z : X × Y => (a z.1).ker ⊓ (s z.2).ker) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ eq
  obtain ⟨h, g⟩ := recover _ _ _ _ (ha i) (ha k) (hs j) (hs l) eq
  exact Prod.ext (da h) (ds g)

/-- **Mixed quintic composita at two small primes.**
Take a quintic normal closure with alternating group and another with
symmetric group, requiring the same two ramified finite primes for both.
Use the quintic census at the pairs $(2,3),(2,5),(3,5)$: respectively
there are $(0,5),(5,38),(6,22)$ choices of the two types. Count each
normal closure once. In a common algebraic closure the kernels of the
surjective restriction maps encode normal fields, intersection of kernels
encodes compositum, and the image gives the Galois group.

The joint map is surjective onto the direct product, of order 7200. Every
surjection from that product onto either of the named groups has precisely
the kernel of the corresponding projection. Hence the two normal fields
are recovered uniquely from their compositum. The three counts are
$0,190,132$, giving 322 in all. This does not count pairs whose two
ramification supports differ but have a small union.

Source: J. W. Jones and D. P. Roberts, [A database of number fields](https://arxiv.org/pdf/1404.0266#page=13),
§6, Table 6.1 and the single-prime bounds, pp. 13–14. The quintic census
is the input; the product groups, recovery and counts are derived here. -/
public theorem mixed_quintic_galois_composita_ramified_at_two_small_primes :
    let A := alternatingGroup (Fin 5)
    let S := Equiv.Perm (Fin 5)
    Nat.card (A × S) = 7200 ∧
      (∀ f : A × S →* A, Surjective f → f.ker = (MonoidHom.fst A S).ker) ∧
        (∀ f : A × S →* S, Surjective f → f.ker = (MonoidHom.snd A S).ker) ∧
          ∀ (Γ : Type*) [Group Γ],
            (∀ (a : Γ →* A) (s : Γ →* S),
                Surjective a → Surjective s → Surjective (a.prod s)) ∧
              ∀ (X Y : Fin 3 → Type*) [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
                (a : ∀ i, X i → Γ →* A) (s : ∀ i, Y i → Γ →* S),
                (∀ i x, Surjective (a i x)) →
                  (∀ i y, Surjective (s i y)) →
                    (Injective fun z : Σ i, X i => (a z.1 z.2).ker) →
                      (Injective fun z : Σ i, Y i => (s z.1 z.2).ker) →
                        (∀ i, Nat.card (X i) = (![0, 5, 6] : Fin 3 → ℕ) i) →
                          (∀ i, Nat.card (Y i) = (![5, 38, 22] : Fin 3 → ℕ) i) →
                            let joint (i : Fin 3) (z : X i × Y i) :=
                              (a i z.1).ker ⊓ (s i z.2).ker
                            (∀ i,
                                Nat.card (Set.range (joint i)) =
                                  (![0, 190, 132] : Fin 3 → ℕ) i) ∧
                              Nat.card
                                  (Set.range (fun z : Σ i, X i × Y i => joint z.1 z.2)) =
                                322 := by
  intro _ _; refine ⟨by rw [Nat.card_prod, ca, cs], firstKernel, secondKernel, ?_⟩
  intro Γ _; refine ⟨independent, ?_⟩
  intro X Y _ _ a s ha hs da ds countA countS joint
  have inj : Injective (fun z : Σ i, X i × Y i => joint z.1 z.2) := by
    rintro ⟨i, x, y⟩ ⟨j, u, v⟩ eq
    obtain ⟨h, g⟩ := recover _ _ _ _ (ha i x) (ha j u) (hs i y) (hs j v) eq
    have e := @da ⟨i, x⟩ ⟨j, u⟩ h; have d := @ds ⟨i, y⟩ ⟨j, v⟩ g; cases e; cases d; rfl
  have n (i : Fin 3) : Nat.card (X i × Y i) = (![0, 190, 132] : Fin 3 → ℕ) i := by
    rw [Nat.card_prod, countA, countS]; fin_cases i <;> decide
  constructor
  · intro i
    have hi : Injective (joint i) := by
      intro x y eq
      exact (Sigma.mk.inj_iff.mp (@inj ⟨i, x⟩ ⟨i, y⟩ eq)).2.eq
    exact (Nat.card_congr (Equiv.ofInjective (joint i) hi)).symm.trans (n i)
  · rw [← Nat.card_congr (Equiv.ofInjective _ inj), Nat.card_sigma]; simp_rw [n]
    decide +kernel


end MixedQuintics
