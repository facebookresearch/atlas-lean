/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Group

/-!
# Products of two locally cyclic torsion-free groups (Kourovka Notebook Problem 2.70)

We prove Kourovka Notebook Problem 2.70(a) (N. F. Sesekin): if a nontrivial group `G = AB` is the
product of two subgroups `A` and `B`, each locally cyclic and torsion-free, then `A` or `B` contains
a non-trivial subgroup that is normal in `G` (`productLocallyCyclicHasNormalSubgroup_holds`). The
module also holds the definitions `IsLocallyCyclicSubgroup`, `IsTorsionFreeSubgroup` and
`productLocallyCyclicHasNormalSubgroup` used to state it.

The proof works with the derived subgroup `G'`, which is abelian by Itô's theorem since `A` and
`B` are abelian. If a non-trivial element of `B` centralizes `G'`, then the centre of `G' ⊔ B` is
a normal subgroup commuting with `B`; it lies in `B` unless the centre of `G` meets `A`, and in
either case we obtain the normal subgroup. The same holds with `A` and `B` exchanged. In the
remaining case `G'` meets `A` and `B` trivially and no non-trivial element of `A` or `B`
centralizes `G'`; we derive a contradiction. For every non-trivial normal subgroup `F ≤ G'` there
are `a ≠ 1` in `A` and `b ∈ B` with `a b ∈ F`, and then `a` is central modulo `F`.
* If `G'` has an element `e = x b` of infinite order, apply this to `F = [x, G']`: some
  `e ^ n` with `n > 0` lies in `F`, which yields elements of `A` conjugating `e` to `e ^ (n + 1)`
  and to `e ^ (2 n + 1)`. Two elements of `A` have a common non-trivial power, and `n + 1` and
  `2 n + 1` are coprime, a contradiction.
* Otherwise `G'` has an element of prime order `p`. Applying the above to the elements of order
  dividing `p` gives `e = s b` of order `p`, and a relation among the conjugates of `e` by powers
  of one element of `A` makes their orbit finite, so a non-trivial element `t` of `A` fixes `e`.
  Applying the above to the centralizer of `t` in `G'` gives a non-trivial `w ∈ A` such that
  `⁅w, d⁆` commutes with `w` for every `d ∈ G'`; a suitable power of `w` then acts trivially on
  `G'`, a contradiction.

## Record from the wanted module

From `WantedExt/GroupTheory/ProductLocallyCyclicTorsionFreeKourovka2Problem70Wanted.lean`:

Kourovka Notebook, Archive of Solved Problems, Problem 2.70 (N. F. Sesekin): (a) let a group `G` be
the product of two subgroups `A` and `B`, each of which is locally cyclic and torsion-free. Prove
that either `A` or `B` has a non-trivial subgroup that is normal in `G`. (b) Characterize the groups
that can be factorized in this way.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.70 (N. F.
Sesekin). UnsolvedMath record UM-00700140 (`KOU-2.70`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`G` is required to be nontrivial: for `A = B = 1` there is no non-trivial subgroup at all. Locally
cyclic means any two elements lie in a common cyclic subgroup; torsion-free means non-identity
elements have infinite order. Part (b), the characterization (Sysak, 1986), is not formalized.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70Wanted

/-- A subgroup is locally cyclic: any two of its elements lie in a common cyclic subgroup (so
every finitely generated subgroup is cyclic). -/
def IsLocallyCyclicSubgroup {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, x ∈ Subgroup.zpowers z ∧ y ∈ Subgroup.zpowers z

/-- A subgroup is torsion-free: its non-identity elements have infinite order. -/
def IsTorsionFreeSubgroup {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ a ∈ A, a ≠ 1 → ¬ IsOfFinOrder a

/-- Kourovka 2.70(a) (N. F. Sesekin): if a nontrivial group `G = AB` is the product of two locally
cyclic torsion-free subgroups `A` and `B`, then `A` or `B` contains a non-trivial subgroup that is
normal in `G`. -/
def productLocallyCyclicHasNormalSubgroup : Prop :=
  ∀ (G : Type) [Group G] [Nontrivial G] (A B : Subgroup G),
    IsLocallyCyclicSubgroup A → IsTorsionFreeSubgroup A →
    IsLocallyCyclicSubgroup B → IsTorsionFreeSubgroup B →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (N ≤ A ∨ N ≤ B)

open scoped commutatorElement

section Proof

variable {G : Type} [Group G]

private lemma comm_of_zpowers {x y z : G} (hx : x ∈ Subgroup.zpowers z)
    (hy : y ∈ Subgroup.zpowers z) : x * y = y * x := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact (Commute.zpow_zpow_self z m n).eq

/-- Swap the order of a factorization by inverting. -/
private lemma factor_swap {X Y : Subgroup G} (hfac : ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y)
    (g : G) : ∃ y ∈ Y, ∃ x ∈ X, g = y * x := by
  obtain ⟨x, hx, y, hy, h⟩ := hfac g⁻¹
  refine ⟨y⁻¹, Y.inv_mem hy, x⁻¹, X.inv_mem hx, ?_⟩
  rw [← mul_inv_rev, ← h, inv_inv]

/-- Conjugating `⁅a, b⁆` by an element of `X` (Itô's computation). -/
private lemma conj_left {X : Subgroup G} (hXc : ∀ x ∈ X, ∀ x' ∈ X, x * x' = x' * x)
    {a a₁ b b₂ a₂ : G} (ha : a ∈ X) (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X)
    (h : a₁ * b * a₁⁻¹ = b₂ * a₂) : a₁ * ⁅a, b⁆ * a₁⁻¹ = ⁅a, b₂⁆ := by
  have e1 : a₁ * ⁅a, b⁆ * a₁⁻¹ = ⁅a₁ * a * a₁⁻¹, a₁ * b * a₁⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have e2 : a₁ * a * a₁⁻¹ = a := by rw [hXc a₁ ha₁ a ha, mul_inv_cancel_right]
  have e3 : ⁅a, b₂ * a₂⁆ = ⁅a, b₂⁆ * (b₂ * ⁅a, a₂⁆ * b₂⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [e1, e2, h, e3, commutatorElement_eq_one_iff_mul_comm.mpr (hXc a ha a₂ ha₂)]
  group

/-- Conjugating `⁅a, b⁆` by an element of `Y` (Itô's computation). -/
private lemma conj_right {Y : Subgroup G} (hYc : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' = y' * y)
    {a b b₁ a₃ b₃ : G} (hb : b ∈ Y) (hb₁ : b₁ ∈ Y) (hb₃ : b₃ ∈ Y)
    (h : b₁ * a * b₁⁻¹ = a₃ * b₃) : b₁ * ⁅a, b⁆ * b₁⁻¹ = ⁅a₃, b⁆ := by
  have e1 : b₁ * ⁅a, b⁆ * b₁⁻¹ = ⁅b₁ * a * b₁⁻¹, b₁ * b * b₁⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have e2 : b₁ * b * b₁⁻¹ = b := by rw [hYc b₁ hb₁ b hb, mul_inv_cancel_right]
  have e3 : ⁅a₃ * b₃, b⁆ = (a₃ * ⁅b₃, b⁆ * a₃⁻¹) * ⁅a₃, b⁆ := by
    simp only [commutatorElement_def]; group
  rw [e1, e2, h, e3, commutatorElement_eq_one_iff_mul_comm.mpr (hYc b₃ hb₃ b hb)]
  group

/-- Itô's theorem: if `G = XY` with `X` and `Y` abelian, then the commutators `⁅a, b⁆`
(`a ∈ X`, `b ∈ Y`) generate a normal abelian subgroup containing the derived subgroup; in
particular the derived subgroup of `G` is abelian. -/
private lemma ito {X Y : Subgroup G} (hXc : ∀ x ∈ X, ∀ x' ∈ X, x * x' = x' * x)
    (hYc : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' = y' * y) (hfac : ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y) :
    ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u := by
  set S : Set G := {c | ∃ a ∈ X, ∃ b ∈ Y, c = ⁅a, b⁆}
  -- `S` is closed under conjugation by `X` and by `Y`
  have hconjX : ∀ a₁ ∈ X, ∀ c ∈ S, a₁ * c * a₁⁻¹ ∈ S := by
    rintro a₁ ha₁ _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨b₂, hb₂, a₂, ha₂, h⟩ := factor_swap hfac (a₁ * b * a₁⁻¹)
    exact ⟨a, ha, b₂, hb₂, conj_left hXc ha ha₁ ha₂ h⟩
  have hconjY : ∀ b₁ ∈ Y, ∀ c ∈ S, b₁ * c * b₁⁻¹ ∈ S := by
    rintro b₁ hb₁ _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a₃, ha₃, b₃, hb₃, h⟩ := hfac (b₁ * a * b₁⁻¹)
    exact ⟨a₃, ha₃, b, hb, conj_right hYc hb hb₁ hb₃ h⟩
  have hconj : ∀ g : G, ∀ c ∈ S, g * c * g⁻¹ ∈ S := by
    intro g c hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hfac g
    have := hconjX x hx _ (hconjY y hy c hc)
    simpa [mul_assoc] using this
  -- elements of `S` commute pairwise
  have hcomm' : ∀ c ∈ S, ∀ a₁ ∈ X, ∀ b₁ ∈ Y, c * ⁅a₁⁻¹, b₁⁻¹⁆ = ⁅a₁⁻¹, b₁⁻¹⁆ * c := by
    rintro _ ⟨a, ha, b, hb, rfl⟩ a₁ ha₁ b₁ hb₁
    obtain ⟨b₂, hb₂, a₂, ha₂, h₂⟩ := factor_swap hfac (a₁ * b * a₁⁻¹)
    obtain ⟨a₃, ha₃, b₃, hb₃, h₃⟩ := hfac (b₁ * a * b₁⁻¹)
    have k1 : a₁ * (b₁ * ⁅a, b⁆ * b₁⁻¹) * a₁⁻¹ = ⁅a₃, b₂⁆ := by
      rw [conj_right hYc hb hb₁ hb₃ h₃, conj_left hXc ha₃ ha₁ ha₂ h₂]
    have k2 : b₁ * (a₁ * ⁅a, b⁆ * a₁⁻¹) * b₁⁻¹ = ⁅a₃, b₂⁆ := by
      rw [conj_left hXc ha ha₁ ha₂ h₂, conj_right hYc hb₂ hb₁ hb₃ h₃]
    have k3 : (a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹ = (b₁ * a₁) * ⁅a, b⁆ * (b₁ * a₁)⁻¹ := by
      rw [← mul_assoc] at k1 k2
      simp only [mul_inv_rev, mul_assoc] at k1 k2 ⊢
      rw [k1, k2]
    rw [commutatorElement_def a₁⁻¹ b₁⁻¹, inv_inv, inv_inv]
    have k4 : ⁅a, b⁆ * (a₁⁻¹ * b₁⁻¹ * a₁ * b₁) * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) =
        a₁⁻¹ * b₁⁻¹ * a₁ * b₁ * ⁅a, b⁆ * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) := by
      have : (b₁ * a₁)⁻¹ * ((a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹) * (b₁ * a₁) = ⁅a, b⁆ := by
        rw [k3]; group
      calc ⁅a, b⁆ * (a₁⁻¹ * b₁⁻¹ * a₁ * b₁) * ((a₁ * b₁)⁻¹ * (b₁ * a₁))
          = ⁅a, b⁆ := by group
        _ = (b₁ * a₁)⁻¹ * ((a₁ * b₁) * ⁅a, b⁆ * (a₁ * b₁)⁻¹) * (b₁ * a₁) := this.symm
        _ = a₁⁻¹ * b₁⁻¹ * a₁ * b₁ * ⁅a, b⁆ * ((a₁ * b₁)⁻¹ * (b₁ * a₁)) := by group
    exact mul_right_cancel k4
  have hcomm : ∀ c ∈ S, ∀ c' ∈ S, c * c' = c' * c := by
    rintro c hc _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    simpa using hcomm' c hc a₁⁻¹ (X.inv_mem ha₁) b₁⁻¹ (Y.inv_mem hb₁)
  -- the closure of `S`
  set N := Subgroup.closure S with hN
  have hNn : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem c hc => exact Subgroup.subset_closure (hconj g c hc)
    | one => simp
    | mul x y _ _ hx hy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact N.mul_mem hx hy
    | inv x _ hx =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact N.inv_mem hx
  have hNS : ∀ n ∈ N, ∀ c ∈ S, n * c = c * n := by
    intro n hn c hc
    have : N ≤ Subgroup.centralizer {c} := by
      rw [hN, Subgroup.closure_le]
      intro c' hc'
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      exact hcomm c hc c' hc'
    have := Subgroup.mem_centralizer_iff.mp (this hn) c rfl
    exact this.symm
  have hNc : ∀ n ∈ N, ∀ m ∈ N, n * m = m * n := by
    intro n hn m hm
    have : N ≤ Subgroup.centralizer {n} := by
      rw [hN, Subgroup.closure_le]
      intro c hc
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      exact hNS n hn c hc
    exact (Subgroup.mem_centralizer_iff.mp (this hm) n rfl)
  -- the derived subgroup lies in `N`
  have hle : commutator G ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    have hq : ∀ a ∈ X, ∀ b ∈ Y, Commute (a : G ⧸ N) (b : G ⧸ N) := by
      intro a ha b hb
      have : ((⁅a, b⁆ : G) : G ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩)
      change (QuotientGroup.mk' N) ⁅a, b⁆ = 1 at this
      rw [map_commutatorElement] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp this
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hfac g
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hfac h
    have hXq : Commute (a₁ : G ⧸ N) (a₂ : G ⧸ N) := by
      change ((a₁ * a₂ : G) : G ⧸ N) = ((a₂ * a₁ : G) : G ⧸ N); rw [hXc a₁ ha₁ a₂ ha₂]
    have hYq : Commute (b₁ : G ⧸ N) (b₂ : G ⧸ N) := by
      change ((b₁ * b₂ : G) : G ⧸ N) = ((b₂ * b₁ : G) : G ⧸ N); rw [hYc b₁ hb₁ b₂ hb₂]
    have hc : Commute ((a₁ * b₁ : G) : G ⧸ N) ((a₂ * b₂ : G) : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact ((hXq.mul_right (hq a₁ ha₁ b₂ hb₂)).mul_left
        ((hq a₂ ha₂ b₁ hb₁).symm.mul_right hYq))
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) ⁅_, _⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hc
  intro u hu v hv
  exact hNc u (hle hu) v (hle hv)

/-- If `G = XY` with `X` and `Y` abelian and a non-trivial element of `Y` centralizes the derived
subgroup, then `X` or `Y` contains a non-trivial normal subgroup of `G`: the centre of
`G' ⊔ Y` is normal and commutes with `Y`, so it lies in `Y` unless the centre of `G` meets `X`. -/
private lemma normal_of_centralizes {X Y : Subgroup G} (hXc : ∀ x ∈ X, ∀ x' ∈ X, x * x' = x' * x)
    (hYc : ∀ y ∈ Y, ∀ y' ∈ Y, y * y' = y' * y) (hfac : ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, g = x * y)
    {y₀ : G} (hy₀ : y₀ ∈ Y) (hy₀1 : y₀ ≠ 1) (hy₀c : ∀ d ∈ commutator G, y₀ * d = d * y₀) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (N ≤ X ∨ N ≤ Y) := by
  set H := commutator G ⊔ Y
  have hHn : H.Normal := by
    refine ⟨fun h hh g => ?_⟩
    have hc : ⁅g, h⁆ ∈ H := le_sup_left (a := commutator G)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h))
    have : g * h * g⁻¹ = ⁅g, h⁆ * h := by rw [commutatorElement_def]; group
    rw [this]
    exact H.mul_mem hc hh
  set Z := H ⊓ Subgroup.centralizer (H : Set G)
  have hZ : ∀ {z : G}, z ∈ Z ↔ z ∈ H ∧ ∀ h ∈ H, h * z = z * h := by
    intro z
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
    rfl
  have hZn : Z.Normal := by
    refine ⟨fun z hz g => hZ.mpr ⟨hHn.conj_mem z (hZ.mp hz).1 g, fun h hh => ?_⟩⟩
    have hh' : g⁻¹ * h * g⁻¹⁻¹ ∈ H := hHn.conj_mem h hh g⁻¹
    have key := (hZ.mp hz).2 _ hh'
    calc h * (g * z * g⁻¹) = g * ((g⁻¹ * h * g⁻¹⁻¹) * z) * g⁻¹ := by group
      _ = g * (z * (g⁻¹ * h * g⁻¹⁻¹)) * g⁻¹ := by rw [key]
      _ = g * z * g⁻¹ * h := by group
  have hy₀Z : y₀ ∈ Z := by
    refine hZ.mpr ⟨le_sup_right (a := commutator G) hy₀, fun h hh => ?_⟩
    have hle : H ≤ Subgroup.centralizer {y₀} := by
      refine sup_le (fun d hd => ?_) (fun y hy => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro k hk
        rw [Set.mem_singleton_iff.mp hk]
        exact hy₀c d hd
      · rw [Subgroup.mem_centralizer_iff]
        intro k hk
        rw [Set.mem_singleton_iff.mp hk]
        exact hYc y₀ hy₀ y hy
    exact (Subgroup.mem_centralizer_iff.mp (hle hh) y₀ rfl).symm
  by_cases hcase : ∃ z ∈ Z, ∃ x ∈ X, ∃ y ∈ Y, z = x * y ∧ x ≠ 1
  · obtain ⟨z, hz, x, hx, y, hy, rfl, hx1⟩ := hcase
    have hxc : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨x', hx', y', hy', rfl⟩ := hfac g
      have hzy' : y' * (x * y) = (x * y) * y' :=
        (hZ.mp hz).2 y' (le_sup_right (a := commutator G) hy')
      have hy'x : y' * x = x * y' := by
        calc y' * x = y' * (x * y) * y⁻¹ := by group
          _ = x * y * y' * y⁻¹ := by rw [hzy']
          _ = x * (y * y' * y⁻¹) := by group
          _ = x * y' := by rw [hYc y hy y' hy', mul_inv_cancel_right]
      calc x' * y' * x = x' * (y' * x) := by group
        _ = x' * (x * y') := by rw [hy'x]
        _ = x' * x * y' := by group
        _ = x * x' * y' := by rw [hXc x' hx' x hx]
        _ = x * (x' * y') := by group
    refine ⟨Subgroup.center G ⊓ X, ⟨fun n hn g => ?_⟩, ?_, Or.inl inf_le_right⟩
    · have hn' := Subgroup.mem_center_iff.mp (Subgroup.mem_inf.mp hn).1 g
      rw [hn', mul_inv_cancel_right]
      exact hn
    · intro hbot
      have : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_inf.mpr ⟨hxc, hx⟩
      exact hx1 (Subgroup.mem_bot.mp this)
  · push Not at hcase
    refine ⟨Z, hZn, ?_, Or.inr fun z hz => ?_⟩
    · intro hbot
      have : y₀ ∈ (⊥ : Subgroup G) := hbot ▸ hy₀Z
      exact hy₀1 (Subgroup.mem_bot.mp this)
    · obtain ⟨x, hx, y, hy, rfl⟩ := hfac z
      rw [hcase _ hz x hx y hy rfl, one_mul]
      exact hy

private lemma conj_zpow_conj (z e : G) (s k : ℤ) :
    z ^ s * (z ^ k * e * (z ^ k)⁻¹) * (z ^ s)⁻¹ = z ^ (s + k) * e * (z ^ (s + k))⁻¹ := by
  rw [zpow_add]; group

/-- A recurrence among the conjugates `z ^ k * e * z ^ (-k)` of an element `e` of exponent `p` in
an abelian normal subgroup forces a finite orbit. -/
private lemma recur {D : Subgroup G} [D.Normal] (hD : ∀ u ∈ D, ∀ v ∈ D, u * v = v * u)
    {z e : G} (he : e ∈ D) {p : ℕ} (hp : 0 < p) (hep : e ^ p = 1) {l h : ℤ}
    (hrec : z ^ h * e * (z ^ h)⁻¹ ∈
      Subgroup.closure ((fun k : ℤ => z ^ k * e * (z ^ k)⁻¹) '' Set.Ico l h)) :
    ∃ M : ℕ, 0 < M ∧ z ^ (M : ℤ) * e * (z ^ (M : ℤ))⁻¹ = e := by
  set c : ℤ → G := fun k => z ^ k * e * (z ^ k)⁻¹ with hc
  have hcD : ∀ k, c k ∈ D := fun k => ‹D.Normal›.conj_mem e he _
  have hcp : ∀ k, c k ^ p = 1 := fun k => by simp only [hc, conj_pow, hep, mul_one, mul_inv_cancel]
  set W := Subgroup.closure (c '' Set.Ico l h) with hW
  have hWD : W ≤ D := by
    rw [hW, Subgroup.closure_le]
    rintro _ ⟨k, -, rfl⟩
    exact hcD k
  -- `W` is finite
  have hWp : ∀ w ∈ W, w ^ p = 1 := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, -, rfl⟩ := hx
      exact hcp k
    | one => exact one_pow p
    | mul x y hx hy ihx ihy =>
      rw [(Commute.mul_pow (hD x (hWD hx) y (hWD hy)) p), ihx, ihy, one_mul]
    | inv x _ ihx => rw [inv_pow, ihx, inv_one]
  let _ : CommGroup W :=
    { (inferInstance : Group W) with
      mul_comm := fun a b => Subtype.ext (hD a (hWD a.2) b (hWD b.2)) }
  have : Group.FG W := by
    rw [Group.fg_iff]
    refine ⟨((↑) : W → G) ⁻¹' (c '' Set.Ico l h), Subgroup.closure_closure_coe_preimage, ?_⟩
    exact ((Set.finite_Ico l h).image c).preimage Subtype.val_injective.injOn
  have htor : IsMulTorsion W := fun w =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp, Subtype.ext (by simpa using hWp w w.2)⟩
  have : Finite W := CommGroup.finite_of_fg_isMulTorsion W htor
  -- every `c (l + m)` lies in `W`
  have hmem : ∀ m : ℕ, c (l + m) ∈ W := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : l + m < h
      · exact Subgroup.subset_closure ⟨l + m, ⟨by omega, hm⟩, rfl⟩
      · set t : ℤ := l + m - h
        have hct : c (l + m) = z ^ t * c h * (z ^ t)⁻¹ := by
          rw [conj_zpow_conj z e t h, show t + h = l + m by omega]
        rw [hct]
        have hmap : z ^ t * c h * (z ^ t)⁻¹ ∈ W.map (MulAut.conj (z ^ t)).toMonoidHom :=
          ⟨c h, hrec, rfl⟩
        rw [hW, MonoidHom.map_closure] at hmap
        refine (Subgroup.closure_le W).mpr ?_ hmap
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        have : (MulAut.conj (z ^ t)).toMonoidHom (c k) = c (t + k) := conj_zpow_conj z e t k
        rw [this]
        have hk1 := hk.1
        have hk2 := hk.2
        have := ih (t + k - l).toNat (by omega)
        rwa [show l + ((t + k - l).toNat : ℤ) = t + k by omega] at this
  have hfin : (W : Set G).Finite := Set.toFinite _
  obtain ⟨m₁, m₂, hlt, heq⟩ :=
    hfin.exists_lt_map_eq_of_forall_mem (f := fun m : ℕ => c (l + m)) (fun m => hmem m)
  refine ⟨m₂ - m₁, by omega, ?_⟩
  have key := congrArg (fun g => z ^ (-(l + m₁)) * g * (z ^ (-(l + m₁)))⁻¹) heq
  simp only [hc, conj_zpow_conj] at key
  rw [show -(l + (m₁ : ℤ)) + (l + m₁) = 0 by ring,
    show -(l + (m₁ : ℤ)) + (l + m₂) = ((m₂ - m₁ : ℕ) : ℤ) by omega,
    zpow_zero, one_mul, inv_one, mul_one] at key
  exact key.symm

/-- Conjugation actions on an abelian derived subgroup commute. -/
private lemma conj_conj_comm (hD : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u)
    (g h : G) {d : G} (hd : d ∈ commutator G) :
    g * (h * d * h⁻¹) * g⁻¹ = h * (g * d * g⁻¹) * h⁻¹ := by
  have hc : ⁅g, h⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  have hx : (h * g) * d * (h * g)⁻¹ ∈ commutator G :=
    (inferInstance : (commutator G).Normal).conj_mem d hd (h * g)
  calc g * (h * d * h⁻¹) * g⁻¹ = ⁅g, h⁆ * ((h * g) * d * (h * g)⁻¹) * ⁅g, h⁆⁻¹ := by
        rw [commutatorElement_def]; group
    _ = ((h * g) * d * (h * g)⁻¹) * ⁅g, h⁆ * ⁅g, h⁆⁻¹ := by rw [hD _ hc _ hx]
    _ = h * (g * d * g⁻¹) * h⁻¹ := by group

/-- If `G'` is abelian, `x` commutes with `y`, `b` commutes with `b'`, and `x b, y b' ∈ G'`, then
`⁅y, x b⁆ = ⁅x, y b'⁆`. -/
private lemma star_comm (hD : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u)
    {x y b b' : G} (hxy : x * y = y * x) (hb : b * b' = b' * b)
    (hdx : x * b ∈ commutator G) (hdy : y * b' ∈ commutator G) :
    ⁅y, x * b⁆ = ⁅x, y * b'⁆ := by
  have h1 : y * (x * b) * y⁻¹ * (y * b') = x * (y * b') * x⁻¹ * (x * b) := by
    calc y * (x * b) * y⁻¹ * (y * b') = y * x * (b * b') := by group
      _ = x * y * (b' * b) := by rw [hxy, hb]
      _ = x * (y * b') * x⁻¹ * (x * b) := by group
  rw [commutatorElement_def, commutatorElement_def]
  calc y * (x * b) * y⁻¹ * (x * b)⁻¹
      = (y * (x * b) * y⁻¹ * (y * b')) * (y * b')⁻¹ * (x * b)⁻¹ := by group
    _ = (x * (y * b') * x⁻¹ * (x * b)) * (y * b')⁻¹ * (x * b)⁻¹ := by rw [h1]
    _ = x * (y * b') * x⁻¹ * ((x * b) * (y * b')⁻¹) * (x * b)⁻¹ := by group
    _ = x * (y * b') * x⁻¹ * ((y * b')⁻¹ * (x * b)) * (x * b)⁻¹ := by
        rw [hD _ hdx _ ((commutator G).inv_mem hdy)]
    _ = x * (y * b') * x⁻¹ * (y * b')⁻¹ := by group

/-- If `a b ∈ F` with `F` normal, then `a ^ k b ^ k ∈ F`. -/
private lemma mul_zpow_mem {F : Subgroup G} [F.Normal] {a b : G} (h : a * b ∈ F) (k : ℤ) :
    a ^ k * b ^ k ∈ F := by
  have h' : (a : G ⧸ F) * (b : G ⧸ F) = 1 := by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact h
  have hb : (b : G ⧸ F) = (a : G ⧸ F)⁻¹ := (inv_eq_of_mul_eq_one_right h').symm
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
    QuotientGroup.mk_zpow, hb, inv_zpow, mul_inv_cancel]

/-- If `G = AB` with `A` and `B` abelian, `F` is normal, and `a b ∈ F` with `a ∈ A` and `b ∈ B`,
then `a` is central modulo `F`. -/
private lemma commutator_mem_of_mul_mem {A B : Subgroup G}
    (hAc : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x) (hBc : ∀ y ∈ B, ∀ y' ∈ B, y * y' = y' * y)
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) {F : Subgroup G} [F.Normal] {a b : G}
    (ha : a ∈ A) (hb : b ∈ B) (h : a * b ∈ F) (g : G) : ⁅a, g⁆ ∈ F := by
  rw [← QuotientGroup.eq_one_iff]
  change (QuotientGroup.mk' F) ⁅a, g⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  have h' : QuotientGroup.mk' F a * QuotientGroup.mk' F b = 1 := by
    rw [← map_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h
  have hb' : QuotientGroup.mk' F b = (QuotientGroup.mk' F a)⁻¹ :=
    (inv_eq_of_mul_eq_one_right h').symm
  obtain ⟨a', ha', b', hb'', rfl⟩ := hfac g
  have h1 : Commute (QuotientGroup.mk' F a) (QuotientGroup.mk' F a') := by
    change _ * _ = _ * _; rw [← map_mul, ← map_mul, hAc a ha a' ha']
  have h2 : Commute (QuotientGroup.mk' F a) (QuotientGroup.mk' F b') := by
    have : Commute (QuotientGroup.mk' F b) (QuotientGroup.mk' F b') := by
      change _ * _ = _ * _; rw [← map_mul, ← map_mul, hBc b hb b' hb'']
    rw [hb'] at this
    exact Commute.inv_left_iff.mp this
  rw [map_mul]
  exact (h1.mul_right h2).eq

/-- If `G = AB` and `G'` meets `B` trivially, a non-trivial element of a subgroup `F ≤ G'` yields
`a ≠ 1` in `A` and `b ∈ B` with `a b ∈ F`. -/
private lemma exists_mul_mem {A B : Subgroup G} (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hDB : ∀ y ∈ B, y ∈ commutator G → y = 1) {F : Subgroup G} (hFD : F ≤ commutator G)
    {f : G} (hf : f ∈ F) (hf1 : f ≠ 1) : ∃ a ∈ A, a ≠ 1 ∧ ∃ b ∈ B, a * b ∈ F := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hfac f
  refine ⟨a, ha, fun ha1 => hf1 ?_, b, hb, hf⟩
  subst ha1
  rw [one_mul] at hf ⊢
  exact hDB b hb (hFD hf)

/-- Two non-trivial elements of a locally cyclic subgroup are non-zero powers of a common one. -/
private lemma exists_common {A : Subgroup G} (hA : IsLocallyCyclicSubgroup A) {x y : G}
    (hx : x ∈ A) (hy : y ∈ A) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    ∃ z ∈ A, ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ x = z ^ i ∧ y = z ^ j := by
  obtain ⟨z, hz, h1, h2⟩ := hA x hx y hy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp h1
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp h2
  exact ⟨z, hz, i, j, fun h => hx1 (by simp [h]), fun h => hy1 (by simp [h]), rfl, rfl⟩

private lemma zpow_ne_one_of_torsionFree {A : Subgroup G} (hA : IsTorsionFreeSubgroup A) {z : G}
    (hz : z ∈ A) (hz1 : z ≠ 1) {k : ℤ} (hk : k ≠ 0) : z ^ k ≠ 1 := fun h =>
  hA z hz hz1 (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, hk, h⟩)

private lemma conj_pow_iter {y e : G} {a : ℕ} (h : y * e * y⁻¹ = e ^ a) (k : ℕ) :
    y ^ k * e * (y ^ k)⁻¹ = e ^ (a ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc y ^ (k + 1) * e * (y ^ (k + 1))⁻¹ = y * (y ^ k * e * (y ^ k)⁻¹) * y⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
      _ = y * e ^ (a ^ k) * y⁻¹ := by rw [ih]
      _ = (y * e * y⁻¹) ^ (a ^ k) := by rw [conj_pow]
      _ = e ^ (a ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

private lemma pos_pow_rel {y y' : G} {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) (h : y ^ j = y' ^ i) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (y ^ u = y' ^ v ∨ y ^ u * y' ^ v = 1) := by
  refine ⟨j.natAbs, i.natAbs, by omega, by omega, ?_⟩
  rw [← zpow_natCast, ← zpow_natCast]
  rcases lt_or_gt_of_ne hj with hj | hj <;> rcases lt_or_gt_of_ne hi with hi | hi
  · left
    rw [show ((j.natAbs : ℕ) : ℤ) = -j by omega, show ((i.natAbs : ℕ) : ℤ) = -i by omega,
      zpow_neg, zpow_neg, h]
  · right
    rw [show ((j.natAbs : ℕ) : ℤ) = -j by omega, show ((i.natAbs : ℕ) : ℤ) = i by omega, ← h,
      ← zpow_add, neg_add_cancel, zpow_zero]
  · right
    rw [show ((j.natAbs : ℕ) : ℤ) = j by omega, show ((i.natAbs : ℕ) : ℤ) = -i by omega, h,
      ← zpow_add, add_neg_cancel, zpow_zero]
  · left
    rw [show ((j.natAbs : ℕ) : ℤ) = j by omega, show ((i.natAbs : ℕ) : ℤ) = i by omega, h]

private lemma false_of_two_mults {y y' e : G} (he : ¬IsOfFinOrder e) {a b : ℕ} (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hab : Nat.Coprime a b) (hy : y * e * y⁻¹ = e ^ a)
    (hy' : y' * e * y'⁻¹ = e ^ b) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : y ^ u = y' ^ v ∨ y ^ u * y' ^ v = 1) : False := by
  have he0 : orderOf e = 0 := orderOf_eq_zero_iff.mpr he
  have h1 := conj_pow_iter hy u
  have h2 := conj_pow_iter hy' v
  have hau : 1 < a ^ u := Nat.one_lt_pow (by omega) (by omega)
  have hbv : 1 < b ^ v := Nat.one_lt_pow (by omega) (by omega)
  rcases h with h | h
  · rw [h, h2] at h1
    have hc : Nat.Coprime (a ^ u) (b ^ v) := Nat.Coprime.pow u v hab
    rw [← (pow_inj_iff_of_orderOf_eq_zero he0).mp h1, Nat.coprime_self] at hc
    omega
  · have key : (y ^ u * y' ^ v) * e * (y ^ u * y' ^ v)⁻¹ = e ^ (b ^ v * a ^ u) := by
      calc (y ^ u * y' ^ v) * e * (y ^ u * y' ^ v)⁻¹
          = y ^ u * (y' ^ v * e * (y' ^ v)⁻¹) * (y ^ u)⁻¹ := by group
        _ = y ^ u * e ^ (b ^ v) * (y ^ u)⁻¹ := by rw [h2]
        _ = (y ^ u * e * (y ^ u)⁻¹) ^ (b ^ v) := by rw [conj_pow]
        _ = e ^ (b ^ v * a ^ u) := by rw [h1, ← pow_mul, mul_comm]
    rw [h, one_mul, inv_one, mul_one] at key
    have := (pow_inj_iff_of_orderOf_eq_zero he0).mp ((pow_one e).trans key)
    have : 1 < b ^ v * a ^ u := one_lt_mul_of_lt_of_le hbv hau.le
    omega

/-- The case where the derived subgroup has an element of infinite order. -/
private lemma false_of_not_isOfFinOrder {A B : Subgroup G} (hAlc : IsLocallyCyclicSubgroup A)
    (hAc : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x) (hBc : ∀ y ∈ B, ∀ y' ∈ B, y * y' = y' * y)
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hD : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u)
    (hDB : ∀ y ∈ B, y ∈ commutator G → y = 1)
    (hA0 : ∀ x ∈ A, x ≠ 1 → ∃ d ∈ commutator G, x * d ≠ d * x)
    {v : G} (hvD : v ∈ commutator G) (hv : ¬IsOfFinOrder v) : False := by
  obtain ⟨x, hx, bx, hbx, rfl⟩ := hfac v
  have hx1 : x ≠ 1 := by
    rintro rfl
    rw [one_mul] at hvD hv
    exact hv (by rw [hDB bx hbx hvD]; exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩)
  have hcomm : ∀ d ∈ commutator G, ⁅x, d⁆ ∈ commutator G := fun d _ =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top d)
  -- the subgroup `[x, G']`
  let F : Subgroup G :=
    { carrier := {c | ∃ d ∈ commutator G, ⁅x, d⁆ = c}
      mul_mem' := by
        rintro _ _ ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩
        refine ⟨d * d', (commutator G).mul_mem hd hd', ?_⟩
        symm
        calc ⁅x, d⁆ * ⁅x, d'⁆ = x * d * x⁻¹ * (d⁻¹ * ⁅x, d'⁆) := by
              rw [commutatorElement_def x d]; group
          _ = x * d * x⁻¹ * (⁅x, d'⁆ * d⁻¹) := by
              rw [hD _ ((commutator G).inv_mem hd) _ (hcomm d' hd')]
          _ = ⁅x, d * d'⁆ := by simp only [commutatorElement_def]; group
      one_mem' := ⟨1, (commutator G).one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨d, hd, rfl⟩
        have hq : x * d⁻¹ * x⁻¹ ∈ commutator G :=
          (inferInstance : (commutator G).Normal).conj_mem _ ((commutator G).inv_mem hd) x
        refine ⟨d⁻¹, (commutator G).inv_mem hd, ?_⟩
        calc ⁅x, d⁻¹⁆ = (x * d⁻¹ * x⁻¹) * d := by rw [commutatorElement_def, inv_inv]
          _ = d * (x * d⁻¹ * x⁻¹) := hD _ hq _ hd
          _ = ⁅x, d⁆⁻¹ := by rw [commutatorElement_def]; group }
  have hFn : F.Normal := by
    refine ⟨fun c hc g => ?_⟩
    obtain ⟨d, hd, rfl⟩ := hc
    have hgd : g * d * g⁻¹ ∈ commutator G :=
      (inferInstance : (commutator G).Normal).conj_mem d hd g
    refine ⟨g * d * g⁻¹, hgd, ?_⟩
    calc ⁅x, g * d * g⁻¹⁆ = x * (g * d * g⁻¹) * x⁻¹ * (g * d * g⁻¹)⁻¹ := commutatorElement_def _ _
      _ = g * (x * d * x⁻¹) * g⁻¹ * (g * d * g⁻¹)⁻¹ := by rw [conj_conj_comm hD g x hd]
      _ = g * ⁅x, d⁆ * g⁻¹ := by rw [commutatorElement_def]; group
  have hFD : F ≤ commutator G := by
    rintro _ ⟨d, hd, rfl⟩
    exact hcomm d hd
  -- `F` is non-trivial
  obtain ⟨d₀, hd₀, hd₀x⟩ := hA0 x hx hx1
  have hc₀ : ⁅x, d₀⁆ ≠ 1 := fun h => hd₀x (commutatorElement_eq_one_iff_mul_comm.mp h)
  obtain ⟨s, hs, hs1, b, hb, hsb⟩ := exists_mul_mem hfac hDB hFD ⟨d₀, hd₀, rfl⟩ hc₀
  -- some positive power of `x` has its partner in `F`
  obtain ⟨z, -, i, j, hi, hj, rfl, rfl⟩ := exists_common hAlc hx hs hx1 hs1
  have h1 : (z ^ i) ^ j * b ^ i ∈ F := by
    rw [show (z ^ i) ^ j = (z ^ j) ^ i by rw [← zpow_mul, ← zpow_mul, mul_comm]]
    exact mul_zpow_mem hsb i
  have h2 := mul_zpow_mem h1 j.sign
  rw [← zpow_mul (z ^ i), Int.mul_sign_self] at h2
  set n := j.natAbs with hn
  have hn0 : 0 < n := by omega
  set x := z ^ i
  have hxbD : x ^ (n : ℤ) * bx ^ (n : ℤ) ∈ commutator G := mul_zpow_mem hvD n
  have hpartner : (b ^ i) ^ j.sign = bx ^ (n : ℤ) := by
    have hmem : (bx ^ (n : ℤ))⁻¹ * (b ^ i) ^ j.sign ∈ commutator G := by
      have := (commutator G).mul_mem ((commutator G).inv_mem hxbD) (hFD h2)
      rwa [show (x ^ (n : ℤ) * bx ^ (n : ℤ))⁻¹ * (x ^ (n : ℤ) * (b ^ i) ^ j.sign) =
        (bx ^ (n : ℤ))⁻¹ * (b ^ i) ^ j.sign by group] at this
    have hB : (bx ^ (n : ℤ))⁻¹ * (b ^ i) ^ j.sign ∈ B :=
      B.mul_mem (B.inv_mem (B.zpow_mem hbx _)) (B.zpow_mem (B.zpow_mem hb _) _)
    have := hDB _ hB hmem
    rw [inv_mul_eq_one] at this
    exact this.symm
  rw [hpartner] at h2
  -- hence `e ^ n ∈ F` for `e = x * bx`
  have hxq : ∀ d ∈ commutator G, Commute (x : G ⧸ F) (d : G ⧸ F) := by
    intro d hd
    have : ((⁅x, d⁆ : G) : G ⧸ F) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨d, hd, rfl⟩
    change (QuotientGroup.mk' F) ⁅x, d⁆ = 1 at this
    rw [map_commutatorElement] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  have hxb : Commute (x : G ⧸ F) (bx : G ⧸ F) := by
    have h := hxq _ hvD
    rw [QuotientGroup.mk_mul] at h
    have := (Commute.inv_right (Commute.refl (x : G ⧸ F))).mul_right h
    rwa [inv_mul_cancel_left] at this
  have hen : (x * bx) ^ n ∈ F := by
    rw [← QuotientGroup.eq_one_iff, ← zpow_natCast, QuotientGroup.mk_zpow, QuotientGroup.mk_mul,
      hxb.mul_zpow, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff]
    exact h2
  -- multipliers `n + 1` and `2 n + 1`
  have hmult : ∀ m : ℕ, (x * bx) ^ m ∈ F →
      ∃ y ∈ A, y * (x * bx) * y⁻¹ = (x * bx) ^ (m + 1) := by
    intro m hm
    obtain ⟨w, hw, hw'⟩ := hm
    obtain ⟨y, hy, by', hby', rfl⟩ := hfac w
    have key := star_comm hD (hAc x hx y hy) (hBc bx hbx by' hby') hvD hw
    rw [hw'] at key
    refine ⟨y, hy, ?_⟩
    calc y * (x * bx) * y⁻¹ = ⁅y, x * bx⁆ * (x * bx) := by rw [commutatorElement_def]; group
      _ = (x * bx) ^ (m + 1) := by rw [key, pow_succ]
  obtain ⟨y, hy, hye⟩ := hmult n hen
  obtain ⟨y', hy', hy'e⟩ := hmult (n + n) (by rw [pow_add]; exact F.mul_mem hen hen)
  have he0 : orderOf (x * bx) = 0 := orderOf_eq_zero_iff.mpr hv
  have hne : ∀ {w : G} {m : ℕ}, 0 < m → w * (x * bx) * w⁻¹ = (x * bx) ^ (m + 1) → w ≠ 1 := by
    rintro w m hm hw rfl
    rw [one_mul, inv_one, mul_one] at hw
    have := (pow_inj_iff_of_orderOf_eq_zero he0).mp ((pow_one _).trans hw)
    omega
  obtain ⟨z', -, i', j', hi', hj', rfl, rfl⟩ :=
    exists_common hAlc hy hy' (hne hn0 hye) (hne (by omega) hy'e)
  obtain ⟨u, v, hu, hv', huv⟩ := pos_pow_rel (y := z' ^ i') (y' := z' ^ j') hi' hj'
    (by rw [← zpow_mul, ← zpow_mul, mul_comm])
  have hcop : Nat.Coprime (n + 1) (n + n + 1) := by
    rw [show n + n + 1 = n + (n + 1) by ring, Nat.coprime_add_self_right,
      Nat.coprime_self_add_left]
    exact Nat.coprime_one_left n
  exact false_of_two_mults hv (by omega) (by omega) hcop hye hy'e hu hv' huv

/-- If `w` fixes `⁅w, d⁆`, then `w ^ m d w ^ (-m) = ⁅w, d⁆ ^ m d`. -/
private lemma conj_zpow_of_fixed {w d : G} (hfix : w * ⁅w, d⁆ * w⁻¹ = ⁅w, d⁆) (m : ℤ) :
    w ^ m * d * (w ^ m)⁻¹ = ⁅w, d⁆ ^ m * d := by
  set c := ⁅w, d⁆ with hc
  have hwd : w * d * w⁻¹ = c * d := by rw [hc, commutatorElement_def]; group
  have hc' : w⁻¹ * c * w = c := by
    calc w⁻¹ * c * w = w⁻¹ * (w * c * w⁻¹) * w := by rw [hfix]
      _ = c := by group
  have hd : d = c * (w⁻¹ * d * w) := by
    calc d = w⁻¹ * (w * d * w⁻¹) * w := by group
      _ = w⁻¹ * (c * d) * w := by rw [hwd]
      _ = (w⁻¹ * c * w) * (w⁻¹ * d * w) := by group
      _ = c * (w⁻¹ * d * w) := by rw [hc']
  have hwd' : w⁻¹ * d * w = c⁻¹ * d := (inv_mul_eq_iff_eq_mul.mpr hd).symm
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    calc w ^ ((k : ℤ) + 1) * d * (w ^ ((k : ℤ) + 1))⁻¹
        = w * (w ^ (k : ℤ) * d * (w ^ (k : ℤ))⁻¹) * w⁻¹ := by
          rw [zpow_add_one, ← (Commute.self_zpow w (k : ℤ)).eq]; group
      _ = (w * c * w⁻¹) ^ (k : ℤ) * (w * d * w⁻¹) := by rw [ih, conj_zpow]; group
      _ = c ^ ((k : ℤ) + 1) * d := by rw [hfix, hwd, zpow_add_one]; group
  | pred k ih =>
    calc w ^ (-(k : ℤ) - 1) * d * (w ^ (-(k : ℤ) - 1))⁻¹
        = w⁻¹ * (w ^ (-(k : ℤ)) * d * (w ^ (-(k : ℤ)))⁻¹) * w := by
          rw [zpow_sub_one, ← (Commute.self_zpow w (-(k : ℤ))).inv_left.eq]; group
      _ = (w⁻¹ * c * w) ^ (-(k : ℤ)) * (w⁻¹ * d * w) := by
          rw [ih]
          have := conj_zpow (i := -(k : ℤ)) (a := w⁻¹) (b := c)
          rw [inv_inv] at this
          rw [this]; group
      _ = c ^ (-(k : ℤ) - 1) * d := by rw [hc', hwd', zpow_sub_one]; group

/-- The case where the derived subgroup has an element of prime order. -/
private lemma false_of_prime_order {A B : Subgroup G} (hAlc : IsLocallyCyclicSubgroup A)
    (hAtf : IsTorsionFreeSubgroup A)
    (hAc : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x) (hBc : ∀ y ∈ B, ∀ y' ∈ B, y * y' = y' * y)
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hD : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u)
    (hDB : ∀ y ∈ B, y ∈ commutator G → y = 1)
    (hA0 : ∀ x ∈ A, x ≠ 1 → ∃ d ∈ commutator G, x * d ≠ d * x)
    {u : G} (huD : u ∈ commutator G) {p : ℕ} (hp : p.Prime) (hu : orderOf u = p) : False := by
  have hDn : (commutator G).Normal := inferInstance
  -- the elements of `G'` of order dividing `p`
  let V : Subgroup G :=
    { carrier := {d | d ∈ commutator G ∧ d ^ p = 1}
      mul_mem' := fun {a b} ha hb => ⟨(commutator G).mul_mem ha.1 hb.1, by
        rw [(Commute.mul_pow (hD _ ha.1 _ hb.1) p), ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨(commutator G).one_mem, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨(commutator G).inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hVn : V.Normal := ⟨fun d hd g => ⟨hDn.conj_mem d hd.1 g, by
    rw [conj_pow, hd.2, mul_one, mul_inv_cancel]⟩⟩
  have hVD : V ≤ commutator G := fun d hd => hd.1
  have huV : u ∈ V := ⟨huD, by rw [← hu]; exact pow_orderOf_eq_one u⟩
  have hu1 : u ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hu
    exact hp.one_lt.ne hu
  obtain ⟨s, hs, hs1, b, hb, hsb⟩ := exists_mul_mem hfac hDB hVD huV hu1
  have heD : s * b ∈ commutator G := hVD hsb
  have he1 : s * b ≠ 1 := by
    intro he
    have hsB : s ∈ B := by rw [eq_inv_of_mul_eq_one_left he]; exact B.inv_mem hb
    obtain ⟨d, -, hsd⟩ := hA0 s hs hs1
    apply hsd
    obtain ⟨a', ha', b', hb', rfl⟩ := hfac d
    calc s * (a' * b') = a' * s * b' := by rw [← mul_assoc, hAc s hs a' ha']
      _ = a' * (b' * s) := by rw [mul_assoc, hBc s hsB b' hb']
      _ = a' * b' * s := by group
  -- a non-trivial element `t` of `A` fixing `e = s * b`
  have hfixpt : ∃ t ∈ A, t ≠ 1 ∧ t * (s * b) * t⁻¹ = s * b := by
    have hwD : s * (s * b) * s⁻¹ ∈ commutator G := hDn.conj_mem _ heD s
    obtain ⟨y, hy, by', hby', hw⟩ := hfac (s * (s * b) * s⁻¹)
    have key := star_comm hD (hAc s hs y hy) (hBc b hb by' hby') heD (hw ▸ hwD)
    rw [← hw] at key
    have hrel : y * (s * b) * y⁻¹ =
        (s * (s * (s * b) * s⁻¹) * s⁻¹) * (s * (s * b) * s⁻¹)⁻¹ * (s * b) := by
      calc y * (s * b) * y⁻¹ = ⁅y, s * b⁆ * (s * b) := by rw [commutatorElement_def]; group
        _ = _ := by rw [key, commutatorElement_def]
    by_cases hy1 : y = 1
    · refine ⟨s, hs, hs1, ?_⟩
      rw [hy1, one_mul, inv_one, mul_one] at hrel
      have h1 : s * (s * (s * b) * s⁻¹) * s⁻¹ = s * (s * b) * s⁻¹ := by
        exact mul_inv_eq_one.mp (mul_right_cancel ((one_mul _).trans hrel)).symm
      calc s * (s * b) * s⁻¹ = s⁻¹ * (s * (s * (s * b) * s⁻¹) * s⁻¹) * s := by group
        _ = s⁻¹ * (s * (s * b) * s⁻¹) * s := by rw [h1]
        _ = s * b := by group
    · obtain ⟨z, hz, j, i, hj, hi, hsz, hyz⟩ := exists_common hAlc hs hy hs1 hy1
      set e := s * b with he
      set c : ℤ → G := fun k => z ^ k * e * (z ^ k)⁻¹ with hc
      have hcD : ∀ k, c k ∈ commutator G := fun k => hDn.conj_mem e heD _
      have hcc : ∀ k k', c k * c k' = c k' * c k := fun k k' => hD _ (hcD k) _ (hcD k')
      have hc0 : c 0 = e := by simp [hc]
      have hcj : s * e * s⁻¹ = c j := by rw [hsz]
      have hc2j : s * (s * e * s⁻¹) * s⁻¹ = c (j + j) := by
        rw [hcj, hsz]; exact conj_zpow_conj z e j j
      have hci : y * e * y⁻¹ = c i := by rw [hyz]
      have hR : c i = c (j + j) * (c j)⁻¹ * c 0 := by
        rw [← hci, hrel, hc2j, hcj, hc0]
      have hz1 : z ≠ 1 := by
        rintro rfl
        rw [one_zpow] at hsz
        exact hs1 hsz
      have hep : e ^ p = 1 := hsb.2
      have hfin : ∀ l h : ℤ, c h ∈ Subgroup.closure (c '' Set.Ico l h) →
          ∃ t ∈ A, t ≠ 1 ∧ t * e * t⁻¹ = e := by
        intro l h hh
        obtain ⟨M, hM, hMe⟩ := recur hD heD hp.pos hep hh
        exact ⟨z ^ (M : ℤ), A.zpow_mem hz _,
          zpow_ne_one_of_torsionFree hAtf hz hz1 (by omega), hMe⟩
      have mem : ∀ {l h k : ℤ}, l ≤ k → k < h → c k ∈ Subgroup.closure (c '' Set.Ico l h) :=
        fun h1 h2 => Subgroup.subset_closure ⟨_, ⟨h1, h2⟩, rfl⟩
      have hsfix : c j = c 0 → ∃ t ∈ A, t ≠ 1 ∧ t * e * t⁻¹ = e := fun h =>
        ⟨s, hs, hs1, by rw [hcj, h, hc0]⟩
      rcases lt_or_gt_of_ne hj with hjn | hjp
      · rcases lt_trichotomy i 0 with hin | hi0 | hip
        · apply hfin (min i (j + j)) 0
          have : c 0 = c i * c j * (c (j + j))⁻¹ := by
            rw [hR]
            calc c 0 = c (j + j) * ((c j)⁻¹ * (c 0 * c j)) * (c (j + j))⁻¹ := by
                  rw [hcc 0 j, inv_mul_cancel_left, hcc (j + j) 0]; group
              _ = c (j + j) * (c j)⁻¹ * c 0 * c j * (c (j + j))⁻¹ := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem (by omega) (by omega))
            (mem (by omega) (by omega))) (Subgroup.inv_mem _ (mem (by omega) (by omega)))
        · subst hi0
          apply hsfix
          have h1 : c (j + j) = c j := by
            have := hR
            rw [hc0] at this
            have h2 := congrArg (· * e⁻¹) this
            simp only [mul_inv_cancel, mul_inv_cancel_right] at h2
            exact (mul_inv_eq_one.mp h2.symm)
          have h2 := congrArg (fun g => z ^ (-j) * g * (z ^ (-j))⁻¹) h1
          simp only [hc, conj_zpow_conj] at h2
          rwa [show -j + (j + j) = j by ring, show -j + j = 0 by ring] at h2
        · apply hfin (j + j) i
          rw [hR]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem (by omega) (by omega))
            (Subgroup.inv_mem _ (mem (by omega) (by omega)))) (mem (by omega) (by omega))
      · rcases lt_trichotomy i (j + j) with hilt | hieq | higt
        · apply hfin (min i 0) (j + j)
          have : c (j + j) = c i * c j * (c 0)⁻¹ := by
            rw [hR]
            calc c (j + j) = c (j + j) * ((c j)⁻¹ * (c 0 * c j)) * (c 0)⁻¹ := by
                  rw [hcc 0 j]; group
              _ = c (j + j) * (c j)⁻¹ * c 0 * c j * (c 0)⁻¹ := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem (by omega) (by omega))
            (mem (by omega) (by omega))) (Subgroup.inv_mem _ (mem (by omega) (by omega)))
        · subst hieq
          apply hsfix
          have := hR
          have h2 := congrArg (fun g => (c (j + j))⁻¹ * g) this
          simp only [inv_mul_cancel, mul_assoc, inv_mul_cancel_left] at h2
          exact (inv_mul_eq_one.mp h2.symm)
        · apply hfin 0 i
          rw [hR]
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (mem (by omega) (by omega))
            (Subgroup.inv_mem _ (mem (by omega) (by omega)))) (mem (by omega) (by omega))
  obtain ⟨t, ht, ht1, hte⟩ := hfixpt
  -- the centralizer of `t` in `G'`
  let F' : Subgroup G :=
    { carrier := {d | d ∈ commutator G ∧ t * d * t⁻¹ = d}
      mul_mem' := fun {a b} ha hb => ⟨(commutator G).mul_mem ha.1 hb.1, by
        calc t * (a * b) * t⁻¹ = (t * a * t⁻¹) * (t * b * t⁻¹) := by group
          _ = a * b := by rw [ha.2, hb.2]⟩
      one_mem' := ⟨(commutator G).one_mem, by group⟩
      inv_mem' := fun {a} ha => ⟨(commutator G).inv_mem ha.1, by
        calc t * a⁻¹ * t⁻¹ = (t * a * t⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [ha.2]⟩ }
  have hF'n : F'.Normal := ⟨fun d hd g => ⟨hDn.conj_mem d hd.1 g, by
    rw [conj_conj_comm hD t g hd.1, hd.2]⟩⟩
  obtain ⟨r, hr, hr1, b', hb', hrb⟩ :=
    exists_mul_mem hfac hDB (fun d hd => hd.1) (F := F') ⟨heD, hte⟩ he1
  obtain ⟨z₁, hz₁, i₁, j₁, hi₁, hj₁, rfl, rfl⟩ := exists_common hAlc ht hr ht1 hr1
  have hz₁1 : z₁ ≠ 1 := by
    rintro rfl
    exact ht1 (one_zpow _)
  set w := (z₁ ^ j₁) ^ i₁ with hw
  have hwA : w ∈ A := A.zpow_mem (A.zpow_mem hz₁ _) _
  have hw1 : w ≠ 1 := by
    rw [hw, ← zpow_mul]
    exact zpow_ne_one_of_torsionFree hAtf hz₁ hz₁1 (mul_ne_zero hj₁ hi₁)
  have hwF : ∀ g, ⁅w, g⁆ ∈ F' :=
    commutator_mem_of_mul_mem hAc hBc hfac (A.zpow_mem hr _) (B.zpow_mem hb' _)
      (mul_zpow_mem hrb i₁)
  have hwfix : ∀ d ∈ F', w * d * w⁻¹ = d := by
    intro d hd
    have hcomm : Commute (z₁ ^ i₁) d := by
      change _ * _ = _ * _
      calc z₁ ^ i₁ * d = (z₁ ^ i₁ * d * (z₁ ^ i₁)⁻¹) * z₁ ^ i₁ := by group
        _ = d * z₁ ^ i₁ := by rw [hd.2]
    have hw' : w = (z₁ ^ i₁) ^ j₁ := by rw [hw, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [hw', (hcomm.zpow_left j₁).eq, mul_inv_cancel_right]
  -- make the unipotent element act trivially modulo `V`
  obtain ⟨z₂, -, i₂, j₂, hi₂, hj₂, hwz, hsz⟩ := exists_common hAlc hwA hs hw1 hs1
  have hw'eq : w ^ j₂ = s ^ i₂ := by rw [hwz, hsz, ← zpow_mul, ← zpow_mul, mul_comm]
  have hw'V : ∀ g, ⁅w ^ j₂, g⁆ ∈ V := by
    rw [hw'eq]
    exact commutator_mem_of_mul_mem hAc hBc hfac (A.zpow_mem hs _) (B.zpow_mem hb _)
      (mul_zpow_mem hsb i₂)
  have hcent : ∀ d ∈ commutator G, (w ^ j₂) ^ (p : ℤ) * d = d * (w ^ j₂) ^ (p : ℤ) := by
    intro d hd
    have hfix : w * ⁅w, d⁆ * w⁻¹ = ⁅w, d⁆ := hwfix _ (hwF d)
    have h1 := conj_zpow_of_fixed hfix (j₂ * p)
    have h2 := conj_zpow_of_fixed hfix j₂
    have h3 : ⁅w ^ j₂, d⁆ = ⁅w, d⁆ ^ j₂ := by
      rw [commutatorElement_def, h2, mul_inv_cancel_right]
    have h4 : (⁅w, d⁆ ^ j₂) ^ p = 1 := by rw [← h3]; exact (hw'V d).2
    have h5 : (w ^ j₂) ^ (p : ℤ) * d * ((w ^ j₂) ^ (p : ℤ))⁻¹ = d := by
      rw [← zpow_mul, h1, zpow_mul, zpow_natCast, h4, one_mul]
    calc (w ^ j₂) ^ (p : ℤ) * d = ((w ^ j₂) ^ (p : ℤ) * d * ((w ^ j₂) ^ (p : ℤ))⁻¹) *
          (w ^ j₂) ^ (p : ℤ) := by group
      _ = d * (w ^ j₂) ^ (p : ℤ) := by rw [h5]
  have hne : (w ^ j₂) ^ (p : ℤ) ≠ 1 := by
    rw [← zpow_mul]
    exact zpow_ne_one_of_torsionFree hAtf hwA hw1 (mul_ne_zero hj₂ (by exact_mod_cast hp.ne_zero))
  obtain ⟨d, hd, hdne⟩ := hA0 _ (A.zpow_mem (A.zpow_mem hwA _) _) hne
  exact hdne (hcent d hd)

/-- If a nontrivial group `G = AB` has `A` locally cyclic and torsion-free and both `A` and `B`
abelian, then it is impossible that `G'` is abelian, meets `B` trivially, and is centralized by no
non-trivial element of `A` or of `B`. -/
private lemma diagonal_case [Nontrivial G] {A B : Subgroup G} (hAlc : IsLocallyCyclicSubgroup A)
    (hAtf : IsTorsionFreeSubgroup A)
    (hAc : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x) (hBc : ∀ y ∈ B, ∀ y' ∈ B, y * y' = y' * y)
    (hfac : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hD : ∀ u ∈ commutator G, ∀ v ∈ commutator G, u * v = v * u)
    (hDB : ∀ y ∈ B, y ∈ commutator G → y = 1)
    (hA0 : ∀ x ∈ A, x ≠ 1 → ∃ d ∈ commutator G, x * d ≠ d * x)
    (hB0 : ∀ y ∈ B, y ≠ 1 → ∃ d ∈ commutator G, y * d ≠ d * y) : False := by
  by_cases hinf : ∃ v ∈ commutator G, ¬IsOfFinOrder v
  · obtain ⟨v, hv, hv'⟩ := hinf
    exact false_of_not_isOfFinOrder hAlc hAc hBc hfac hD hDB hA0 hv hv'
  push Not at hinf
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hne : ∃ d ∈ commutator G, d ≠ 1 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfac g
    by_cases ha1 : a = 1
    · have hb1 : b ≠ 1 := by
        rintro rfl
        exact hg (by rw [ha1, one_mul])
      obtain ⟨d, hd, hdb⟩ := hB0 b hb hb1
      exact ⟨d, hd, by rintro rfl; simp at hdb⟩
    · obtain ⟨d, hd, hda⟩ := hA0 a ha ha1
      exact ⟨d, hd, by rintro rfl; simp at hda⟩
  obtain ⟨d, hd, hd1⟩ := hne
  have hm1 : orderOf d ≠ 1 := fun h => hd1 (orderOf_eq_one_iff.mp h)
  have hm0 : orderOf d ≠ 0 := fun h => orderOf_eq_zero_iff.mp h (hinf d hd)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  exact false_of_prime_order hAlc hAtf hAc hBc hfac hD hDB hA0 ((commutator G).pow_mem hd _) hp
    (orderOf_pow_orderOf_div hm0 hpm)

end Proof

/--
Resolved true: the Kourovka Archive records that 2.70(a) was proved by Zaitsev (1980). Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.70 (N. F. Sesekin);
resolution: D. I. Zaitsev, Algebra and Logic 19 (1980), 94-106; Ya. P. Sysak, Algebra and Logic 25
(1986), 425-433, Kourovka Archive, Problem 2.70: a) this was proved (Zaitsev); b) they were
characterized (Sysak), https://arxiv.org/abs/1401.0300v49.
-/
public theorem productLocallyCyclicHasNormalSubgroup_holds :
    productLocallyCyclicHasNormalSubgroup := by
  intro G _ _ A B hAlc hAtf hBlc _ hfac
  have hAc : ∀ x ∈ A, ∀ x' ∈ A, x * x' = x' * x := fun x hx x' hx' => by
    obtain ⟨z, -, h1, h2⟩ := hAlc x hx x' hx'
    exact comm_of_zpowers h1 h2
  have hBc : ∀ y ∈ B, ∀ y' ∈ B, y * y' = y' * y := fun y hy y' hy' => by
    obtain ⟨z, -, h1, h2⟩ := hBlc y hy y' hy'
    exact comm_of_zpowers h1 h2
  have hD := ito hAc hBc hfac
  by_cases hB0 : ∃ y ∈ B, y ≠ 1 ∧ ∀ d ∈ commutator G, y * d = d * y
  · obtain ⟨y, hy, hy1, hyc⟩ := hB0
    exact normal_of_centralizes hAc hBc hfac hy hy1 hyc
  by_cases hA0 : ∃ x ∈ A, x ≠ 1 ∧ ∀ d ∈ commutator G, x * d = d * x
  · obtain ⟨x, hx, hx1, hxc⟩ := hA0
    obtain ⟨N, hN, hN0, hNle⟩ := normal_of_centralizes hBc hAc (factor_swap hfac) hx hx1 hxc
    exact ⟨N, hN, hN0, hNle.symm⟩
  push Not at hA0 hB0
  exfalso
  refine diagonal_case hAlc hAtf hAc hBc hfac hD (fun y hy hyD => ?_) hA0 hB0
  by_contra hy1
  obtain ⟨d, hd, hne⟩ := hB0 y hy hy1
  exact hne (hD y hyD d hd)

end MathlibExt.GroupTheory.ProductLocallyCyclicTorsionFreeKourovka2Problem70Wanted
