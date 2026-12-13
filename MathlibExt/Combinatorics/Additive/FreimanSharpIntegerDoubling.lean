/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import MathlibExt.Combinatorics.AP.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.Kneser

/-!
# Freiman's sharp integer doubling theorem

Project the normalized set modulo its diameter. If its projected double is full, the
endpoint lifts bound the diameter directly. Otherwise a new stabilizer coset in the double
has enough different *integer* lifts to force at least `3k - 3` sums. Counting only projected
sums in this second case would lose the stabilizer term in Kneser's inequality.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25
(2025), A12, Theorem 5, p. 2, <https://math.colgate.edu/~integers/z12/z12.pdf#page=2>.
-/

namespace MetaMathlibExt
namespace SharpDoubling
open Finset
open scoped Pointwise

-- In [0,m] the only collision modulo m is the pair of endpoints.
private lemma projected_card {m : ℕ} [NeZero m] (A : Finset ℤ) (h0 : 0 ∈ A)
    (hm : (m : ℤ) ∈ A) (bd : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) :
    (A.image (Int.castAddHom (ZMod m))).card + 1 = A.card := by
  let φ := Int.castAddHom (ZMod m)
  let T := A.erase 0
  have zero : φ (m : ℤ) = 0 := by simp [φ]
  have incl : A.image φ = T.image φ := by
    apply Subset.antisymm _ (image_subset_image (erase_subset ..))
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    by_cases x0 : x = 0
    · subst x
      exact mem_image.mpr ⟨m, mem_erase.mpr ⟨by exact_mod_cast NeZero.ne m, hm⟩, by simpa⟩
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨x0, hx⟩)
  have inj : Set.InjOn φ (T : Set ℤ) := by
    intro x hx y hy eq
    obtain ⟨xn, xa⟩ := mem_erase.mp hx
    obtain ⟨yn, ya⟩ := mem_erase.mp hy
    have xbd := bd x xa; have ybd := bd y ya
    have e := (ZMod.intCast_eq_intCast_iff x y m).mp eq
    have step : x - 1 ≡ y - 1 [ZMOD (m : ℤ)] := e.sub (Int.ModEq.refl 1)
    change (x - 1) % (m : ℤ) = (y - 1) % m at step
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at step
    omega
  rw [incl, card_image_of_injOn inj]; exact card_erase_add_one h0

-- Remove the original copy of A from A+A. No residue disappears: shift an old lift by
-- the diameter, using twice the diameter instead if the old lift was zero.
private lemma outside_projects {m : ℕ} [NeZero m] (A : Finset ℤ) (hm : (m : ℤ) ∈ A)
    (bd : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) :
    let φ := Int.castAddHom (ZMod m)
    A.image φ + A.image φ ⊆ ((A + A) \ A).image φ := by
  intro φ
  rw [← image_add]
  intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  by_cases xa : x ∈ A
  · have pos := NeZero.pos m
    by_cases z : x = 0
    · subst x
      refine mem_image.mpr ⟨(m : ℤ) + m, mem_sdiff.mpr ⟨add_mem_add hm hm, ?_⟩, by simp [φ]⟩
      intro h; have := (bd _ h).2; omega
    · refine mem_image.mpr ⟨x + m, mem_sdiff.mpr ⟨add_mem_add xa hm, ?_⟩, by simp [φ]⟩
      intro h; have := (bd _ h).2; have := (bd x xa).1; omega
  · exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, xa⟩, rfl⟩

section Residues
variable {m : ℕ} [NeZero m]
private abbrev red := Int.castAddHom (ZMod m)
private noncomputable abbrev residueCoset (H : AddSubgroup (ZMod m)) (r : ZMod m) :=
  (H : Set (ZMod m)).toFinite.toFinset.image (r + ·)

private lemma in_cos {H : AddSubgroup (ZMod m)} {r s : ZMod m} :
    s ∈ residueCoset H r ↔ s - r ∈ H := by
  constructor
  · intro hs; obtain ⟨h, hh, rfl⟩ := mem_image.mp hs; simpa using hh
  · intro hs; exact mem_image.mpr ⟨s - r, by simpa using hs, by abel⟩

private lemma cos_card (H : AddSubgroup (ZMod m)) (r : ZMod m) :
    (residueCoset H r).card = (H : Set (ZMod m)).toFinite.toFinset.card :=
  card_image_of_injective _ (add_right_injective r)

-- If the double occupies no new coset, adding any original residue already preserves it.
-- The gcd condition then makes every residue a period.
private lemma full_of_no_new (A : Finset ℤ) (h0 : 0 ∈ A) (hg : A.gcd id = 1) :
    let B := A.image (red (m := m))
    let U := B + B
    let H := AddAction.stabilizer (ZMod m) (U : Set (ZMod m))
    U ⊆ B + (H : Set (ZMod m)).toFinite.toFinset → U = univ := by
  intro B U H incl
  have add_closed (b) (hb : b ∈ B) : U.image (b + ·) ⊆ U := by
    intro t ht; obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨a, ha, h, hh, rfl⟩ := mem_add.mp (incl hu)
    have inH : h ∈ H := by simpa using hh
    have fixed := AddAction.mem_stabilizer_iff.mp inH
    have mem : h + (b + a) ∈ h +ᵥ (U : Set (ZMod m)) :=
      ⟨b + a, add_mem_add hb ha, rfl⟩
    rw [fixed] at mem
    simpa only [Finset.mem_coe, add_assoc, add_left_comm, add_comm] using mem
  have all : AddSubgroup.closure (A : Set ℤ) ≤ H.comap red := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    let b := red (m := m) x
    have eq := eq_of_subset_of_card_le (add_closed b (mem_image_of_mem _ hx))
      (card_image_of_injective U (add_right_injective b)).ge
    apply AddAction.mem_stabilizer_iff.mpr
    exact_mod_cast congrArg (fun T : Finset (ZMod m) => (T : Set (ZMod m))) eq
  rw [Int.closure_eq_zmultiples_finsetGcd, hg, Int.zmultiples_one] at all
  have z : 0 ∈ B := mem_image.mpr ⟨0, h0, map_zero _⟩
  apply eq_univ_of_forall
  intro t; obtain ⟨x, rfl⟩ := ZMod.intCast_surjective t
  have hx : red x ∈ H := all (show x ∈ (⊤ : AddSubgroup ℤ) from trivial)
  have fixed := AddAction.mem_stabilizer_iff.mp hx
  have mem : (red (m := m) x + 0 : ZMod m) ∈ red (m := m) x +ᵥ (U : Set (ZMod m)) :=
    ⟨0, by simpa using add_mem_add z z, rfl⟩
  rw [fixed] at mem; simpa [red] using mem

-- In an occupied coset, each residue is represented by A or is one of the global holes
-- of its saturation. This bounds the loss in counting the two input slices below.
private lemma count_slice (A : Finset ℤ) (H : AddSubgroup (ZMod m)) {r : ZMod m}
    (hr : r ∈ A.image red) :
    let B := A.image red
    let K := (H : Set (ZMod m)).toFinite.toFinset
    K.card + B.card ≤ (A.filter fun x => red x ∈ residueCoset H r).card + (B + K).card := by
  intro B K
  let X := A.filter fun x => red x ∈ residueCoset H r
  have sub : residueCoset H r ⊆ X.image red ∪ ((B + K) \ B) := by
    intro u hu
    by_cases h : u ∈ B
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ha, hu⟩))
    · obtain ⟨h', hh, rfl⟩ := mem_image.mp hu
      exact mem_union_right _ (mem_sdiff.mpr ⟨add_mem_add hr hh, h⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [cos_card] at le
  have fill := card_sdiff_add_card_eq_card (subset_add_left B (show 0 ∈ K by simp [K]))
  change K.card ≤ (X.image red).card + ((B + K) \ B).card at le
  have im := card_image_le (s := X) (f := red (m := m))
  change K.card + B.card ≤ X.card + (B + K).card; omega

end Residues

-- If there is a sum in a new coset, count all integer sums of its two input slices,
-- and retain one integer representative for each residue outside that coset.
private lemma sparse_double {m : ℕ} [NeZero m] (A : Finset ℤ) (h0 : 0 ∈ A)
    (B : Finset (ZMod m)) (hB : B = A.image red) (N : Finset ℤ) (hN : N = (A + A) \ A)
    (repr : B + B ⊆ N.image red) :
    let U := B + B
    let H := AddAction.stabilizer (ZMod m) (U : Set (ZMod m))
    let K := (H : Set (ZMod m)).toFinite.toFinset
    ¬ U ⊆ B + K → 2 * B.card ≤ N.card + 1 := by
  intro U H K missing
  obtain ⟨t, ht, fresh⟩ := not_subset.mp missing
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_add.mp ht
  let pieces (u : ZMod m) := A.filter fun x => red x ∈ residueCoset H u
  let W := pieces r + pieces s
  let D := residueCoset H (r + s)
  have sums {z : ℤ} (hz : z ∈ W) : z ∈ A + A ∧ red z ∈ D := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    obtain ⟨xa, xc⟩ := mem_filter.mp hx; obtain ⟨ya, yc⟩ := mem_filter.mp hy
    refine ⟨add_mem_add xa ya, in_cos.mpr ?_⟩
    rw [map_add, show red x + red y - (r + s) = (red x - r) + (red y - s) by abel]
    exact H.add_mem (in_cos.mp xc) (in_cos.mp yc)
  have inside : W ⊆ N := by
    intro z hz; obtain ⟨za, zd⟩ := sums hz
    rw [hN]; refine mem_sdiff.mpr ⟨za, fun h => fresh ?_⟩
    have zr : red z ∈ B := hB ▸ mem_image_of_mem _ h
    have diff : r + s - red z ∈ H := by simpa using H.neg_mem (in_cos.mp zd)
    exact mem_add.mpr ⟨red z, zr, r + s - red z, by simpa [K] using diff, by abel⟩
  have outside : U \ D ⊆ (N \ W).image red := by
    intro u hu; obtain ⟨uu, ud⟩ := mem_sdiff.mp hu
    obtain ⟨x, xn, rfl⟩ := mem_image.mp (repr uu)
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨xn, fun h => ud (sums h).2⟩, rfl⟩
  have out := (card_le_card outside).trans card_image_le
  have split := card_sdiff_add_card_eq_card inside
  have cover := card_le_card_sdiff_add_card (s := U) (t := D)
  change U.card ≤ (U \ D).card + (residueCoset H (r + s)).card at cover
  rw [cos_card] at cover
  change U.card ≤ (U \ D).card + K.card at cover
  have rebalance : U.card + W.card ≤ N.card + K.card := by omega
  have slice_bound (u) (hu : u ∈ B) : K.card + B.card ≤ (pieces u).card + (B + K).card := by
    subst B; exact count_slice A H hu
  have present (u) (hu : u ∈ B) : (pieces u).Nonempty := by
    rw [hB] at hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact ⟨x, mem_filter.mpr ⟨hx, in_cos.mpr (by simp)⟩⟩
  have xy := cauchy_davenport_of_isAddTorsionFree (present r hr) (present s hs)
  change (pieces r).card + (pieces s).card - 1 ≤ W.card at xy
  have sat : ((B + K : Finset _) : Set (ZMod m)) = (B : Set _) + (H : Set _) := by simp [K]
  have bn : B.Nonempty := ⟨0, hB ▸ mem_image.mpr ⟨0, h0, map_zero _⟩⟩
  have kn := add_kneser bn bn
  change ((B : Set (ZMod m)) + (H : Set (ZMod m))).ncard +
    ((B : Set (ZMod m)) + (H : Set (ZMod m))).ncard ≤ U.card + Nat.card H at kn
  rw [← sat, Set.ncard_coe_finset] at kn
  have hc : Nat.card H = K.card :=
    (Nat.card_coe_set_eq (H : Set (ZMod m))).trans (Set.ncard_eq_toFinset_card _)
  rw [hc] at kn; have xr := slice_bound r hr; have ys := slice_bound s hs; omega

-- Under the small-doubling hypothesis, the sparse alternative is impossible.
private lemma diameter_le (A : Finset ℤ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (nonneg : ∀ a ∈ A, 0 ≤ a) (hg : A.gcd id = 1) (b : ℕ)
    (size : (A + A).card = 2 * A.card - 1 + b) (small : (A + A).card ≤ 3 * A.card - 4) :
    (A.max' ⟨0, h0⟩).toNat + 1 ≤ A.card + b := by
  let m := (A.max' ⟨0, h0⟩).toNat
  have eq : (m : ℤ) = A.max' ⟨0, h0⟩ := Int.toNat_of_nonneg (A.le_max' 0 h0)
  have bd (x) (hx : x ∈ A) : 0 ≤ x ∧ x ≤ m := ⟨nonneg x hx, eq ▸ A.le_max' x hx⟩
  have pos : m ≠ 0 := by
    intro z
    have incl : A ⊆ {0} := fun x hx => mem_singleton.mpr (by have := bd x hx; omega)
    have le := card_le_card incl; simp only [card_singleton] at le; omega
  let : NeZero m := ⟨pos⟩
  let B := A.image (red (m := m))
  let N := (A + A) \ A
  have last : (m : ℤ) ∈ A := eq ▸ A.max'_mem _
  have bc : B.card + 1 = A.card := projected_card A h0 last bd
  have nc : N.card + A.card = (A + A).card := card_sdiff_add_card_eq_card (subset_add_left A h0)
  have repr : B + B ⊆ N.image red := outside_projects A last bd
  have full : B + B = univ := by
    apply full_of_no_new A h0 hg
    by_contra miss
    have many := sparse_double A h0 B rfl N rfl repr miss
    omega
  have le := (card_le_card repr).trans card_image_le
  rw [full, card_univ, ZMod.card] at le
  change m + 1 ≤ A.card + b; omega

end SharpDoubling
open Finset
open scoped Pointwise

/-- **Freiman's $3k - 4$ theorem.** Let $A$ be a finite set of integers with $|A| = k \ge 3$,
$\min A = 0$ and $\gcd(A) = 1$, and let $b$ be a natural number. If
$|2A| = 2k - 1 + b \le 3k - 4$, where $2A = \{a + a' : a, a' \in A\}$, then $A$ is contained in
an arithmetic progression of length at most $k + b$.

Since $|2A| \ge 2k - 1$ always, taking $b$ to be a natural number loses nothing.

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 5 (Freiman's `3k - 4` theorem) (`integers-2025-A12-thm-5`). -/
public theorem freiman_three_k_sub_four (A : Finset ℤ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) (hgcd : A.gcd id = 1) (b : ℕ)
    (hcard : (2 • A).card = 2 * A.card - 1 + b) (hb : 2 * A.card - 1 + b ≤ 3 * A.card - 4) :
    ∃ (P : Set ℤ) (l : ℕ), l ≤ A.card + b ∧ P.IsAPOfLength l ∧ (A : Set ℤ) ⊆ P := by
  have size : (A + A).card = 2 * A.card - 1 + b := by simpa only [two_nsmul] using hcard
  let m := (A.max' ⟨0, h0⟩).toNat
  have span : m + 1 ≤ A.card + b :=
    SharpDoubling.diameter_le A hk h0 hnonneg hgcd b size (size ▸ hb)
  let I := Icc (0 : ℤ) (m : ℤ)
  refine ⟨(I : Set ℤ), m + 1, span, ⟨0, 1, ?_, ?_⟩, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    change (Fintype.card I : ℕ∞) = ↑(m + 1)
    rw [Fintype.card_coe, Int.card_Icc]; norm_num
  · ext z
    change z ∈ Icc (0 : ℤ) m ↔ ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < ↑(m + 1)), 0 + n • (1 : ℤ) = z
    rw [mem_Icc]
    constructor
    · rintro ⟨lo, hi⟩; refine ⟨z.toNat, by exact_mod_cast (show z.toNat < m + 1 by omega), ?_⟩
      simp [Int.toNat_of_nonneg lo]
    · rintro ⟨n, hn, rfl⟩; have hn' : n < m + 1 := by exact_mod_cast hn
      simp only [nsmul_eq_mul, mul_one, zero_add]; omega
  · intro z hz; exact mem_Icc.mpr ⟨hnonneg z hz, by have := A.le_max' z hz; dsimp [m]; omega⟩

end MetaMathlibExt
