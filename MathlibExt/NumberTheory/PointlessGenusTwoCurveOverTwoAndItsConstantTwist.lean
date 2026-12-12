/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A pointless genus-two Artin–Schreier curve and its constant twist
-/

namespace ArtinSchreierCurve
open Polynomial
private abbrev g {K : Type*} [Field K] (x : K) :=
  x ^ 3 + x + 1

private abbrev h {K : Type*} [Field K] (x : K) :=
  x * (x + 1)

private abbrev asVal {K : Type*} [Field K] (y : K) :=
  y ^ 2 + y

private abbrev affine {K : Type*} [Field K] (c x Y : K) :=
  Y ^ 2 + g x * Y = c * (g x) ^ 2 + h x * g x

private abbrev model (K : Type*) [Field K] (c : K) :=
  Sum { p : K × K // affine c p.1 p.2 } { y : K // asVal y = c }

private lemma nonpole {K : Type*} [Field K] {x : K} (n : g x ≠ 0) (c y : K) :
    affine c x (g x * y) ↔ asVal y = c + h x / g x := by
  let t := g x; let h' := h x
  change (t * y) ^ 2 + t * (t * y) = c * t ^ 2 + h' * t ↔ y ^ 2 + y = c + h' / t
  have nz : t ≠ 0 := n; conv_rhs => rw [← sub_eq_iff_eq_add', eq_div_iff nz]
  constructor
  · intro e; apply mul_left_cancel₀ nz; linear_combination e
  · intro e; linear_combination t * e

private lemma pole {K : Type*} [Field K] (c x Y : K) (z : g x = 0) :
    affine c x Y ↔ Y = 0 := by simp [affine, z]

private lemma poles {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K] :
    let d : K[X] := X ^ 3 + X + 1
    d.Separable ∧
      Fintype.card (d.rootSet K) = 3 ∧ ∀ x : K, g x = 0 → h x ≠ 0 ∧ x ^ 2 + 1 ≠ 0 := by
  intro d
  have D : d.derivative = X ^ 2 + 1 := by
    change (X ^ 3 + X + 1 : K[X]).derivative = _
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one,
      add_zero]
    change C (3 : K) * X ^ 2 + 1 = X ^ 2 + 1
    rw [show (3 : K) = 1 by linear_combination CharP.cast_eq_zero K 2, map_one, one_mul]
  have relation : d - X * d.derivative = 1 := by rw [D]; dsimp [d]; ring
  have sep : d.Separable := ⟨1, -X, by linear_combination relation⟩
  refine
    ⟨sep,
      (card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)).trans
        (by dsimp [d]; compute_degree!),
      ?_⟩
  intro x hx; constructor
  · apply mul_ne_zero
    · rintro rfl; simp [g] at hx
    · intro eq; have one : x = -1 := eq_neg_of_add_eq_zero_left eq; rw [one] at hx
      dsimp [g] at hx; norm_num at hx
  · intro eq; have e := (show g x - x * (x ^ 2 + 1) = 1 by dsimp [g]; ring)
    rw [eq, hx, mul_zero, sub_zero] at e; exact zero_ne_one e

private noncomputable def fiber {K : Type*} [Field K] [Fintype K] (c x : K) : Finset K :=
  by classical exact Finset.univ.filter (affine c x)

private noncomputable def infinity {K : Type*} [Field K] [Fintype K] (c : K) : Finset K :=
  by classical exact Finset.univ.filter (fun y => asVal y = c)

private lemma countModel {K : Type*} [Field K] [Fintype K] (c : K) :
    Nat.card (model K c) = (∑ x : K, (fiber c x).card) + (infinity c).card := by
  classical
  let e : { p : K × K // affine c p.1 p.2 } ≃ Σ x : K, ↥(fiber c x) :=
    {
      toFun := fun ⟨p, hp⟩ =>
        ⟨p.1, ⟨p.2, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩⟩,
      invFun := fun ⟨x, y⟩ => ⟨(x, y.val), (Finset.mem_filter.mp y.prop).2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  change Nat.card (_ ⊕ _) = _
  rw [Nat.card_sum, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, infinity]

private lemma atTwo {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (card : Fintype.card K = 2) : Nat.card (model K 1) = 0 ∧ Nat.card (model K 0) = 6 := by
  classical
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have sq (y : K) : y ^ 2 = y := by simpa only [card] using FiniteField.pow_card y
  have zero (y : K) : asVal y = 0 := by dsimp [asVal]; rw [sq]; linear_combination y * ch
  have all (x : K) : x = 0 ∨ x = 1 :=
    (mul_eq_zero.mp (show x * (x - 1) = 0 by linear_combination sq x)).imp_right
      sub_eq_zero.mp
  have one (c x : K) : fiber c x = infinity c := by
    ext y
    rcases all x with rfl | rfl <;>
      simp [fiber, infinity, g, h, affine, asVal,
        show (1 : K) + 1 = 0 by linear_combination ch]
  have iz : infinity (0 : K) = Finset.univ := by ext; simp [infinity, zero]
  have io : infinity (1 : K) = ∅ := by ext; simp [infinity, zero]
  rw [countModel, countModel]; simp [one, iz, io, card]

private lemma atFour {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (card : Fintype.card K = 4) (c : K) (cc : c = 0 ∨ c = 1) : Nat.card (model K c) = 6 := by
  classical
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have neg (x : K) : -x = x := by linear_combination -x * ch
  have cube (x : K) (ne : x ≠ 0) : x ^ 3 = 1 := by
    simpa only [card] using FiniteField.pow_card_sub_one_eq_one x ne
  have kernel (y : K) : asVal y = 0 ↔ y = 0 ∨ y = 1 := by
    rw [show asVal y = y * (y - 1) by dsimp [asVal]; linear_combination y * ch,
      mul_eq_zero, sub_eq_zero]
  have values (y : K) : asVal y = 0 ∨ asVal y = 1 := by
    have four : y ^ 4 = y := by simpa only [card] using FiniteField.pow_card y
    exact
      (mul_eq_zero.mp
            (show asVal y * (asVal y - 1) = 0 by
              dsimp [asVal]
              linear_combination four + y ^ 3 * ch)).imp_right
        sub_eq_zero.mp
  have ic : (infinity c).card = 2 := by
    rcases cc with rfl | rfl
    · have eq : infinity (0 : K) = {0, 1} := by ext y; simp [infinity, kernel]
      rw [eq, Finset.card_pair zero_ne_one]
    · have eq : infinity (1 : K) = Finset.univ \ {0, 1} := by
        ext y
        simp only [infinity, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact
          ⟨fun h z => zero_ne_one (((kernel y).mpr z).symm.trans h), fun h =>
            (values y).resolve_left (fun z => h ((kernel y).mp z))⟩
      rw [eq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_pair zero_ne_one, Finset.card_univ, card]
  have small (x : K) (mem : x = 0 ∨ x = 1) : fiber c x = infinity c := by
    rcases mem with rfl | rfl <;> ext y <;>
      simp [fiber, infinity, affine, g, h, asVal,
        show (1 : K) + 1 = 0 by linear_combination ch]
  have large (x : K) (ne : x ≠ 0) (n1 : x ≠ 1) : fiber c x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr; intro Y mem
    have ge : g x = x := by dsimp [g]; rw [cube _ ne]; linear_combination ch
    have hx : h x = 1 := by
      have e := (values x).resolve_left (fun z => ((kernel x).mp z).elim ne n1)
      dsimp [asVal] at e; dsimp [h]; linear_combination e
    have eq : asVal (Y / x) = c + x⁻¹ := by
      have cancel : x * (Y / x) = Y := by rw [mul_comm, div_mul_cancel₀ _ ne]
      have e := (nonpole (x := x) (ge.symm ▸ ne) c (Y / x)).mp (by
        rw [ge, cancel]; exact (Finset.mem_filter.mp mem).2)
      simpa [hx, ge] using e
    have nz : x⁻¹ ≠ 0 := inv_ne_zero ne; have n : x⁻¹ ≠ 1 := by simpa using n1
    rcases values (Y / x) with e | e <;> rcases cc with rfl | rfl <;> rw [e] at eq <;>
      first
      | exact nz (by linear_combination -eq)
      | exact n (by linear_combination -eq)
      | exact n (by linear_combination -eq - ch)
  rw [countModel]
  have prof (x : K) : (fiber c x).card = if x ∈ ({0, 1} : Finset K) then 2 else 0 := by
    split_ifs with h
    · exact (congrArg Finset.card (small x (by simpa using h))).trans ic
    · have n := show ¬(x = 0 ∨ x = 1) from by simpa using h
      rw [large x (fun e => n (Or.inl e)) (fun e => n (Or.inr e)), Finset.card_empty]
  simp only [prof, ic, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.card_pair zero_ne_one, nsmul_eq_mul]
  decide

private lemma rootsEight {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (card : Fintype.card K = 8) :
    letI := Classical.decEq K
    (Finset.univ.filter (fun x : K => g x = 0)).card = 3 := by
  classical
  let d : K[X] := X ^ 3 + X + 1; let e : K[X] := X ^ 3 + X ^ 2 + 1
  have ch : (2 : K[X]) = 0 := CharP.cast_eq_zero _ 2
  have factor : (X ^ 8 - X : K[X]) = d * (X * (X + 1) * e) := by
    dsimp [d, e]
    linear_combination -(X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X) * ch
  have spl : (X ^ 8 - X : K[X]).Splits := by
    simpa only [Nat.card_eq_fintype_card, card] using
      Polynomial.splits_X_pow_nat_card_sub_X (K := K)
  have dv : d ∣ (X ^ 8 - X) := ⟨_, factor⟩
  have nd : (X ^ 8 - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero (by decide : 1 < 8)
  have sep : d.Separable := (galois_poly_separable 2 8 (by decide) (K := K)).of_dvd dv
  have deg : d.natDegree = 3 := by dsimp [d]; compute_degree!
  have dn : d ≠ 0 := fun e => by rw [e, natDegree_zero] at deg; contradiction
  have size :=
    Polynomial.card_rootSet_eq_natDegree sep
      (by simpa only [Algebra.algebraMap_self, Polynomial.map_id] using spl.of_dvd nd dv :
        (d.map (algebraMap K K)).Splits)
  have same : (Finset.univ.filter fun x : K => g x = 0) = (d.rootSet K).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Polynomial.mem_rootSet_of_ne dn]
    simp [d, g]
  rw [same, Set.toFinset_card, size, deg]

private lemma atEight {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (card : Fintype.card K = 8) (c : K) (hc : c = 0 ∨ c = 1) : Nat.card (model K c) = 9 := by
  classical
  let A : Finset K := {0, 1}; let B := Finset.univ.filter (fun x : K => g x = 0)
  let C := Finset.univ \ (A ∪ B)
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have one : (1 : K) + 1 = 0 := by linear_combination ch
  have frob (x : K) : x ^ 8 = x := by simpa only [card] using FiniteField.pow_card x
  have zz (y : K) : asVal y = 0 ↔ y = 0 ∨ y = 1 := by
    rw [show asVal y = y * (y - 1) by dsimp [asVal]; linear_combination y * ch,
      mul_eq_zero, sub_eq_zero]
  have no (y : K) : asVal y ≠ 1 := by
    intro h
    have e : y ^ 3 = 1 := by
      dsimp [asVal] at h
      linear_combination (y - 1) * h + (y - 1) * ch
    have f := frob y
    rw [show y ^ 8 = y ^ 3 * y ^ 3 * y ^ 2 by
    ring, e, one_mul, one_mul] at f
    dsimp [asVal] at h; have t : (1 : K) = 0 := by linear_combination -h + f + y * ch
    exact one_ne_zero t
  have iz : infinity (0 : K) = A := by ext; simp [A, infinity, zz]
  have io : infinity (1 : K) = ∅ := by ext; simp [infinity, no]
  have asize : A.card = 2 := Finset.card_pair zero_ne_one
  have bsize : B.card = 3 := rootsEight card
  have unitg (x : K) (ha : x ∈ A) : g x = 1 ∧ h x = 0 := by
    rcases (show x = 0 ∨ x = 1 by simpa [A] using ha) with rfl | rfl <;> simp [g, h, one]
  have dis : Disjoint A B :=
    Finset.disjoint_left.mpr
      (fun x a b => one_ne_zero (((unitg x a).1).symm.trans (Finset.mem_filter.mp b).2))
  have csize : C.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint dis, asize, bsize, Finset.card_univ, card]
  have af (x : K) (a : x ∈ A) : fiber c x = infinity c := by
    obtain ⟨u, v⟩ := unitg x a
    ext; simp [fiber, infinity, affine, asVal, u, v]
  have bf (x : K) (b : x ∈ B) : fiber c x = {0} := by
    ext y
    simp [fiber, pole c x y (Finset.mem_filter.mp b).2]
  have cf (x : K) (q : x ∈ C) : (fiber c x).card = (infinity (c + 1)).card := by
    have nx := (Finset.mem_sdiff.mp q).2
    have nz : g x ≠ 0 := fun z =>
      nx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z⟩))
    have s : ¬(x = 0 ∨ x = 1) := fun z =>
      nx (Finset.mem_union_left _ (by simpa [A] using z))
    have fac : x * (x - 1) * g x * (x ^ 3 + x ^ 2 + 1) = 0 := by
      dsimp [g]
      linear_combination frob x + (x ^ 5 - x ^ 4) * ch
    have other : x ^ 3 + x ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp fac).resolve_left
        (mul_ne_zero
          (mul_ne_zero (fun z => s (Or.inl z)) (sub_ne_zero.mpr fun z => s (Or.inr z)))
          nz)
    have rg : h x = g x := by dsimp [g, h]; linear_combination -other + x ^ 2 * ch
    let scale : K ≃ K := Equiv.mulLeft₀ (g x) nz
    have image : (infinity (c + 1)).map scale.toEmbedding = fiber c x := by
      ext Y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, infinity,
        fiber]
      constructor
      · rintro ⟨y, eq, rfl⟩; apply (nonpole nz c y).mpr; rwa [rg, div_self nz]
      · intro eq; have id : g x * (Y / g x) = Y := by rw [mul_comm, div_mul_cancel₀ _ nz]
        refine ⟨Y / g x, ?_, id⟩; have h := (nonpole nz c (Y / g x)).mp (by rwa [id])
        rwa [rg, div_self nz] at h
    rw [← image, Finset.card_map]
  have parts : A ∪ B ∪ C = Finset.univ := by ext; simp [C]
  have last : Disjoint (A ∪ B) C :=
    Finset.disjoint_left.mpr (fun _ h q => (Finset.mem_sdiff.mp q).2 h)
  rw [countModel, ← parts, Finset.sum_union last, Finset.sum_union dis]
  rw [Finset.sum_congr rfl (fun x hx => congrArg Finset.card (af x hx)),
    Finset.sum_congr rfl
      (fun x hx => (congrArg Finset.card (bf x hx)).trans (Finset.card_singleton _)),
    Finset.sum_congr rfl cf]
  simp only [Finset.sum_const, nsmul_eq_mul, asize, bsize, csize]
  rcases hc with rfl | rfl <;> simp [iz, io, one, asize]

private lemma shift {K : Type*} [Field K] [CharP K 2] (r : K) (hr : asVal r = 1)
    (x Y : K) : affine 1 x Y ↔ affine 0 x (Y + g x * r) := by
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2; dsimp only [affine, asVal] at *
  constructor <;> intro e
  · linear_combination e + (g x) ^ 2 * hr + (Y * g x * r + (g x) ^ 2) * ch
  · linear_combination e - (g x) ^ 2 * hr - (Y * g x * r + (g x) ^ 2) * ch

private lemma zeta (a b a' b' : ℤ) (first : 3 - a = 0) (second : 5 - (a ^ 2 - 2 * b) = 6)
    (first' : 3 - a' = 6) (second' : 5 - ((a') ^ 2 - 2 * b') = 6) :
    let p (s t : ℤ) : ℤ[X] := 1 - C s * X + C t * X ^ 2 - C (2 * s) * X ^ 3 + 4 * X ^ 4
    p a b = 1 - 3 * X + 5 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 ∧
      p a' b' = (p a b).comp (-X) ∧ (p a b).eval 1 = 1 ∧ (p a' b').eval 1 = 19 := by
  intro p; have s : a = 3 := by omega
  have s' : a' = -3 := by omega
  subst a; subst a'; norm_num at second second'; have t : b = 5 := by omega
  have t' : b' = 5 := by omega
  subst b; subst b'; norm_num [p, add_comp, sub_comp, mul_comp, pow_comp]; ring

private lemma divisor {A : Type*} (degree : A → ℕ) (B : ℕ → ℕ)
    (finiteCount : ∀ d, B d = Nat.card { a : A // degree a = d })
    (pos : ∀ a, 0 < degree a) (n : B 1 = 0) (d2 : B 1 + 2 * B 2 = 6)
    (d3 : B 1 + 3 * B 3 = 9) (fin : Finite { a : A // degree a = 1 }) :
    B 2 = 3 ∧
      B 3 = 3 ∧
        (∃ D : A →₀ ℤ, D.sum (fun a m => m * (degree a : ℤ)) = 1) ∧
          ¬∃ D : A →₀ ℕ, D.sum (fun a m => m * degree a) = 1 := by
  classical
  have v : B 2 = 3 := by omega
  have w : B 3 = 3 := by omega
  have non (j : ℕ) (z : B j = 3) : Nonempty { a : A // degree a = j } :=
    (Nat.card_pos_iff.mp
        (show 0 < Nat.card { a : A // degree a = j } by rw [← finiteCount, z]; decide)).1
  obtain ⟨⟨a, ha⟩⟩ := non _ v; obtain ⟨⟨b, hb⟩⟩ := non _ w
  have bound (s : A) : 2 ≤ degree s := by
    have one : degree s ≠ 1 := by
      intro z
      have ne : Nonempty { a : A // degree a = 1 } := ⟨⟨s, z⟩⟩
      have sz := Nat.card_pos (α := { a : A // degree a = 1 })
      rw [← finiteCount, n] at sz; omega
    have := pos s; omega
  refine ⟨v, w, ⟨Finsupp.single b 1 + Finsupp.single a (-1), ?_⟩, ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul ..)]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), ha, hb]
    norm_num
  · rintro ⟨D, hD⟩
    obtain ⟨a, mem⟩ :=
      Finset.nonempty_of_sum_ne_zero (show D.sum (fun a m => m * degree a) ≠ 0 by omega)
    have ne := Finsupp.mem_support_iff.mp mem
    have le :=
      Finset.single_le_sum
        (fun (j : A) (_hj : j ∈ D.support) => Nat.zero_le (D j * degree j)) mem
    change D a * degree a ≤ D.sum (fun j m => m * degree j) at le
    have low := Nat.mul_le_mul (show 1 ≤ D a by omega) (bound a); omega

private lemma lower (q g n : ℕ) (hq : 2 ≤ q) (hg : g ≤ 1)
    (hw : (q : ℝ) + 1 - 2 * g * Real.sqrt q ≤ n) : 0 < n := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
  have pos : 1 < Real.sqrt q := by
    nlinarith [Real.sqrt_nonneg (q : ℝ), (show (2 : ℝ) ≤ q by exact_mod_cast hq)]
  have hi : (g : ℝ) ≤ 1 := by exact_mod_cast hg
  have a := mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg (q : ℝ)); by_contra! z
  have zn : n = 0 := by omega
  rw [zn, Nat.cast_zero] at hw; nlinarith [sq_pos_of_pos (sub_pos.mpr pos)]

/-- **A pointless genus-two curve over two elements and its constant twist.** Consider
$y^2+y=1+x(x+1)/(x^3+x+1)$ and the twist obtained by adding one. The cubic
denominator has three distinct geometric roots and the numerator vanishes at none.
The right side is regular at infinity. Use the smooth Artin–Schreier completion:
a simple pole contributes one point, and infinity has the fiber given by the
constant term there. The genus formula for the three simple poles gives genus
two. The respective point counts over fields of size two, four and eight are
$(0,6,9)$ and $(6,6,9)$. The Hasse–Weil bound rules out a pointless nice curve
of genus zero or one over any finite field.

For the zeta and divisor conclusions, assume the genus-two functional equation,
the first two Newton point-count identities, and the Jacobian order formula given
by evaluating the numerator at one. The two numerators are related by replacing
$T$ by $-T$; the first is $1-3T+5T^2-6T^3+4T^4$. The rational Jacobian orders
are one and nineteen. Use the closed-point orbit count in degrees one, two and
three. On the first curve there are three closed points of each of degrees two
and three; their difference gives a rational divisor of degree one, whereas no
effective rational divisor has degree one. Since degree-one classes form a torsor
under the rational Jacobian once nonempty, the resulting class is unique.

Source: Bjorn Poonen, [*Rational Points on Varieties*](https://math.mit.edu/~poonen/papers/Qpoints.pdf),
Exercise 7.1, p. 225; §§7.2–7.4, pp. 206–210; Exercises 2.13–2.14, p. 54.
This curve, its twist and their arithmetic give an explicit example. -/
public theorem pointless_genus_two_curve_over_two_and_its_constant_twist :
    let M (K : Type) [Field K] (c : K) :=
      Sum
        { p : K × K //
          let d := p.1 ^ 3 + p.1 + 1
          p.2 ^ 2 + d * p.2 = c * d ^ 2 + p.1 * (p.1 + 1) * d }
        { y : K // y ^ 2 + y = c }
    (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K],
        let d : K[X] := X ^ 3 + X + 1
        d.Separable ∧
          Fintype.card (d.rootSet K) = 3 ∧
            (∀ x : K, x ^ 3 + x + 1 = 0 → x * (x + 1) ≠ 0 ∧ x ^ 2 + 1 ≠ 0) ∧
              (∀ g : ℕ, g + 1 = Fintype.card (d.rootSet K) → g = 2)) ∧
      (∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
          (Fintype.card K = 2 → Nat.card (M K 1) = 0 ∧ Nat.card (M K 0) = 6) ∧
            (Fintype.card K = 4 → Nat.card (M K 1) = 6 ∧ Nat.card (M K 0) = 6) ∧
              (Fintype.card K = 8 → Nat.card (M K 1) = 9 ∧ Nat.card (M K 0) = 9)) ∧
        (∀ (K : Type) [Field K] [CharP K 2] (r x Y : K),
            let d := x ^ 3 + x + 1
            r ^ 2 + r = 1 →
              (Y ^ 2 + d * Y = 1 * d ^ 2 + x * (x + 1) * d ↔
                (Y + d * r) ^ 2 + d * (Y + d * r) = 0 * d ^ 2 + x * (x + 1) * d)) ∧
          (∀ q g n : ℕ, 2 ≤ q → g ≤ 1 → (q : ℝ) + 1 - 2 * g * Real.sqrt q ≤ n → 0 < n) ∧
            (∀ a b a' b' : ℤ,
                3 - a = 0 →
                  5 - (a ^ 2 - 2 * b) = 6 →
                    3 - a' = 6 →
                      5 - ((a') ^ 2 - 2 * b') = 6 →
                        let p (s t : ℤ) : ℤ[X] :=
                          1 - C s * X + C t * X ^ 2 - C (2 * s) * X ^ 3 + 4 * X ^ 4
                        p a b = 1 - 3 * X + 5 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 ∧
                          p a' b' = (p a b).comp (-X) ∧
                            (p a b).eval 1 = 1 ∧ (p a' b').eval 1 = 19) ∧
              (∀ (A : Type) (degree : A → ℕ) (B : ℕ → ℕ),
                  (∀ d, B d = Nat.card { a : A // degree a = d }) →
                    (∀ a, 0 < degree a) →
                      B 1 = 0 →
                        B 1 + 2 * B 2 = 6 →
                          B 1 + 3 * B 3 = 9 →
                            Finite { a : A // degree a = 1 } →
                              B 2 = 3 ∧
                                B 3 = 3 ∧
                                  (∃ D : A →₀ ℤ,
                                      D.sum (fun a m => m * (degree a : ℤ)) = 1) ∧
                                    ¬∃ D : A →₀ ℕ, D.sum (fun a m => m * degree a) = 1) ∧
                (∀ (J T : Type), Nat.card J = 1 → (T ≃ J) → Nat.card T = 1) := by
  intro M
  refine
    ⟨?_, ?_, fun _ _ _ r x Y hr => shift r hr x Y, lower, zeta, fun _ => divisor,
      fun _ _ n e => (Nat.card_congr e).trans n⟩
  · intro K _ _ _; obtain ⟨s, n, h⟩ := poles (K := K)
    exact ⟨s, n, h, fun g eq => by omega⟩
  · intro K _ _ _
    exact
      ⟨atTwo, fun n => ⟨atFour n 1 (Or.inr rfl), atFour n 0 (Or.inl rfl)⟩, fun n =>
        ⟨atEight n 1 (Or.inr rfl), atEight n 0 (Or.inl rfl)⟩⟩


end ArtinSchreierCurve
