/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Pure.Qubit
public import QuantumInfo.States.Pure.Braket
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Powerset

/-!
# Closest product states to a qubit Dicke state

## i. Computational basis and phases

A subset of the sites records where a computational basis string is zero. The Dicke ket
is uniform on a single cardinality layer. Taking absolute values of local amplitudes
bounds the product overlap by a nonnegative coefficient of a polynomial.

## ii. Pairwise averaging and the maximizing product

Averaging two local angles does not decrease that coefficient. A maximizer minimizing
the sum of squared angles must therefore have all angles equal. The remaining binomial
expression is maximized at zero-bit probability equal to the fraction of zero sites.
-/

noncomputable section
open Finset Polynomial Real
namespace PhyslibExt.QuantumInfo.DickeProductOverlap

variable {n : ℕ}
/-- Polynomial of one local factor, with the exponent counting zero bits. -/
private def lin (u : ℝ) : ℝ[X] := C (cos u) * X + C (sin u)
/-- Product over an arbitrary set of sites. -/
private abbrev gen (I : Finset (Fin n)) (t : Fin n → ℝ) : ℝ[X] := ∏ i ∈ I, lin (t i)
/-- The real unnormalized overlap on the layer with k zeros. -/
private def amp (k : ℕ) (t : Fin n → ℝ) := (gen univ t).coeff k
private lemma expand (I : Finset (Fin n)) (t : Fin n → ℝ) (k : ℕ) :
    (gen I t).coeff k = ∑ S ∈ I.powerset, if S.card = k then
      (∏ i ∈ S, cos (t i)) * (∏ i ∈ I \ S, sin (t i)) else 0 := by
  change (∏ i ∈ I, (C (cos (t i)) * X + C (sin (t i)) : ℝ[X])).coeff k = _
  rw [Finset.prod_add, Polynomial.finsetSum_coeff]; apply Finset.sum_congr rfl; intro S _
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
    mul_right_comm _ (X ^ S.card), ← map_mul, coeff_C_mul_X_pow]
  simp [eq_comm]
private lemma amp_sum (k : ℕ) (t : Fin n → ℝ) : amp k t=
    ∑ S : Finset (Fin n), if S.card = k then
      (∏ i ∈ S, cos (t i)) * (∏ i ∈ Sᶜ, sin (t i)) else 0 := by
  rw [amp, expand, powerset_univ]; rfl
private lemma amp_cont (k : ℕ) : Continuous (amp (n := n) k) := by
  simp_rw [show amp (n := n) k = (fun t ↦ ∑ S : Finset (Fin n),
    if S.card = k then (∏ i ∈ S, cos (t i)) * (∏ i ∈ Sᶜ, sin (t i)) else 0) from
    funext (amp_sum k)]
  apply continuous_finsetSum; intro S _; split_ifs <;> fun_prop
/-- Admissible angles of local nonnegative normalized factors. -/
private abbrev box (n : ℕ) := Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 (Real.pi / 2))
private lemma coeff_nn (I : Finset (Fin n)) {t : Fin n → ℝ} (ht : t ∈ box n) (k : ℕ) :
    0 ≤ (gen I t).coeff k := by
  rw [expand]; apply Finset.sum_nonneg; intro S _; split_ifs
  · apply mul_nonneg <;> apply Finset.prod_nonneg
    · intro i _
      exact cos_nonneg_of_mem_Icc ⟨by linarith [(ht i (Set.mem_univ i)).1, Real.pi_pos],
        (ht i (Set.mem_univ i)).2⟩
    · intro i _
      obtain ⟨lo, up⟩ := ht i (Set.mem_univ i)
      exact sin_nonneg_of_nonneg_of_le_pi lo (by linarith [Real.pi_pos])
  · exact le_rfl
private lemma pair_poly (u v : ℝ) : lin u * lin v=
    C (cos u * cos v) * X ^ 2 + C (sin (u + v)) * X + C (sin u * sin v) := by
  simp only [lin, Real.sin_add, map_add, map_mul]; ring
private lemma gain (u v : ℝ) :
    let m := (u + v) / 2
    let δ := (1 - cos (u - v)) / 2
    lin m * lin m = lin u * lin v + C δ * (X ^ 2 + 1) := by
  let m := (u + v) / 2; let δ := (1 - cos (u - v)) / 2
  have su : m + m = u + v := by dsimp [m]; ring
  have same := congrArg cos su; rw [cos_add, cos_add] at same
  have cc : cos m * cos m = cos u * cos v + δ := by
    dsimp [δ]; rw [cos_sub]; nlinarith [sin_sq_add_cos_sq m]
  have ss : sin m * sin m = sin u * sin v + δ := by
    dsimp [δ]; rw [cos_sub]; nlinarith [sin_sq_add_cos_sq m]
  change lin m * lin m = lin u * lin v + C δ * (X ^ 2 + 1)
  rw [pair_poly, pair_poly, su, cc, ss, map_add, map_add]; ring
private lemma smooth (k : ℕ) {t : Fin n → ℝ} (ht : t ∈ box n) (i j : Fin n) (ne : i ≠ j) :
    let m := (t i + t j) / 2
    let u := fun l ↦ if l = i ∨ l = j then m else t l
    u ∈ box n ∧ amp k t ≤ amp k u ∧ (t i ≠ t j → (∑ l, u l ^ 2) < ∑ l, t l ^ 2) := by
  classical
  let m := (t i + t j) / 2; let u := fun l ↦ if l = i ∨ l = j then m else t l
  let I := (univ.erase i).erase j
  have hi : i ∉ I := by simp [I]
  have hj : j ∉ I := by simp [I]
  have ui : u i = m := by simp [u]
  have uj : u j = m := by simp [u]
  have old (l) (h : l ∈ I) : u l = t l := by
    have h' := Finset.mem_erase.mp h
    have v' := Finset.mem_erase.mp h'.2; simp [u, h'.1, v'.1]
  have insert_eq : insert i (insert j I) = univ := by
    ext l; by_cases a : l = i <;> by_cases b : l = j <;> simp [I, a, b]
  have ins : i ∉ insert j I := by simp [ne, hi]
  have fac (v : Fin n → ℝ) : gen univ v = lin (v i) * lin (v j) * gen I v := by
    unfold gen; rw [← insert_eq, prod_insert ins, prod_insert hj, mul_assoc]
  have rest : gen I u = gen I t := Finset.prod_congr rfl (fun l h ↦ congrArg lin (old l h))
  have hm : m ∈ Set.Icc 0 (Real.pi / 2) := by
    obtain ⟨li, hi'⟩ := ht i (Set.mem_univ i)
    obtain ⟨lj, hj'⟩ := ht j (Set.mem_univ j)
    constructor <;> dsimp [m] <;> linarith
  refine ⟨fun l _ ↦ ?_, ?_, ?_⟩
  · change u l ∈ _; by_cases e : l = i ∨ l = j <;> simp [u, e, hm, ht l (Set.mem_univ l)]
  · change (gen univ t).coeff k ≤ (gen univ u).coeff k
    rw [fac t, fac u, ui, uj, rest, gain, add_mul, coeff_add]; apply le_add_of_nonneg_right
    let δ := (1 - cos (t i - t j)) / 2
    have hp : 0 ≤ δ := by dsimp [δ]; linarith [Real.cos_le_one (t i - t j)]
    change 0 ≤ ((C δ * (X ^ 2 + 1)) * gen I t).coeff k
    rw [mul_assoc, coeff_C_mul, add_mul, one_mul, coeff_add]
    apply mul_nonneg hp
    apply add_nonneg _ (coeff_nn I ht k)
    rw [mul_comm (X ^ 2), coeff_mul]; apply Finset.sum_nonneg; intro a _; rw [coeff_X_pow]
    split_ifs <;> simp [coeff_nn I ht]
  · intro diff
    have eq (v : Fin n → ℝ) : (∑ l, v l ^ 2) = v i ^ 2 + v j ^ 2 + ∑ l ∈ I, v l ^ 2 := by
      rw [← insert_eq, sum_insert ins, sum_insert hj]; ring
    change (∑ l, u l ^ 2) < ∑ l, t l ^ 2
    rw [eq u, eq t, ui, uj,
      Finset.sum_congr rfl (fun l hl ↦ congrArg (fun z : ℝ ↦ z ^ 2) (old l hl))]
    dsimp [m]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
private lemma equal_max {n : ℕ} (hn : 0 < n) (k : ℕ) : ∃ a ∈ Set.Icc 0 (Real.pi / 2),
    ∀ t ∈ box n, amp k t ≤ amp k (fun _ : Fin n ↦ a) := by
  have compact : IsCompact (box n) := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have ne : (box n).Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩
  obtain ⟨t, ht, best⟩ := compact.exists_isMaxOn ne (amp_cont k).continuousOn
  let S := box n ∩ {u | amp k u = amp k t}
  have comp : IsCompact S := compact.inter_right (isClosed_eq (amp_cont k) continuous_const)
  obtain ⟨v, hv, minimal⟩ := comp.exists_isMinOn (show S.Nonempty from ⟨t, ht, rfl⟩)
    (f := fun u : Fin n → ℝ ↦ ∑ l, u l ^ 2) (by fun_prop)
  have same (i j : Fin n) : v i = v j := by
    by_contra h; have ij : i ≠ j := fun e ↦ h (congrArg v e)
    let w := fun l ↦ if l = i ∨ l = j then (v i + v j) / 2 else v l
    obtain ⟨hw, inc, strict⟩ := smooth k hv.1 i j ij
    have member : w ∈ S := ⟨hw, le_antisymm (best hw) (hv.2 ▸ inc)⟩
    exact (not_lt_of_ge (minimal member)) (strict h)
  let i : Fin n := ⟨0, hn⟩
  refine ⟨v i, hv.1 i (Set.mem_univ i), ?_⟩; intro u hu
  have eq : v = fun _ ↦ v i := funext (fun j ↦ same j i)
  rw [← eq, hv.2]; exact best hu

/-- A computational basis word, encoded by the subset of sites carrying bit zero. -/
private abbrev Word (n : ℕ) := Finset (Fin n)
/-- The amplitude of a product ket at a given basis word. -/
private abbrev entry (v : Fin n → Ket Qubit) (S : Word n) : ℂ :=
  (∏ i ∈ S, (v i).vec 0) * (∏ i ∈ Sᶜ, (v i).vec 1)
/-- Identify a subset of sites with the bit word that is zero exactly on that subset. -/
private def zeroPositionsBasis (n : ℕ) : Word n ≃ (Fin n → Qubit) where
  toFun S i := if i ∈ S then 0 else 1
  invFun w := univ.filter (fun i ↦ w i = 0)
  left_inv S := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv w := by
    funext i
    by_cases h : w i = 0
    · simp [h]
    · have one : w i = 1 := (show ∀ z : Qubit, z ≠ 0 → z = 1 by decide) _ h
      simp [one]

/-- **Product ket in the subset basis.** A basis word $S$ puts bit zero at the sites in
$S$ and bit one elsewhere. The amplitude is the product of the corresponding local
amplitudes; the local unit kets need not be identical or real.

Source: T.-C. Wei and P. M. Goldbart, *Geometric measure of entanglement and applications
to bipartite and multipartite quantum states*, Phys. Rev. A 68 (2003), 042307,
[DOI](https://doi.org/10.1103/PhysRevA.68.042307), read in
[quant-ph/0307219v1, (2)–(3) and (7), p. 2](https://arxiv.org/pdf/quant-ph/0307219v1#page=2).
The subset encoding is used here. -/
public def productKet (v : Fin n → Ket Qubit) : Ket (Finset (Fin n)) :=
  (Ket.piProd v).relabel (zeroPositionsBasis n)

private lemma productKet_entry (v : Fin n → Ket Qubit) (S : Word n) :
    (productKet v).vec S = entry v S := by
  change (∏ i, (v i).vec (if i ∈ S then 0 else 1)) = _
  rw [← Finset.prod_mul_prod_compl S]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl; intro i hi; rw [ite_eq_left hi]
  · apply Finset.prod_congr rfl; intro i hi; rw [ite_eq_right (Finset.mem_compl.mp hi)]

private lemma count {M : Type*} [AddCommMonoid M] (n k : ℕ) (x : M) :
    (∑ S : Word n, if S.card = k then x else 0) = n.choose k • x := by
  rw [← Finset.sum_filter]; simp [Finset.card_powersetCard]
private lemma root_pos {k : ℕ} (hk : k ≤ n) : 0 < Real.sqrt (n.choose k : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hk)
private lemma dicke_unit {k : ℕ} (hk : k ≤ n) :
    (∑ S : Word n, ‖(if S.card = k then ((Real.sqrt (n.choose k : ℝ))⁻¹ : ℂ) else 0)‖ ^ 2) = 1 := by
  let d : ℝ := n.choose k; have pos : 0 < Real.sqrt d := root_pos hk
  have eq (S : Word n) : ‖(if S.card = k then ((Real.sqrt d)⁻¹ : ℂ) else 0)‖ ^ 2=
      if S.card = k then (Real.sqrt d)⁻¹ ^ 2 else 0 := by
    by_cases h : S.card = k <;> simp [h, abs_of_pos pos]
  change (∑ S : Word n, ‖(if S.card = k then ((Real.sqrt d)⁻¹ : ℂ) else 0)‖ ^ 2) = 1
  simp_rw [eq]; rw [count, nsmul_eq_mul]; change d * ((Real.sqrt d)⁻¹ ^ 2) = 1
  have sq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt (by dsimp [d]; positivity)
  rw [inv_pow, sq]; exact mul_inv_cancel₀ (by dsimp [d]; exact_mod_cast (Nat.choose_pos hk).ne')
/-- **Dicke ket with $k$ zeros.** Each word with exactly $k$ zero bits has amplitude
$1/\sqrt{\binom nk}$, and every other word has amplitude zero.

Source: Wei and Goldbart, Phys. Rev. A 68 (2003), 042307,
[DOI](https://doi.org/10.1103/PhysRevA.68.042307), read in
[quant-ph/0307219v1, (13), p. 3](https://arxiv.org/pdf/quant-ph/0307219v1#page=3).
The authors cite Stockton, Geremia, Doherty and Mabuchi [12] for the symmetric-state
labelling (as attributed, not read). -/
public def dicke (n k : ℕ) (hk : k ≤ n) : Ket (Finset (Fin n)) :=
  ⟨fun S ↦ if S.card = k then ((Real.sqrt (n.choose k : ℝ))⁻¹ : ℂ) else 0, dicke_unit hk⟩
private lemma overlap {k : ℕ} (hk : k ≤ n) (v : Fin n → Ket Qubit) :
    Braket.dot (dicke n k hk) (productKet v) = ((Real.sqrt (n.choose k : ℝ))⁻¹ : ℂ)*
      ∑ S : Word n, if S.card = k then entry v S else 0 := by
  change (∑ S, star ((dicke n k hk).vec S) * (productKet v).vec S) = _
  simp_rw [productKet_entry]; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _
  by_cases h : S.card = k <;> simp [dicke, h, RCLike.star_def]
private lemma flat_sum {R : Type*} [CommSemiring R] (n k : ℕ) (a b : R) :
    (∑ S : Word n, if S.card = k then (∏ _ ∈ S, a) * (∏ _ ∈ Sᶜ, b) else 0)=
    (n.choose k:R) * a ^ k * b ^ (n - k) := by
  have eq (S : Word n) : (if S.card = k then (∏ _ ∈ S, a) * (∏ _ ∈ Sᶜ, b) else 0)=
    if S.card = k then a ^ k * b ^ (n - k) else 0 := by
    by_cases z : S.card = k <;> simp [z, Finset.card_compl]
  simp_rw [eq]; rw [count, nsmul_eq_mul, mul_assoc]
private lemma local_angle (v : Ket Qubit) : ∃ t ∈ Set.Icc 0 (Real.pi / 2),
    cos t = ‖v.vec 0‖ ∧ sin t = ‖v.vec 1‖ := by
  have sq := v.normalized'; rw [Fin.sum_univ_two] at sq
  have bound : ‖v.vec 0‖ ≤ 1 := by nlinarith [norm_nonneg (v.vec 0), sq_nonneg ‖v.vec 1‖]
  refine ⟨arccos ‖v.vec 0‖, ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (norm_nonneg _)⟩,
    cos_arccos (by linarith [norm_nonneg (v.vec 0)]) bound, ?_⟩
  rw [sin_arccos, show 1 - ‖v.vec 0‖ ^ 2 = ‖v.vec 1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
private lemma upper_raw {k : ℕ} (hk : k ≤ n) (v : Fin n → Ket Qubit) : ∃ t ∈ box n,
    ‖Braket.dot (dicke n k hk) (productKet v)‖ ≤ (Real.sqrt (n.choose k : ℝ))⁻¹ * amp k t := by
  classical
  choose t ht hc hs using fun i ↦ local_angle (v i)
  refine ⟨t, fun i _ ↦ ht i, ?_⟩
  rw [overlap, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (root_pos hk),
    amp_sum]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (root_pos hk).le)
  apply (norm_sum_le ..).trans; apply Finset.sum_le_sum; intro S _
  by_cases z : S.card = k <;> simp [z, entry, norm_prod, hc, hs]

private lemma probability_sum {k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (k : ℝ) / n + ((n - k : ℕ) : ℝ) / n = 1 := by
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk, div_self]; exact_mod_cast hn.ne'
private lemma binomial_max {k : ℕ} (hn : 0 < n) (hk : k ≤ n) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (sum : x + y = 1) :
    x ^ k * y ^ (n - k) ≤ ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) / n) ^ (n - k) := by
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases z : k = 0
  · subst k; simpa [nn.ne'] using pow_le_one₀ hy (by linarith : y ≤ 1) (n := n)
  by_cases z':k = n
  · subst k; simpa [nn.ne'] using pow_le_one₀ hx (by linarith : x ≤ 1) (n := n)
  let p : ℝ := (k : ℝ) / n; let q : ℝ := ((n - k : ℕ) : ℝ) / n
  have pk : 0 < k := Nat.pos_of_ne_zero z; have ql : 0 < n - k := by omega
  have pp : 0 < p := div_pos (by exact_mod_cast pk) nn
  have qp : 0 < q := div_pos (by exact_mod_cast ql) nn
  let a := x / p
  let b := y / q
  have ap : 0 ≤ a := div_nonneg hx pp.le
  have bp : 0 ≤ b := div_nonneg hy qp.le
  have h := Real.geom_mean_le_arith_mean2_weighted pp.le qp.le ap bp (probability_sum hn hk)
  change a ^ p * b ^ q ≤ p * (x / p) + q * (y / q) at h
  have one : p * (x / p) + q * (y / q) = 1 := by rw [← sum]; field_simp
  rw [one] at h
  have pw := pow_le_one₀ (mul_nonneg (Real.rpow_nonneg ap _) (Real.rpow_nonneg bp _)) h (n := n)
  have pn : p * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ nn.ne'
  have qn : q * (n : ℝ) = ((n - k : ℕ) : ℝ) := div_mul_cancel₀ _ nn.ne'
  rw [mul_pow, ← Real.rpow_mul_natCast ap, ← Real.rpow_mul_natCast bp, pn, qn, Real.rpow_natCast,
    Real.rpow_natCast] at pw
  change (x / p) ^ k * (y / q) ^ (n - k) ≤ 1 at pw
  rw [div_pow x p k, div_pow y q (n - k), div_mul_div_comm,
    div_le_one (mul_pos (pow_pos pp _) (pow_pos qp _))] at pw
  exact pw
/-- The local factor of the maximizing product. -/
private def optimal {k : ℕ} (hn : 0 < n) (hk : k ≤ n) : Ket Qubit :=
  ⟨![(Real.sqrt ((k : ℝ) / n) : ℂ), (Real.sqrt (((n - k : ℕ) : ℝ) / n) : ℂ)], by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) / n),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) / n)]; exact probability_sum hn hk⟩
private lemma optimal_sq {k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ‖Braket.dot (dicke n k hk) (productKet (fun _ : Fin n ↦ optimal hn hk))‖ ^ 2=
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) / n) ^ (n - k) := by
  let p : ℝ := (k : ℝ) / n; let q : ℝ := ((n - k : ℕ) : ℝ) / n; let d : ℝ := n.choose k
  have dp : 0 < d := by dsimp [d]; exact_mod_cast Nat.choose_pos hk
  have pp : 0 ≤ p := by dsimp [p]; positivity
  have qp : 0 ≤ q := by dsimp [q]; positivity
  rw [overlap]
  change ‖((Real.sqrt d)⁻¹ : ℂ) * (∑ S : Word n, if S.card = k then
    (∏ _ ∈ S, (Real.sqrt p : ℂ)) * (∏ _ ∈ Sᶜ, (Real.sqrt q : ℂ)) else 0)‖ ^ 2 = _
  rw [flat_sum]
  change ‖((Real.sqrt d : ℂ)⁻¹) * ((d : ℂ) * (Real.sqrt p : ℂ) ^ k *
    (Real.sqrt q : ℂ) ^ (n - k))‖ ^ 2 = _
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg dp.le, mul_pow, inv_pow]
  rw [← pow_mul, ← pow_mul]
  simp only [mul_comm k 2, mul_comm (n - k) 2, pow_mul, Real.sq_sqrt dp.le, Real.sq_sqrt pp,
    Real.sq_sqrt qp]
  change d⁻¹ * (d ^ 2 * p ^ k * q ^ (n - k)) = d * p ^ k * q ^ (n - k); field_simp
private lemma bound_sq {k : ℕ} (hn : 0 < n) (hk : k ≤ n) (v : Fin n → Ket Qubit) :
    ‖Braket.dot (dicke n k hk) (productKet v)‖ ^ 2 ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) / n) ^ (n - k) := by
  obtain ⟨t, ht, h⟩ := upper_raw hk v; obtain ⟨a, ha, extreme⟩ := equal_max hn k
  have flat : amp k (fun _ : Fin n ↦ a) = (n.choose k : ℝ) * cos a ^ k * sin a ^ (n - k) := by
    rw [amp_sum]; exact flat_sum ..
  have le := h.trans (mul_le_mul_of_nonneg_left (extreme t ht) (inv_nonneg.mpr (root_pos hk).le))
  rw [flat] at le
  have powle := pow_le_pow_left₀ (norm_nonneg _) le 2
  let d : ℝ := n.choose k; have dp : 0 < d := by dsimp [d]; exact_mod_cast Nat.choose_pos hk
  have reduce : ((Real.sqrt d)⁻¹ * (d * cos a ^ k * sin a ^ (n - k))) ^ 2 =
      d * ((cos a ^ 2) ^ k * (sin a ^ 2) ^ (n - k)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt dp.le, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm k 2, mul_comm (n - k) 2, pow_mul, pow_mul]
    field_simp
  rw [reduce] at powle
  have mx := binomial_max hn hk (cos a ^ 2) (sin a ^ 2) (sq_nonneg _) (sq_nonneg _)
    (cos_sq_add_sin_sq a)
  exact powle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mx dp.le)

/-- **Maximum squared product overlap of a Dicke state.** Among all normalized complex product
kets on $n\ge1$ qubits, the largest squared overlap with the Dicke ket with $k$ zeros is
$\binom{n}{k}(k/n)^k((n-k)/n)^{n-k}$. It is attained by taking every local factor equal
to $\sqrt{k/n}\,|0\rangle+\sqrt{(n-k)/n}\,|1\rangle$. The endpoint weights give one.

Source: Tzu-Chieh Wei and Paul M. Goldbart, *Geometric measure of entanglement and
applications to bipartite and multipartite quantum states*, Phys. Rev. A 68 (2003), 042307,
[DOI](https://doi.org/10.1103/PhysRevA.68.042307), read in
[quant-ph/0307219v1, (7), p. 2](https://arxiv.org/pdf/quant-ph/0307219v1#page=2) and
[(12)–(15), p. 3](https://arxiv.org/pdf/quant-ph/0307219v1#page=3). Equation (15) gives the
magnitude $\Lambda_{\max}$; this theorem gives its square, not the geometric entanglement
$1-\Lambda_{\max}^2$. The paper uses a symmetric product ansatz; the reduction for this
family is proved here by pairwise angle averaging. In the
[Introduction, p. 1](https://arxiv.org/pdf/quant-ph/0307219v1#page=1), Wei and Goldbart
credit the bipartite geometric measure to Shimony [1] and its multipartite generalization
to Barnum and Linden [2] (as attributed, not read). -/
public theorem maximum_overlap (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    let m := (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) / n) ^ (n - k)
    IsGreatest (Set.range fun v : Fin n → Ket Qubit ↦
      ‖Braket.dot (dicke n k hk) (productKet v)‖ ^ 2) m ∧
    ∃ u : Ket Qubit, u.vec 0 = (Real.sqrt ((k : ℝ) / n) : ℂ) ∧
      u.vec 1 = (Real.sqrt (((n - k : ℕ) : ℝ) / n) : ℂ) ∧
      ‖Braket.dot (dicke n k hk) (productKet (fun _ : Fin n ↦ u))‖ ^ 2 = m := by
  exact ⟨⟨⟨_, optimal_sq hn hk⟩, fun _ ⟨v, eq⟩ ↦ eq ▸ bound_sq hn hk v⟩,
    optimal hn hk, rfl, rfl, optimal_sq hn hk⟩

end PhyslibExt.QuantumInfo.DickeProductOverlap
