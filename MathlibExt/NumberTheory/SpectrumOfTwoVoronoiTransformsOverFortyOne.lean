/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The spectrum of two finite Voronoi transforms
-/
namespace FiniteVoronoiSpectrum
open Matrix Polynomial Finset
private abbrev K :=
  ZMod 41

private instance instVoronoiPrime : Fact (Nat.Prime 41) :=
  ⟨by decide⟩

private abbrev U :=
  Fin 10

private def reflect (c a : K) : K :=
  -c / a

private def act (i j : K) : ℚ :=
  if i = 0 then 0
  else (if j = reflect 1 i then 1 else 0) + (if j = reflect 4 i then 1 else 0)

private def T (e : ℚ) : Matrix U U ℚ := fun i j =>
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
  else if i = j ∧ (i = 0 ∨ i = 9) then e else 0

private def endDiag : Matrix U U ℚ :=
  diagonal fun i => if i = 0 ∨ i = 9 then 1 else 0

private def cyc : Matrix (U ⊕ U) (U ⊕ U) ℚ :=
  fromBlocks (T 0) endDiag endDiag (T 0)

private def bi : Matrix (U ⊕ U) (U ⊕ U) ℚ :=
  fromBlocks (T 1) 0 0 (T (-1))

private def mix : Matrix (U ⊕ U) (U ⊕ U) ℚ :=
  fromBlocks 1 1 1 (-1)

private lemma spectralBlock : cyc.charpoly = (T 1).charpoly * (T (-1)).charpoly := by
  have h : cyc * mix = mix * bi := by
    ext i j
    change ∑ k : U ⊕ U, cyc i k * mix k j = ∑ k : U ⊕ U, mix i k * bi k j
    exact
      (by decide +kernel :
          ∀ i j : U ⊕ U, ∑ k : U ⊕ U, cyc i k * mix k j = ∑ k : U ⊕ U, mix i k * bi k j)
        i j
  have inv : mix * (2⁻¹ : ℚ) • mix = 1 := by
    ext i j
    change ∑ k : U ⊕ U, mix i k * (2⁻¹ * mix k j) = (if i = j then 1 else 0)
    exact
      (by decide +kernel :
          ∀ i j : U ⊕ U,
            ∑ k : U ⊕ U, mix i k * (2⁻¹ * mix k j) = (if i = j then 1 else 0))
        i j
  have ne : mix.det ≠ 0 := by
    intro e; have q := congrArg Matrix.det inv
    rw [det_mul, e, zero_mul, det_one] at q; exact zero_ne_one q
  rw [charpoly_eq_of_mul_eq_mul ne h, bi, charpoly_fromBlocks_zero₂₁]

private noncomputable def oct : ℚ[X] :=
  X ^ 8 - 8 * X ^ 6 + 21 * X ^ 4 - 20 * X ^ 2 + 5

private def samples (k : Fin 11) : ℚ :=
  (k.val + 3 : ℕ)

private def piv (e t : ℚ) : ℕ → ℚ
  | 0 => t - e
  | k + 1 => t - (if k = 8 then e else 0) - 1 / piv e t k

private def L (e t : ℚ) : Matrix U U ℚ := fun i j =>
  if i = j then 1 else if i.val = j.val + 1 then -1 / piv e t j.val else 0

private def H (e t : ℚ) : Matrix U U ℚ := fun i j =>
  if i = j then piv e t i.val else if j.val = i.val + 1 then -1 else 0

private def test (e t : ℚ) : Prop :=
  (∀ i j : U, ∑ k : U, L e t i k * H e t k j = (if i = j then t else 0) - T e i j) ∧
    (∏ i : U, piv e t i.val) =
      t * (t - 2 * e) * (t ^ 8 - 8 * t ^ 6 + 21 * t ^ 4 - 20 * t ^ 2 + 5)

private instance instVoronoiFactorTest (e t : ℚ) : Decidable (test e t) := by
  unfold test
  infer_instance

private lemma checks (t : Fin 11) : test 1 (samples t) ∧ test (-1) (samples t) := by
  fin_cases t <;> decide +kernel

private lemma pol (e : ℚ) (ht : ∀ t : Fin 11, test e (samples t)) :
    (T e).charpoly = X * (X - C (2 * e)) * oct := by
  apply sub_eq_zero.mp
  apply
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := samples)
      (by
        intro i j eq; apply Fin.ext; unfold samples at eq
        exact Nat.add_right_cancel (Nat.cast_injective eq))
  · intro i; let t := samples i; have h := ht i; rw [eval_sub, sub_eq_zero, eval_charpoly]
    have eq : L e t * H e t = scalar U t - T e := by
      ext i j
      change ∑ k : U, L e t i k * H e t k j = (diagonal (fun _ : U => t)) i j - T e i j
      simpa only [diagonal_apply, eq_comm] using h.1 i j
    have dl : (L e t).det = 1 := by
      rw [(L e t).det_of_isLowerTriangular
          (by
            intro i j hij; change i.val < j.val at hij
            have aa : i.val ≠ j.val + 1 := by omega
            simp [L, show i ≠ j from fun e => hij.ne (congrArg Fin.val e), aa])]
      simp [L]
    have du : (H e t).det = ∏ i : U, piv e t i.val := by
      rw [(H e t).det_of_isUpperTriangular
          (by
            intro i j hij; change j.val < i.val at hij
            have aa : j.val ≠ i.val + 1 := by omega
            simp [H, show i ≠ j from fun e => hij.ne' (congrArg Fin.val e), aa])]
      simp [H]
    change (scalar U t - T e).det = _; rw [← eq, det_mul, dl, du, one_mul, h.2]
    simp [oct]
  · rw [Fintype.card_fin]; apply Nat.lt_succ_of_le; apply (natDegree_sub_le ..).trans
    apply max_le
    · simp
    · unfold oct; compute_degree

private abbrev S :=
  Fin 1 ⊕ U ⊕ U ⊕ (U ⊕ U)

private def coord : S → K :=
  Sum.elim (fun _ => 0)
    (Sum.elim ![18, 25, 31, 37, 1, 40, 4, 10, 16, 23]
      (Sum.elim ![9, 36, 33, 21, 39, 2, 20, 8, 5, 32]
        (Sum.elim ![3, 27, 12, 17, 7, 35, 28, 19, 30, 15]
          ![26, 11, 22, 13, 6, 34, 24, 29, 14, 38])))

private def toIndex (x : K) : S :=
  let i : ℕ :=
    ![0, 5, 16, 21, 7, 19, 35, 25, 18, 11, 8, 32, 23, 34, 39, 30, 9, 24, 1, 28, 17, 14,
        33, 10, 37, 2, 31, 22, 27, 38, 29, 3, 20, 13, 36, 26, 12, 4, 40, 15, 6]
      (⟨x.val % 41, by omega⟩ : Fin 41)
  let j : U := ⟨(i - 1) % 10, by omega⟩
  if i = 0 then .inl 0
  else
    if i < 11 then .inr (.inl j)
    else
      if i < 21 then .inr (.inr (.inl j))
      else if i < 31 then .inr (.inr (.inr (.inl j))) else .inr (.inr (.inr (.inr j)))

private def order : S ≃ K where
  toFun := coord
  invFun := toIndex
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def network : Matrix S S ℚ :=
  fromBlocks 0 0 0 (fromBlocks (T 1) 0 0 (fromBlocks (T 1) 0 0 cyc))

private def freq : Matrix K K ℚ :=
  act

private lemma same (i j : S) : freq (order i) (order j) = network i j := by
  have z : ∀ a b : K, act a b = network (toIndex a) (toIndex b) := by decide +kernel
  simpa only [freq, order, Equiv.coe_fn_mk,
    show ∀ a : S, toIndex (coord a) = a from order.left_inv] using z (coord i) (coord j)

private lemma spectrum : freq.charpoly = X ^ 5 * (X - 2) ^ 3 * (X + 2) * oct ^ 4 := by
  have h : freq.reindex order.symm order.symm = network := by ext i j; exact same i j
  rw [← charpoly_reindex order.symm freq, h, network, charpoly_fromBlocks_zero₂₁,
    charpoly_fromBlocks_zero₂₁, charpoly_fromBlocks_zero₂₁, spectralBlock,
    pol 1 (fun k => (checks k).1), pol (-1) (fun k => (checks k).2)]
  simp only [charpoly_zero, Fintype.card_fin, pow_one, mul_one, mul_neg, Polynomial.C_neg,
    Polynomial.C_ofNat]
  ring

private noncomputable def mode (a x : K) : ℂ :=
  ZMod.stdAddChar (a * x)

private noncomputable def vor (c : K) (f : K → ℂ) (n : K) : ℂ :=
  (41 : ℂ)⁻¹ * ∑ h : K, if h = 0 then 0 else (∑ x : K, f x * mode (c / h) x) * mode h n

private lemma ortho (a : K) : ∑ x : K, mode a x = if a = 0 then (41 : ℂ) else 0 := by
  by_cases h : a = 0
  · simp [mode, h, ZMod.card]
  · simp only [h, ↓reduceIte, mode]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 41 h)

private lemma transform (c a n : K) (hc : c ≠ 0) :
    vor c (mode a) n = if a = 0 then 0 else mode (reflect c a) n := by
  have tr (h : K) :
    ∑ x : K, mode a x * mode (c / h) x = if a + c / h = 0 then (41 : ℂ) else 0 := by
    simpa only [mode, add_mul, AddChar.map_add_eq_mul] using ortho (a + c / h)
  unfold vor; simp only [tr]; by_cases ha : a = 0
  · subst a; simp only [↓reduceIte]; rw [Finset.sum_eq_zero (fun h _ => ?_), mul_zero]
    by_cases hz : h = 0 <;> simp [hz, hc]
  · simp only [ha, ↓reduceIte]; rw [sum_eq_single (reflect c a)]
    · have z : reflect c a ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr hc) ha
      have e : a + c / reflect c a = 0 := by unfold reflect; field_simp; ring
      simp [z, e]
    · intro b _ hn; by_cases hz : b = 0
      · simp [hz]
      · have e : a + c / b ≠ 0 := by
          intro eq; apply hn; unfold reflect
          apply (eq_div_iff ha).mpr; field_simp at eq; linear_combination eq
        simp [hz, e]
    · simp

private abbrev Z :=
  Fin 4

private def sg : Z → ℤ :=
  ![1, -1, 1, -1]

private def sh : Z → ℤ :=
  ![1, -1, -1, 1]

private def dim : Z → ℕ :=
  ![3, 1, 2, 2]

private def base : Fin 3 → K :=
  ![18, 9, 3]

private def anchor (z : Z) (k : Fin (dim z)) : K :=
  let j : Fin 3 := ⟨k.val % 3, by omega⟩
  (![![18, 9, 3], ![3, 0, 0], ![9, 3, 0], ![18, 3, 0]] : Z → Fin 3 → K) z j

private def part (x : K) : Fin 3 :=
  ![0, 0, 1, 2, 0, 1, 2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 0, 2, 0, 2, 1, 1, 2, 0, 2, 0, 2, 2, 2,
      2, 2, 0, 1, 1, 2, 2, 1, 0, 2, 1, 0]
    (⟨x.val % 41, by omega⟩ : Fin 41)

private def shift (x : K) : ℕ :=
  ![0, 2, 3, 0, 3, 6, 3, 2, 4, 0, 6, 9, 1, 8, 5, 6, 4, 9, 0, 7, 7, 2, 2, 5, 4, 9, 1, 0, 3,
      6, 4, 1, 5, 9, 7, 8, 1, 8, 5, 8, 7]
    (⟨x.val % 41, by omega⟩ : Fin 41)

private def flip (x : K) : ℕ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0,
      0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    (⟨x.val % 41, by omega⟩ : Fin 41)

private def tgt (a : K) (k e : ℕ) : K :=
  4 ^ k * (if e = 0 then a else reflect 1 a)

private def weight (z : Z) (x : K) : ℤ :=
  (sg z * sh z) ^ (shift x) * (if flip x = 0 then 1 else sg z)

private def modeCoeff (z : Z) (i : Fin (dim z)) (x : K) : ℤ :=
  if x ≠ 0 ∧ anchor z i = base (part x) then weight z x else 0

private lemma wordData :
    (∀ x : K, x ≠ 0 → tgt (base (part x)) (shift x) (flip x) = x) ∧
      (∀ z : Z,
          ∀ i : Fin (dim z),
            ∀ j : Fin (dim z), modeCoeff z i (anchor z j) = if i = j then 1 else 0) ∧
        (∀ z : Z,
            ∀ i : Fin (dim z),
              ∀ x : K,
                modeCoeff z i (reflect 1 x) = sg z * modeCoeff z i x ∧
                  modeCoeff z i (reflect 4 x) = sh z * modeCoeff z i x) ∧
          (∀ z : Z,
              ∀ j : Fin 3,
                (∃ i : Fin (dim z), anchor z i = base j) ∨
                  (reflect 1 (base j) = base j ∧ sg z = -1) ∨
                    (reflect 4 (base j) = base j ∧ sh z = -1)) ∧
            (∀ z : Z, ∀ i j : Fin (dim z), anchor z i = anchor z j → i = j) ∧
              ∀ q : Fin 3, (base q : K) ≠ 0 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, by decide +kernel⟩ <;> intro z <;>
      fin_cases z <;>
    decide +kernel

private def eig (z : Z) (w : K → ℂ) : Prop :=
  w 0 = 0 ∧
    ∀ x : K, w (reflect 1 x) = (sg z : ℂ) * w x ∧ w (reflect 4 x) = (sh z : ℂ) * w x

private lemma coordRule (z : Z) (w : K → ℂ) (hw : eig z w) (x : K) (hx : x ≠ 0) :
    w x = (weight z x : ℂ) * w (base (part x)) := by
  have rot (a : K) : w (4 * a) = ((sg z : ℂ) * sh z) * w a := by
    have eq : reflect 4 (reflect 1 a) = 4 * a :=
      (by decide +kernel : ∀ a : K, reflect 4 (reflect 1 a) = 4 * a) a
    rw [← eq, (hw.2 _).2, (hw.2 _).1]; ring
  have power (a : K) (n : ℕ) : w ((4 : K) ^ n * a) = ((sg z : ℂ) * sh z) ^ n * w a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, rot, ih, pow_succ']; ring
  have e :=
    power (if flip x = 0 then base (part x) else reflect 1 (base (part x))) (shift x)
  change w (tgt (base (part x)) (shift x) (flip x)) = _ at e; rw [wordData.1 x hx] at e
  by_cases h : flip x = 0 <;> simp [weight, h, e, (hw.2 _).1, mul_assoc]

private def build (z : Z) (a : Fin (dim z) → ℂ) (x : K) : ℂ :=
  ∑ i : Fin (dim z), (modeCoeff z i x : ℂ) * a i

private lemma admissible (z : Z) (a : Fin (dim z) → ℂ) : eig z (build z a) := by
  refine ⟨by simp [build, modeCoeff], ?_⟩; intro x; constructor
  · simp only [build, (wordData.2.2.1 z _ x).1, Int.cast_mul, mul_assoc, Finset.mul_sum]
  · simp only [build, (wordData.2.2.1 z _ x).2, Int.cast_mul, mul_assoc, Finset.mul_sum]

private lemma evalAnchor (z : Z) (a : Fin (dim z) → ℂ) (i : Fin (dim z)) :
    build z a (anchor z i) = a i := by simp [build, wordData.2.1, ite_mul]

private lemma recover (z : Z) (w : K → ℂ) (hw : eig z w) (x : K) :
    build z (fun i => w (anchor z i)) x = w x := by
  by_cases h : x = 0
  · subst x; simp [build, modeCoeff, hw.1]
  have rule := coordRule z w hw x h
  rcases wordData.2.2.2.1 z (part x) with ⟨i, hi⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
  · have eq (j : Fin (dim z)) : (anchor z j = base (part x)) ↔ j = i := by
      rw [← hi]
      exact ⟨wordData.2.2.2.2.1 z j i, fun e => e ▸ rfl⟩
    simpa [build, modeCoeff, h, eq, ite_mul, hi] using rule.symm
  · have e := (hw.2 (base (part x))).1; rw [hr, hs] at e
    have v : w (base (part x)) = 0 := by linear_combination e / 2
    have vanish (j : Fin (dim z)) : ((modeCoeff z j x : ℤ) : ℂ) * w (anchor z j) = 0 := by
      by_cases hj : anchor z j = base (part x) <;> simp [modeCoeff, h, hj, v]
    rw [build, Finset.sum_eq_zero (fun i _ => vanish i), rule, v, mul_zero]
  · have e := (hw.2 (base (part x))).2; rw [hr, hs] at e
    have v : w (base (part x)) = 0 := by linear_combination e / 2
    have vanish (j : Fin (dim z)) : ((modeCoeff z j x : ℤ) : ℂ) * w (anchor z j) = 0 := by
      by_cases hj : anchor z j = base (part x) <;> simp [modeCoeff, h, hj, v]
    rw [build, Finset.sum_eq_zero (fun i _ => vanish i), rule, v, mul_zero]

private def joint (z : Z) : { w : K → ℂ // eig z w } ≃ (Fin (dim z) → ℂ)
    where
  toFun w := fun i => w.val (anchor z i)
  invFun a := ⟨build z a, admissible z a⟩
  left_inv w := Subtype.ext (funext (recover z w.val w.2))
  right_inv a := funext (evalAnchor z a)

private def orbit (a : K) : Finset K :=
  univ.image fun z : Fin 10 × Fin 2 => tgt a z.1.val z.2.val

private lemma orbits :
    (∀ x : K, x ≠ 0 ↔ ∃! j : Fin 3, x ∈ orbit (base j)) ∧
      (∀ j : Fin 3,
          (orbit (base j)).card = ![10, 10, 20] j ∧
            ((orbit (base j)).filter fun a => reflect 1 a = a).card = ![0, 2, 0] j ∧
              ((orbit (base j)).filter fun a => reflect 4 a = a).card = ![2, 0, 0] j) ∧
        (∀ x : K,
            reflect 1 (reflect 1 x) = x ∧
              reflect 4 (reflect 4 x) = x ∧ reflect 4 (reflect 1 x) = 4 * x) ∧
          (∀ n : Fin 11, (4 : K) ^ n.val = 1 ↔ n.val = 0 ∨ n.val = 10) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩; intro x
  have h :
    (x ≠ 0 ↔ ∃ j : Fin 3, x ∈ orbit (base j)) ∧
      (∀ i j : Fin 3, x ∈ orbit (base i) → x ∈ orbit (base j) → i = j) :=
    (by decide +kernel :
        ∀ x : K,
          (x ≠ 0 ↔ ∃ j : Fin 3, x ∈ orbit (base j)) ∧
            (∀ i j : Fin 3, x ∈ orbit (base i) → x ∈ orbit (base j) → i = j))
      x
  constructor
  · intro hx; obtain ⟨j, hj⟩ := h.1.mp hx; exact ⟨j, hj, fun i hi => h.2 i j hi hj⟩
  · rintro ⟨j, hj, _⟩; exact h.1.mpr ⟨j, hj⟩

set_option maxHeartbeats 1200000 in
-- Combining the frequency reindexing and signs involves all four coordinate systems.
/-- **Two finite Voronoi transforms over forty-one elements.**
For $f:\mathbf F_{41}\to\mathbf C$ put $e(t)=\exp(2\pi i t/41)$ and
$$\widehat f(h)=41^{-1/2}\sum_x f(x)e(hx),\qquad
V_cf(n)=41^{-1/2}\sum_{h\ne0}\widehat f(c/h)e(hn).$$
For $c=1,4$ the transforms kill the constant mode. Orthogonality sends each
nonconstant mode $e(ax)$ to $e((-c/a)x)$. In this Fourier basis the characteristic
polynomial of the sum on the full $41$-dimensional space is
$$X^5(X-2)^3(X+2)(X^8-8X^6+21X^4-20X^2+5)^4.$$
On the nonconstant modes the common eigenspaces have dimensions three for both
signs positive, one for both signs negative, and two for either choice of mixed signs.

The frequency involutions $a\mapsto-1/a$ and $a\mapsto-4/a$ compose to
multiplication by four, of order ten. Their nonzero orbits have sizes $10,10,20$.
On the orbit of $18$ only the second involution has fixed points; on that of $9$
only the first does. The orbit of $3$ is regular. A simultaneous eigenvector is
determined by its values at the orbit representatives, with a free value exactly
when the sign is positive on every reflection fixing that representative.
For the sum of the two operators, the two short orbits give paths with an end loop
at each end. The long orbit is a cycle whose symmetric and antisymmetric halves
give paths with positive and negative end loops. This is a finite Fourier result.

Source: P. Michel, [Lectures on applied ℓ-adic cohomology](https://swc-math.github.io/aws/2016/2016MichelNotes.pdf#page=26),
§10.2, Corollary 10.3, pp. 26–27. The finite Voronoi transform is from the
lectures. The two scales, joint eigenspaces and polynomial are derived here. -/
public theorem spectrum_of_two_voronoi_transforms_over_forty_one :
    letI : Fact (Nat.Prime 41) := ⟨by decide⟩
    let K := ZMod 41
    let mode (a x : K) : ℂ := ZMod.stdAddChar (a * x)
    let R (c a : K) := -c / a
    let A : Matrix K K ℚ := fun i j =>
      if i = 0 then 0 else (if j = R 1 i then 1 else 0) + (if j = R 4 i then 1 else 0)
    (∀ c a n : K,
        c ≠ 0 →
          (41 : ℂ)⁻¹ *
              (∑ h : K,
                if h = 0 then 0 else (∑ x : K, mode a x * mode (c / h) x) * mode h n) =
            (if a = 0 then 0 else mode (R c a) n)) ∧
      A.charpoly =
          X ^ 5 * (X - 2) ^ 3 * (X + 2) *
            (X ^ 8 - 8 * X ^ 6 + 21 * X ^ 4 - 20 * X ^ 2 + 5) ^ 4 ∧
        (∀ x : K, R 1 (R 1 x) = x ∧ R 4 (R 4 x) = x ∧ R 4 (R 1 x) = 4 * x) ∧
          (∀ i : Fin 11, (4 : K) ^ i.val = 1 ↔ i.val = 0 ∨ i.val = 10) ∧
            (let orbit (a : K) :=
                univ.image fun z : Fin 10 × Fin 2 =>
                  (4 : K) ^ z.1.val * (if z.2.val = 0 then a else R 1 a);
              (∀ x : K, x ≠ 0 ↔ ∃! j : Fin 3, x ∈ orbit (![18, 9, 3] j)) ∧
                ∀ j : Fin 3,
                  let o := orbit (![18, 9, 3] j)
                  o.card = ![10, 10, 20] j ∧
                    (o.filter fun x => R 1 x = x).card = ![0, 2, 0] j ∧
                      (o.filter fun x => R 4 x = x).card = ![2, 0, 0] j) ∧
              ∀ z : Fin 4,
                let s := (![1, -1, 1, -1] z : ℤ)
                let t := (![1, -1, -1, 1] z : ℤ)
                let d := (![3, 1, 2, 2] z : ℕ)
                let E :=
                  { w : K → ℂ //
                    w 0 = 0 ∧
                      ∀ x : K, w (R 1 x) = (s : ℂ) * w x ∧ w (R 4 x) = (t : ℂ) * w x }
                ∃ anchor : Fin d → K,
                  ∃ B : Fin d → K → ℤ,
                    ∃ e : E ≃ (Fin d → ℂ),
                      (∀ w : E, ∀ i, e w i = w.val (anchor i)) ∧
                        (∀ a : Fin d → ℂ,
                          ∀ x, (e.symm a).val x = ∑ i : Fin d, (B i x : ℂ) * a i) := by
  intro K mode R A
  refine
    ⟨fun c a n hc => transform c a n hc, spectrum, orbits.2.2.1, orbits.2.2.2,
      ⟨orbits.1, orbits.2.1⟩, ?_⟩
  intro z s t d E; exact ⟨anchor z, modeCoeff z, joint z, fun _ _ => rfl, fun _ _ => rfl⟩


end FiniteVoronoiSpectrum
