/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Integral harmonic extensions on eight 3-adic disks
-/
namespace ThreeAdicPoissonBoundary
open Finset Matrix
private abbrev I :=
  Fin 16

private abbrev J :=
  Fin 8

private abbrev Node :=
  ℕ × ℕ

private def inner : I → Node :=
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨3, 1⟩,
    ⟨3, 9⟩, ⟨3, 10⟩, ⟨3, 11⟩, ⟨4, 0⟩, ⟨4, 9⟩, ⟨4, 10⟩]

private def leaf : J → Node :=
  ![⟨5, 0⟩, ⟨4, 27⟩, ⟨5, 9⟩, ⟨3, 3⟩, ⟨4, 1⟩, ⟨5, 10⟩, ⟨3, 2⟩, ⟨4, 11⟩]

private def adj (x y : Node) : Bool :=
  decide (x.1 + 1 = y.1 ∧ y.2 % 3 ^ x.1 = x.2 ∨ y.1 + 1 = x.1 ∧ x.2 % 3 ^ y.1 = y.2)

private def deg : I → ℕ :=
  ![3, 3, 2, 2, 3, 3, 3, 2, 3, 2, 2, 2, 2, 2, 2, 2]

private lemma degrees :
    ∀ i : I,
      deg i =
        (univ.filter fun j : I => adj (inner i) (inner j)).card +
          (univ.filter fun j : J => adj (inner i) (leaf j)).card :=
  by decide +kernel

private def A : Matrix I I ℚ := fun i j =>
  if i = j then (deg i : ℚ) else if adj (inner i) (inner j) then -1 else 0

private def B : Matrix I J ℚ := fun i j => if adj (inner i) (leaf j) then 1 else 0

private def U : Matrix I I ℤ :=
  ![![14720, 7424, 10120, 9200, 3840, 5520, 3680, 3712, 1536, 2760, 2560, 3680, 1840, 768,
      1280, 1840],
    ![7424, 12528, 5104, 4640, 6480, 2784, 1856, 6264, 2592, 1392, 4320, 1856, 928, 1296,
      2160, 928],
    ![10120, 5104, 18931, 6325, 2640, 10326, 2530, 2552, 1056, 5163, 1760, 6884, 1265,
      528, 880, 3442],
    ![9200, 4640, 6325, 16635, 2400, 3450, 6654, 2320, 960, 1725, 1600, 2300, 3327, 480,
      800, 1150],
    ![3840, 6480, 2640, 2400, 12360, 1440, 960, 3240, 4944, 720, 8240, 960, 480, 2472,
      4120, 480],
    ![5520, 2784, 10326, 3450, 1440, 15132, 1380, 1392, 576, 7566, 960, 10088, 690, 288,
      480, 5044],
    ![3680, 1856, 2530, 6654, 960, 1380, 9628, 928, 384, 690, 640, 920, 4814, 192, 320,
      460],
    ![3712, 6264, 2552, 2320, 3240, 1392, 928, 11840, 1296, 696, 2160, 928, 464, 648,
      1080, 464],
    ![1536, 2592, 1056, 960, 4944, 576, 384, 1296, 8944, 288, 3296, 384, 192, 4472, 1648,
      192],
    ![2760, 1392, 5163, 1725, 720, 7566, 690, 696, 288, 12491, 480, 5044, 345, 144, 240,
      2522],
    ![2560, 4320, 1760, 1600, 8240, 960, 640, 2160, 3296, 480, 17104, 640, 320, 1648,
      8552, 320],
    ![3680, 1856, 6884, 2300, 960, 10088, 920, 928, 384, 5044, 640, 18336, 460, 192, 320,
      9168],
    ![1840, 928, 1265, 3327, 480, 690, 4814, 464, 192, 345, 320, 460, 11115, 96, 160,
      230],
    ![768, 1296, 528, 480, 2472, 288, 192, 648, 4472, 144, 1648, 192, 96, 10944, 824, 96],
    ![1280, 2160, 880, 800, 4120, 480, 320, 1080, 1648, 240, 8552, 320, 160, 824, 12984,
      160],
    ![1840, 928, 3442, 1150, 480, 5044, 460, 464, 192, 2522, 320, 9168, 230, 96, 160,
      13292]]

private def W : Matrix I J ℤ :=
  ![![768, 1536, 1280, 3712, 2760, 1840, 3680, 1840],
    ![1296, 2592, 2160, 6264, 1392, 928, 1856, 928],
    ![528, 1056, 880, 2552, 5163, 3442, 2530, 1265],
    ![480, 960, 800, 2320, 1725, 1150, 6654, 3327],
    ![2472, 4944, 4120, 3240, 720, 480, 960, 480],
    ![288, 576, 480, 1392, 7566, 5044, 1380, 690],
    ![192, 384, 320, 928, 690, 460, 9628, 4814],
    ![648, 1296, 1080, 11840, 696, 464, 928, 464],
    ![4472, 8944, 1648, 1296, 288, 192, 384, 192],
    ![144, 288, 240, 696, 12491, 2522, 690, 345],
    ![1648, 3296, 8552, 2160, 480, 320, 640, 320],
    ![192, 384, 320, 928, 5044, 9168, 920, 460],
    ![96, 192, 160, 464, 345, 230, 4814, 11115],
    ![10944, 4472, 824, 648, 144, 96, 192, 96],
    ![824, 1648, 12984, 1080, 240, 160, 320, 160],
    ![96, 192, 160, 464, 2522, 13292, 460, 230]]

private def qb : J → ℤ :=
  ![144, 288, 240, 696, 3783, 2522, 690, 345]

private def qf : J → ℤ :=
  ![144, 288, 240, 696, 12491, 2522, 690, 345]

private def weights : J → ℤ :=
  ![96, 192, 160, 464, 345, 230, 460, 230]

private def lb : I → ℤ :=
  ![5808, 7624, 0, 0, 4544, 1, 7983, 0, 76, 0, 0, 0, 0, 0, 0, 0]

private def lf : I → ℤ :=
  ![11616, 15248, 5809, 13791, 9088, 2, 15966, 7624, 152, 1, 11864, 11612, 16691, 8784,
    14640, 5806]

private def mb : Matrix I J ℤ :=
  ![![-96, -192, -160, -464, -2523, -1682, -460, -230],
    ![-126, -252, -210, -609, -3312, -2208, -604, -302], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![-75, -150, -125, -363, -1974, -1316, -360, -180],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![-132, -264, -220, -638, -3468, -2312, -632, -316],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![-1, -2, -2, -6, -33, -22, -6, -3],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

private def mf : Matrix I J ℤ :=
  ![![-96, -192, -160, -464, -8331, -1682, -460, -230],
    ![-126, -252, -210, -609, -10936, -2208, -604, -302],
    ![-48, -96, -80, -232, -4166, -841, -230, -115],
    ![-114, -228, -190, -551, -9891, -1997, -546, -273],
    ![-75, -150, -125, -363, -6518, -1316, -360, -180], ![0, 0, 0, 0, -1, 0, 0, 0],
    ![-132, -264, -220, -638, -11451, -2312, -632, -316],
    ![-63, -126, -105, -304, -5468, -1104, -302, -151],
    ![-1, -2, -2, -6, -109, -22, -6, -3], ![0, 0, 0, 0, 0, 0, 0, 0],
    ![-98, -196, -163, -474, -8509, -1718, -470, -235],
    ![-96, -192, -160, -464, -8328, -1681, -460, -230],
    ![-138, -276, -230, -667, -11971, -2417, -661, -330],
    ![-72, -145, -121, -351, -6300, -1272, -348, -174],
    ![-121, -242, -201, -585, -10500, -2120, -580, -290],
    ![-48, -96, -80, -232, -4164, -840, -230, -115]]

private def castM {m n : Type*} (x : Matrix m n ℤ) : Matrix m n ℚ := fun i j =>
  (x i j : ℚ)

private def castV {n : Type*} (x : n → ℤ) : n → ℚ := fun i => (x i : ℚ)

private def Q (a b : J → ℤ) : ℤ :=
  ∑ j, a j * b j

private def solution (b : J → ℤ) (i : I) : ℚ :=
  (Q (W i) b : ℚ) / 17416

private def good (i : I) : Prop :=
  (∀ j : I, (castM U * A) i j = (17416 : ℚ) * (1 : Matrix I I ℚ) i j) ∧
    (∀ j : J, (A * castM W) i j = (17416 : ℚ) * B i j) ∧
      (∀ j : J, W i j = lf i * qf j + 17416 * mf i j) ∧
        (deg i ≥ 3 → ∀ j : J, W i j = 2 * lb i * qb j + 17416 * mb i j)

private instance instPoissonCertificate (i : I) : Decidable (good i) := by
  unfold good
  infer_instance

private lemma good0 : good 0 := by decide +kernel

private lemma good1 : good 1 := by decide +kernel

private lemma good2 : good 2 := by decide +kernel

private lemma good3 : good 3 := by decide +kernel

private lemma good4 : good 4 := by decide +kernel

private lemma good5 : good 5 := by decide +kernel

private lemma good6 : good 6 := by decide +kernel

private lemma good7 : good 7 := by decide +kernel

private lemma good8 : good 8 := by decide +kernel

private lemma good9 : good 9 := by decide +kernel

private lemma good10 : good 10 := by decide +kernel

private lemma good11 : good 11 := by decide +kernel

private lemma good12 : good 12 := by decide +kernel

private lemma good13 : good 13 := by decide +kernel

private lemma good14 : good 14 := by decide +kernel

private lemma good15 : good 15 := by decide +kernel

private lemma allGood (i : I) : good i := by
  fin_cases i
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15

private lemma identities :
    castM U * A = (17416 : ℚ) • (1 : Matrix I I ℚ) ∧ A * castM W = (17416 : ℚ) • B :=
  ⟨Matrix.ext fun i j => (allGood i).1 j, Matrix.ext fun i j => (allGood i).2.1 j⟩

private lemma solEq (b : J → ℤ) : solution b = (17416 : ℚ)⁻¹ • ((castM W) *ᵥ (castV b)) := by
  funext i; change (Q (W i) b : ℚ) / 17416 = _; unfold Q; push_cast
  rw [div_eq_inv_mul]; rfl

private lemma harmonic (b : J → ℤ) : A *ᵥ (solution b) = B *ᵥ (castV b) := by
  rw [solEq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, identities.2, Matrix.smul_mulVec,
    smul_smul]
  norm_num

private lemma unique (b : J → ℤ) (z : I → ℚ) (h : A *ᵥ z = B *ᵥ (castV b)) :
    z = solution b := by
  have e := congrArg (fun y => (castM U) *ᵥ y) (h.trans (harmonic b).symm)
  change (castM U) *ᵥ (A *ᵥ z) = (castM U) *ᵥ (A *ᵥ (solution b)) at e
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, identities.1, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at e
  funext i; have y := congrFun e i; change (17416 : ℚ) * z i = 17416 * solution b i at y
  linarith

private lemma lin (b a c : J → ℤ) (k l : ℤ) (w : J → ℤ)
    (e : ∀ j, w j = k * a j + l * c j) : Q w b = k * Q a b + l * Q c b := by
  unfold Q
  simp only [e, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private lemma pure (b a w : J → ℤ) (k : ℤ) (e : ∀ j, w j = k * a j) : Q w b = k * Q a b :=
  by unfold Q; simp only [e, Finset.mul_sum, mul_assoc]

private lemma isInt (b : J → ℤ) (i : I) :
    (∃ z : ℤ, solution b i = z) ↔ (17416 : ℤ) ∣ Q (W i) b := by
  constructor
  · rintro ⟨z, h⟩; refine ⟨z, ?_⟩
    have e : ((Q (W i) b : ℤ) : ℚ) = 17416 * (z : ℚ) := by
      change (Q (W i) b : ℚ) / 17416 = z at h; linarith
    exact_mod_cast e
  · rintro ⟨z, h⟩; refine ⟨z, ?_⟩; rw [solution, h]; push_cast; ring

private lemma eqB :
    (∀ j : J, W 5 j = 2 * qb j) ∧
      (∀ j : J, W 9 j = qf j) ∧ (∀ j : J, W 0 j = 8 * weights j) :=
  by decide +kernel

private lemma extrema (b : J → ℤ) :
    solution b 0 = (Q weights b : ℚ) / 2177 ∧
      ((∀ i : I, 3 ≤ deg i → ∃ z : ℤ, solution b i = z) ↔ (8708 : ℤ) ∣ Q qb b) ∧
        ((∀ i : I, ∃ z : ℤ, solution b i = z) ↔ (17416 : ℤ) ∣ Q qf b) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [solution, pure _ _ _ _ eqB.2.2]; push_cast; ring
  · intro h; have hh := (isInt b 5).mp (h _ (by decide)); rw [pure _ _ _ _ eqB.1] at hh
    omega
  · rintro ⟨k, h⟩ i hi; apply (isInt ..).mpr
    rw [lin _ _ _ _ _ _ ((allGood i).2.2.2 hi), h]; exact ⟨lb i * k + Q (mb i) b, by ring⟩
  · intro h; have hh := (isInt b 9).mp (h _)
    rwa [show W 9 = qf from funext eqB.2.1] at hh
  · rintro ⟨k, h⟩ i; apply (isInt ..).mpr; rw [lin _ _ _ _ _ _ (allGood i).2.2.1, h]
    exact ⟨lf i * k + Q (mf i) b, by ring⟩

private def bezB : J → ℤ :=
  ![-11138204, 0, 5569102, 397793, -2523, -1, 0, 0]

private def bezF : J → ℤ :=
  ![160300, 0, -80150, -5725, 11, 0, 0, 0]

private lemma onto :
    (∀ a : ℤ, ∃ b : J → ℤ, Q qb b ≡ a [ZMOD 8708]) ∧
      ∀ a : ℤ, ∃ b : J → ℤ, Q qf b ≡ a [ZMOD 17416] := by
  have hom (u b : J → ℤ) (a : ℤ) : Q u (fun j => a * b j) = a * Q u b := by
    unfold Q
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have d1 : Q qb bezB ≡ 1 [ZMOD 8708] := by decide +kernel
  have d2 : Q qf bezF ≡ 1 [ZMOD 17416] := by decide +kernel
  constructor
  · intro a
    exact ⟨fun j => a * bezB j, by rw [hom]; simpa only [mul_one] using d1.mul_left a⟩
  · intro a
    exact ⟨fun j => a * bezF j, by rw [hom]; simpa only [mul_one] using d2.mul_left a⟩

private lemma solved (b : J → ℤ) :
    (∃! z : I → ℚ, A *ᵥ z = B *ᵥ castV b) ∧
      ∀ z : I → ℚ,
        A *ᵥ z = B *ᵥ castV b →
          z 0 = (Q weights b : ℚ) / 2177 ∧
            ((∀ i : I, 3 ≤ deg i → ∃ t : ℤ, z i = t) ↔ (8708 : ℤ) ∣ Q qb b) ∧
              ((∀ i : I, ∃ t : ℤ, z i = t) ↔ (17416 : ℤ) ∣ Q qf b) := by
  refine ⟨⟨solution b, harmonic b, fun z h => unique b z h⟩, ?_⟩; intro z hz
  rw [unique b z hz]; exact extrema b

/-- **Integral Poisson boundary data for eight 3-adic disks.**
Take disks centered at $0,27,9,3,1,10,2,11$ with radii $3^{-d}$ and respective
depths $5,4,5,3,4,5,3,4$. Join each disk to its containing residue disks up
to depth zero. Edges of one depth step have length one in units of $\log 3$.
Prescribe arbitrary integers $b_a$ at the eight leaves. There is a unique
harmonic extension, with zero sum of outgoing slopes at every interior vertex.
At depth zero the harmonic weights have common denominator $2177$ and
numerators $96,192,160,464,345,230,460,230$ in order of the centers.

Put $Q=144b_0+288b_{27}+240b_9+696b_3+3783b_1+2522b_{10}+690b_2+345b_{11}$.
The extension is integral at all six branch vertices precisely when
$Q\equiv0\pmod{8708}$. It is integral at all sixteen interior vertices
precisely when $Q+8708b_1\equiv0\pmod{17416}$. Both congruence maps are
surjective, so both quotient groups are cyclic of the stated orders.

Source: Matthew Baker,
[An introduction to Berkovich analytic spaces and non-archimedean potential theory on curves](https://swc-math.github.io/aws/2007/BakerNotesMarch21.pdf#page=25),
§3.2, p. 22, and §3.3, Propositions 3.3.7 and 3.3.9, pp. 24–25. The slope equation
and Poisson extension come from the lecture. The weights and integral obstructions
are derived for these disks. -/
public theorem integral_poisson_boundary_lattices_for_eight_three_adic_disks :
    let u : Fin 16 → ℕ × ℕ :=
      ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩, ⟨3, 1⟩,
        ⟨3, 9⟩, ⟨3, 10⟩, ⟨3, 11⟩, ⟨4, 0⟩, ⟨4, 9⟩, ⟨4, 10⟩]
    let v : Fin 8 → ℕ × ℕ :=
      ![⟨5, 0⟩, ⟨4, 27⟩, ⟨5, 9⟩, ⟨3, 3⟩, ⟨4, 1⟩, ⟨5, 10⟩, ⟨3, 2⟩, ⟨4, 11⟩]
    let e (x y : ℕ × ℕ) : Bool :=
      decide (x.1 + 1 = y.1 ∧ y.2 % 3 ^ x.1 = x.2 ∨ y.1 + 1 = x.1 ∧ x.2 % 3 ^ y.1 = y.2)
    let d (i : Fin 16) : ℕ :=
      (univ.filter fun j : Fin 16 => e (u i) (u j)).card +
        (univ.filter fun j : Fin 8 => e (u i) (v j)).card
    let L : Matrix (Fin 16) (Fin 16) ℚ := fun i j =>
      if i = j then (d i : ℚ) else if e (u i) (u j) then -1 else 0
    let R : Matrix (Fin 16) (Fin 8) ℚ := fun i j => if e (u i) (v j) then 1 else 0
    let q (b : Fin 8 → ℤ) : ℤ :=
      ∑ j, (![144, 288, 240, 696, 3783, 2522, 690, 345] : Fin 8 → ℤ) j * b j
    let q' (b : Fin 8 → ℤ) : ℤ := q b + 8708 * b 4
    (∀ b : Fin 8 → ℤ,
        (∃! z : Fin 16 → ℚ, L *ᵥ z = R *ᵥ (fun j => (b j : ℚ))) ∧
          ∀ z : Fin 16 → ℚ,
            L *ᵥ z = R *ᵥ (fun j => (b j : ℚ)) →
              z 0 =
                  (∑ j : Fin 8,
                      (![96, 192, 160, 464, 345, 230, 460, 230] : Fin 8 → ℚ) j * b j) /
                    2177 ∧
                ((∀ i : Fin 16, 3 ≤ d i → ∃ t : ℤ, z i = t) ↔ (8708 : ℤ) ∣ q b) ∧
                  ((∀ i : Fin 16, ∃ t : ℤ, z i = t) ↔ (17416 : ℤ) ∣ q' b)) ∧
      (∀ a : ℤ, ∃ b : Fin 8 → ℤ, q b ≡ a [ZMOD 8708]) ∧
        ∀ a : ℤ, ∃ b : Fin 8 → ℤ, q' b ≡ a [ZMOD 17416] := by
  intro u v e d L R q q'; have hd : d = deg := funext fun i => (degrees i).symm
  have hL : L = A := by
    change
      (fun i j =>
          if i = j then (d i : ℚ) else if adj (inner i) (inner j) then -1 else 0) =
        A
    rw [hd]; rfl
  have hq : ∀ b : J → ℤ, q' b = Q qf b := by
    intro b; change Q qb b + 8708 * b 4 = Q qf b
    unfold Q; simp [Fin.sum_univ_succ, qb, qf]; ring
  refine ⟨?_, onto.1, ?_⟩
  · intro b; rw [hL, hd, hq]; have a := solved b; refine ⟨a.1, ?_⟩; intro z hz
    have h := a.2 z hz; refine ⟨h.1.trans ?_, h.2⟩; congr 1; unfold Q; push_cast
    apply Finset.sum_congr rfl; intro j _; fin_cases j <;> norm_num [weights]
  · intro a; obtain ⟨b, h⟩ := onto.2 a; exact ⟨b, by rw [hq]; exact h⟩


end ThreeAdicPoissonBoundary
