/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # A discriminant-nine order inside the Eisenstein quaternion lattice -/

namespace MetaMathlibExt
set_option maxRecDepth 32768
open Matrix Finset
private abbrev V (R : Type) :=
  Fin 4 → R

private def mul {R : Type} [CommRing R] (x y : V R) : V R :=
  ![(x 0) * (y 0) - (x 1) * (y 1) - (x 2) * (y 2) + (x 3) * (y 2) - (x 3) * (y 3),
    (x 0) * (y 1) + (x 1) * (y 0) - (x 1) * (y 1) - (x 2) * (y 3) + (x 3) * (y 2),
    (x 0) * (y 2) - (x 1) * (y 2) + (x 1) * (y 3) + (x 2) * (y 0) - (x 3) * (y 1),
    (x 0) * (y 3) - (x 1) * (y 2) + (x 2) * (y 1) + (x 3) * (y 0) - (x 3) * (y 1)]

private def submul (x y : V ℤ) : V ℤ :=
  ![(x 0) * (y 0) - (x 1) * (y 1) - 9 * (x 2) * (y 2) - 6 * (x 2) * (y 3) -
        3 * (x 3) * (y 2) -
      3 * (x 3) * (y 3),
    (x 0) * (y 1) + (x 1) * (y 0) - (x 1) * (y 1) - 3 * (x 2) * (y 3) + 3 * (x 3) * (y 2),
    (x 0) * (y 2) + (x 1) * (y 2) + (x 1) * (y 3) + (x 2) * (y 0) - 2 * (x 2) * (y 1) -
      (x 3) * (y 1),
    (x 0) * (y 3) - 3 * (x 1) * (y 2) - 2 * (x 1) * (y 3) + 3 * (x 2) * (y 1) +
        (x 3) * (y 0) +
      (x 3) * (y 1)]

private def norm {R : Type} [CommRing R] (x : V R) :=
  x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2 - x 2 * x 3 + x 3 ^ 2

private def tr {R : Type} [CommRing R] (x : V R) :=
  2 * x 0 - x 1

private def starQ {R : Type} [CommRing R] (x : V R) : V R :=
  ![x 0 - x 1, -x 1, -x 2, -x 3]

private def idQ {R : Type} [CommRing R] : V R :=
  ![1, 0, 0, 0]

private def lin (x : V ℤ) : V ℤ :=
  ![x 0, x 1, 3 * x 2 + 2 * x 3, x 3]

private def lift (x : V ℤ) : V ℚ := fun i ↦ (x i : ℚ)

private def O :=
  Set.range (fun a : V ℤ ↦ lift (lin a))

private def M :=
  Set.range lift

private def bf (i : Fin 4) : V ℤ := fun j ↦ if j = i then 1 else 0

private def G (m : V ℤ → V ℤ → V ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
  tr (m (bf i) (bf j))

private def rawG (f : V ℤ → V ℤ) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
  tr (mul (f (bf i)) (f (bf j)))

private theorem closedO (a b : V ℤ) : lin (submul a b) = mul (lin a) (lin b) := by
  funext i
  fin_cases i <;> simp [lin, submul, mul] <;> ring

private theorem prodLift (a b : V ℤ) : mul (lift a) (lift b) = lift (mul a b) := by
  funext i
  fin_cases i <;> simp [mul, lift]

private def emb (x : V ℚ) : QuaternionAlgebra ℚ (-1) 0 (-3) :=
  ⟨x 0 - x 1 / 2, x 2 - x 3 / 2, x 1 / 2, x 3 / 2⟩

private theorem embMul (a b : V ℚ) : emb (mul a b) = emb a * emb b := by
  apply QuaternionAlgebra.ext <;> simp [mul, emb, QuaternionAlgebra.mk_mul_mk] <;> ring

private theorem normMul {R : Type} [CommRing R] (a b : V R) :
    norm (mul a b) = norm a * norm b := by simp [mul, norm]; ring

private theorem leftInv {R : Type} [CommRing R] (a : V R) :
    mul a (starQ a) = ![norm a, 0, 0, 0] ∧ mul (starQ a) a = ![norm a, 0, 0, 0] := by
  constructor <;> funext i <;> fin_cases i <;> simp [mul, norm, starQ] <;> ring

private theorem obstruct (a : V ℤ) (h : 9 ∣ norm a) (i : Fin 4) : 3 ∣ a i := by
  let v : V (ZMod 9) := fun j ↦ (a j : ZMod 9);
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm a) 9).mpr h
  have nz : norm v = 0 := by unfold norm at *; push_cast at z; exact z
  have certified :
    ∀ w : V (ZMod 9),
      norm w = 0 → ∀ j : Fin 4, ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (w j) = 0 :=
    by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp; simpa [v] using certified v nz i

private theorem thirds (x : V ℚ) (a : V ℤ) (z : ℤ) (h : ∀ i, 3 * x i = (a i : ℚ))
    (hz : norm x = (z : ℚ)) : x ∈ M := by
  have e : ((norm a : ℤ) : ℚ) = 9 * z := by
    unfold norm at *; push_cast
    rw [← h 0, ← h 1, ← h 2, ← h 3]; linear_combination 9 * hz
  have d : 9 ∣ norm a := ⟨z, by exact_mod_cast e⟩
  refine ⟨fun i ↦ a i / 3, ?_⟩; funext i; have v := Int.ediv_mul_cancel (obstruct a d i);
  have v' : ((a i / 3 : ℤ) : ℚ) * 3 = (a i : ℚ) := by exact_mod_cast v
  change ((a i / 3 : ℤ) : ℚ) = x i; linarith [h i]

private theorem contained (L : AddSubgroup (V ℚ)) (base : O ⊆ L)
    (closed : ∀ x ∈ L, ∀ y ∈ L, mul x y ∈ L)
    (integ : ∀ x ∈ L, ∃ t n : ℤ, tr x = (t : ℚ) ∧ norm x = (n : ℚ)) : (L : Set (V ℚ)) ⊆ M := by
  intro x hx;
  have vals (i : Fin 4) : ∃ t : ℤ, tr (mul x (lift (lin (bf i)))) = (t : ℚ) := by
    obtain ⟨t, _, e, _⟩ := integ _ (closed x hx _ (base ⟨_, rfl⟩)); exact ⟨t, e⟩
  obtain ⟨a, h0⟩ := vals 0; obtain ⟨b, h1⟩ := vals 1; obtain ⟨c, h2⟩ := vals 2;
  obtain ⟨d, h3⟩ := vals 3; obtain ⟨_, z, _, nz⟩ := integ x hx
  apply thirds x ![a - b, -a - 2 * b, -d, c - 2 * d] z _ nz
  norm_num [bf, lin, lift, mul, tr] at h0 h1 h2 h3; intro i; fin_cases i <;> simp <;> linarith

private def off (a : V ℤ) :=
  a 2 - 2 * a 3

private theorem linMem (a : V ℤ) : lift a ∈ O ↔ 3 ∣ off a := by
  constructor
  · rintro ⟨b, h⟩;
    have eq (i : Fin 4) : lin b i = a i := Rat.intCast_injective (congrFun h i);
    refine ⟨b 2, ?_⟩; unfold off; rw [← eq 2, ← eq 3]; dsimp [lin]; ring
  · rintro ⟨d, e⟩; refine ⟨![a 0, a 1, d, a 3], ?_⟩; apply congrArg lift; funext i;
    fin_cases i <;> simp [lin]; unfold off at e; omega

private theorem gap (L : AddSubgroup (V ℚ)) (base : O ⊆ L) (bound : (L : Set (V ℚ)) ⊆ M) :
    (L : Set (V ℚ)) = O ∨ (L : Set (V ℚ)) = M := by
  by_cases sub : (L : Set (V ℚ)) ⊆ O
  · exact Or.inl (Set.Subset.antisymm sub base)
  · obtain ⟨v, hv, out⟩ := Set.not_subset.mp sub; obtain ⟨a, rfl⟩ := bound hv
    have nd : ¬3 ∣ off a := fun h ↦ out ((linMem _).mpr h)
    have inv : 3 ∣ 1 - off a * off a := by
      have m : (off a) % 3 = 1 ∨ (off a) % 3 = 2 := by omega
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.mul_emod];
      rcases m with m | m <;> rw [m] <;> decide
    right; apply Set.Subset.antisymm bound; rintro _ ⟨b, rfl⟩; let t := off a * off b;
    let c : V ℤ := fun i ↦ b i - t * a i
    have e : off c = off b * (1 - off a * off a) := by unfold c t off; ring
    have hc : lift c ∈ L := base ((linMem _).mpr (e.symm ▸ dvd_mul_of_dvd_right inv _))
    have ht := L.zsmul_mem hv t;
    have z : lift c + t • lift a = lift b := by funext i; simp [c, lift, zsmul_eq_mul]
    exact z ▸ L.add_mem hc ht

private theorem dets : (rawG lin).det = -81 ∧ (rawG id).det = -9 := by
  have e : rawG lin = !![2, -1, 0, 0; -1, -1, 0, 0; 0, 0, -18, -9; 0, 0, -9, -6] := by
    decide +kernel
  have f : rawG id = !![2, -1, 0, 0; -1, -1, 0, 0; 0, 0, -2, 1; 0, 0, 1, -2] := by
    decide +kernel
  rw [e, f];
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Fin.succAbove]

private def inside (S : Set (V ℚ)) (x : V ℚ) :=
  x ∈ S ∧ ∃ y ∈ S, mul x y = idQ ∧ mul y x = idQ

private theorem nonnegN (a : V ℤ) : 0 ≤ norm a := by
  unfold norm
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 2 - a 3), sq_nonneg (a 0), sq_nonneg (a 1),
    sq_nonneg (a 2), sq_nonneg (a 3)]

private theorem normOne {S : Set (V ℚ)} (s : S ⊆ M) {a : V ℤ} (h : inside S (lift a)) :
    norm a = 1 := by
  obtain ⟨_, b, hb, ab, _⟩ := h; obtain ⟨b, rfl⟩ := s hb; rw [prodLift] at ab
  have v : mul a b = idQ := by
    funext i; apply Rat.intCast_injective
    exact (congrFun ab i).trans (by fin_cases i <;> rfl)
  have m : norm a * norm b = 1 :=
    (normMul a b).symm.trans ((congrArg norm v).trans (by decide))
  have le := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (show norm a ∣ 1 from ⟨norm b, m.symm⟩)
  have nz : norm a ≠ 0 := by intro z; rw [z, zero_mul] at m; exact zero_ne_one m
  have n := nonnegN a; omega

private theorem invLift (a : V ℤ) (h : norm a = 1) :
    mul (lift a) (lift (starQ a)) = idQ ∧ mul (lift (starQ a)) (lift a) = idQ := by
  obtain ⟨u, v⟩ := leftInv a; rw [h] at u v; rw [prodLift, prodLift, u, v];
  constructor <;> funext i <;> fin_cases i <;> decide

private theorem um (a : V ℤ) : inside M (lift a) ↔ norm a = 1 :=
  ⟨normOne (fun _ e ↦ e), fun h ↦ ⟨⟨a, rfl⟩, lift (starQ a), ⟨_, rfl⟩, invLift a h⟩⟩

private theorem uo (a : V ℤ) : inside O (lift a) ↔ 3 ∣ off a ∧ norm a = 1 := by
  have sub : O ⊆ M := by rintro _ ⟨b, rfl⟩; exact ⟨_, rfl⟩
  constructor
  · intro h; exact ⟨(linMem a).mp h.1, normOne sub h⟩
  · rintro ⟨div, h⟩;
    refine ⟨(linMem _).mpr div, lift (starQ a), (linMem _).mpr ?_, invLift a h⟩;
    have e : off (starQ a) = -off a := by simp [starQ, off]; ring
    rw [e]; exact dvd_neg.mpr div

private def small : Finset (V ℤ) :=
  {![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
    ![1, 1, 0, 0]}

private def big :=
  small ∪ small.image (fun v : V ℤ ↦ ![0, 0, v 0, v 1])

private theorem firstBound (a b c d : ℤ)
    (h : a ^ 2 - a * b + b ^ 2 + c ^ 2 - c * d + d ^ 2 = 1) : -1 ≤ a ∧ a ≤ 1 := by
  have t : 3 * a ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (2 * b - a), sq_nonneg (2 * c - d), sq_nonneg d]
  constructor
  · by_contra! e; have m : a ≤ -2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a - 2 by omega) (show 0 ≤ -a + 2 by omega)]
  · by_contra! e; have m : 2 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ a + 2 by omega)]

private def decV (v : Fin 4 → Fin 3) : V ℤ := fun j ↦ (v j : ℕ) - (1 : ℤ)

private theorem lists (a : V ℤ) :
    (inside M (lift a) ↔ a ∈ big) ∧ (inside O (lift a) ↔ a ∈ small) := by
  have fw (h : norm a = 1) : a ∈ big ∧ (3 ∣ off a ↔ a ∈ small) := by
    have b (i : Fin 4) : -1 ≤ a i ∧ a i ≤ 1 := by
      unfold norm at h; fin_cases i
      · exact firstBound _ _ _ _ h
      · apply firstBound (a 1) (a 0) (a 2) (a 3); linear_combination h
      · apply firstBound (a 2) (a 3) (a 0) (a 1); linear_combination h
      · apply firstBound (a 3) (a 2) (a 0) (a 1); linear_combination h
    let f (i : Fin 4) : Fin 3 := ⟨(a i + 1).toNat, by have := b i; omega⟩
    have e : decV f = a := by funext i; have := b i; dsimp [decV, f]; omega
    have cert :=
      (by decide +kernel :
          ∀ f : Fin 4 → Fin 3,
            norm (decV f) = 1 → decV f ∈ big ∧ (3 ∣ off (decV f) ↔ decV f ∈ small))
        f;
    rw [e] at cert; exact cert h
  have back : (∀ b ∈ big, norm b = 1) ∧ (∀ b ∈ small, 3 ∣ off b ∧ norm b = 1) := by
    decide +kernel
  rw [um, uo]; exact ⟨⟨fun h ↦ (fw h).1, back.1 a⟩, ⟨fun h ↦ (fw h.2).2.mp h.1, back.2 a⟩⟩

private def lines :=
  univ.filter (fun v : Fin 4 → ZMod 3 ↦ ∃ i : Fin 4, v i = 1 ∧ ∀ j : Fin 4, j < i → v j = 0)

private def passes (m : V ℤ → V ℤ → V ℤ) (v : Fin 4 → ZMod 3) : Bool :=
  let a (i : Fin 4) : ℤ := (v i).val
  let spans (x : V ℤ) := ∃ c : ZMod 3, ∀ i : Fin 4, (x i : ZMod 3) = c * v i
  decide
    ((∀ i : Fin 4, spans (m a (bf i)) ∧ spans (m (bf i) a)) ∧
      (∀ i : Fin 4, 3 ∣ m a a i) ∧ spans (fun i ↦ m a a i / 3))

private theorem scan :
    lines.card = 40 ∧
      lines.filter (fun v ↦ passes submul v = true) = {![0, 0, 1, 0]} ∧
        lines.filter (fun v ↦ passes mul v = true) = ∅ :=
  by decide +kernel

private def line (v : Fin 4 → ZMod 3) : Finset (Fin 4 → ZMod 3) :=
  {0, v, -v}

private theorem lineC :
    (∀ v : Fin 4 → ZMod 3, v ≠ 0 → ∃ w ∈ lines, v = w ∨ v = -w) ∧
      (∀ v ∈ lines, (line v).card = 3) ∧
        (∀ v ∈ lines, ∀ w ∈ lines, line v = line w → v = w) := by
  have a : ∀ v ∈ (univ : Finset (Fin 4 → ZMod 3)), v = 0 ∨ v ∈ lines ∨ -v ∈ lines := by
    decide +kernel
  have b : ∀ v ∈ lines, (line v).card = 3 := by decide +kernel
  have c : ∀ v ∈ lines, ∀ w ∈ lines, v ∈ line w → v = w := by decide +kernel
  refine ⟨?_, b, ?_⟩
  · intro v nz; rcases a v (mem_univ v) with h | h | h
    · exact (nz h).elim
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨-v, h, Or.inr (neg_neg v).symm⟩
  · intro v hv w hw eq; apply c v hv w hw; rw [← eq]; simp [line]

private theorem classifyLines (s : Finset (Fin 4 → ZMod 3)) (z : 0 ∈ s)
    (neg : ∀ v ∈ s, -v ∈ s) (sz : s.card = 3) : ∃! v, v ∈ lines ∧ s = line v := by
  obtain ⟨v, hv, nz⟩ : ∃ v ∈ s, v ≠ 0 := by
    by_contra! h
    have sub : s ⊆ {0} := fun a ha ↦ mem_singleton.mpr (h a ha); have e := card_le_card sub;
    rw [sz, card_singleton] at e; omega
  obtain ⟨w, hw, e⟩ := lineC.1 v nz
  have wmem : w ∈ s := by
    rcases e with rfl | rfl
    · exact hv
    · simpa using neg _ hv
  have sub : line w ⊆ s := by
    intro a h
    simp only [line, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact z
    · exact wmem
    · exact neg _ wmem
  have eq : line w = s := eq_of_subset_of_card_le sub (by rw [sz, lineC.2.1 w hw])
  refine ⟨w, ⟨hw, eq.symm⟩, ?_⟩; rintro v ⟨vline, e⟩;
  exact lineC.2.2 v vline w hw (e.symm.trans eq.symm)

private theorem indexThree (a : V ℤ) : ∃! k : Fin 3, 3 ∣ off a - (k.val : ℤ) := by
  let k : Fin 3 := ⟨(off a % 3).toNat, by omega⟩;
  have eq : (k.val : ℤ) = off a % 3 := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · change 3 ∣ off a - (k.val : ℤ); rw [eq]; omega
  · intro j hj; change 3 ∣ off a - (j.val : ℤ) at hj; apply Fin.ext; have := j.isLt; omega

/-- **The index-three overorder of the discriminant-nine quaternion order**

Take $i^2=-1,j^2=-3,ij=-ji$, $w=(-1+j)/2$, $E=\mathbb Z[w]$, and write an element
as $a+bw+i(c+dw)$. In the maximal lattice $M=E+iE$ the suborder
$O=E+\mathbb Z(3i)+\mathbb Z i(2+w)$ is characterized by $3\mid c-2d$; the quotient
has three additive classes. The trace determinants are $-81$ for $O$ and $-9$ for $M$,
giving reduced discriminants $9,3$. Every multiplicatively closed additive overgroup of
$O$ with integral reduced traces and norms equals $O$ or $M$. In the index-three search,
the 40 directions have first nonzero coordinate 1 modulo 3. Requiring left and right
products with every basis element and the square of the extra generator to belong to
the enlarged lattice leaves only $(0,0,1,0)$ for $O$, and no direction for $M$.
The six units of $O$ are $\pm1,\pm w,\pm(1+w)$; $M$ has these and their left multiples
by $i$. The norm is $a^2-ab+b^2+c^2-cd+d^2$.

Source: posed as an exercise in John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=352),
Exercise 20.11(a), p. 332. The overorders and units are determined here. -/
public theorem the_index_three_overorder_of_the_discriminant_nine_quaternion_order :
    let m {R : Type} [CommRing R] (x y : Fin 4 → R) : Fin 4 → R :=
      ![(x 0) * (y 0) - (x 1) * (y 1) - (x 2) * (y 2) + (x 3) * (y 2) - (x 3) * (y 3),
        (x 0) * (y 1) + (x 1) * (y 0) - (x 1) * (y 1) - (x 2) * (y 3) + (x 3) * (y 2),
        (x 0) * (y 2) - (x 1) * (y 2) + (x 1) * (y 3) + (x 2) * (y 0) - (x 3) * (y 1),
        (x 0) * (y 3) - (x 1) * (y 2) + (x 2) * (y 1) + (x 3) * (y 0) - (x 3) * (y 1)]
    let prodO (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
      ![(x 0) * (y 0) - (x 1) * (y 1) - 9 * (x 2) * (y 2) - 6 * (x 2) * (y 3) -
            3 * (x 3) * (y 2) -
          3 * (x 3) * (y 3),
        (x 0) * (y 1) + (x 1) * (y 0) - (x 1) * (y 1) - 3 * (x 2) * (y 3) + 3 * (x 3) * (y 2),
        (x 0) * (y 2) + (x 1) * (y 2) + (x 1) * (y 3) + (x 2) * (y 0) - 2 * (x 2) * (y 1) -
          (x 3) * (y 1),
        (x 0) * (y 3) - 3 * (x 1) * (y 2) - 2 * (x 1) * (y 3) + 3 * (x 2) * (y 1) +
            (x 3) * (y 0) +
          (x 3) * (y 1)]
    let e (x : Fin 4 → ℚ) : QuaternionAlgebra ℚ (-1) 0 (-3) :=
      ⟨x 0 - x 1 / 2, x 2 - x 3 / 2, x 1 / 2, x 3 / 2⟩
    let l (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![a 0, a 1, 3 * a 2 + 2 * a 3, a 3]
    let f (a : Fin 4 → ℤ) (i : Fin 4) : ℚ := a i
    let O := Set.range (fun a ↦ f (l a));
    let M := Set.range f
    let b (i j : Fin 4) : ℤ := if j = i then 1 else 0
    let T (s : (Fin 4 → ℤ) → (Fin 4 → ℤ)) : Matrix (Fin 4) (Fin 4) ℤ := fun i j ↦
      let x := m (s (b i)) (s (b j));
      2 * x 0 - x 1
    let U (S : Set (Fin 4 → ℚ)) (x : Fin 4 → ℚ) :=
      x ∈ S ∧ ∃ y ∈ S, m x y = ![1, 0, 0, 0] ∧ m y x = ![1, 0, 0, 0]
    let small : Finset (Fin 4 → ℤ) :=
      {![-1, -1, 0, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0],
        ![1, 1, 0, 0]}
    let large := small ∪ small.image (fun a ↦ ![0, 0, a 0, a 1])
    let S :=
      univ.filter
        (fun v : Fin 4 → ZMod 3 ↦ ∃ i : Fin 4, v i = 1 ∧ ∀ j : Fin 4, j < i → v j = 0)
    let test (op : (Fin 4 → ℤ) → (Fin 4 → ℤ) → (Fin 4 → ℤ)) (v : Fin 4 → ZMod 3) : Bool :=
      let a (i : Fin 4) : ℤ := (v i).val
      let inLine (x : Fin 4 → ℤ) := ∃ c : ZMod 3, ∀ i : Fin 4, (x i : ZMod 3) = c * v i
      decide
        ((∀ i : Fin 4, inLine (op a (b i)) ∧ inLine (op (b i) a)) ∧
          (∀ i : Fin 4, 3 ∣ op a a i) ∧ inLine (fun i ↦ op a a i / 3))
    (∀ x y, e (m x y) = e x * e y) ∧
      (∀ x y, l (prodO x y) = m (l x) (l y)) ∧
        (∀ a, f a ∈ O ↔ 3 ∣ a 2 - 2 * a 3) ∧
          (∀ a : Fin 4 → ℤ, ∃! k : Fin 3, 3 ∣ a 2 - 2 * a 3 - (k.val : ℤ)) ∧
            (T l).det = -81 ∧
              (T id).det = -9 ∧
                (∀ L : AddSubgroup (Fin 4 → ℚ),
                    O ⊆ L →
                      (∀ x ∈ L, ∀ y ∈ L, m x y ∈ L) →
                        (∀ x ∈ L,
                            ∃ t n : ℤ,
                              2 * x 0 - x 1 = (t : ℚ) ∧
                                x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 + x 2 ^ 2 - x 2 * x 3 +
                                    x 3 ^ 2 =
                                  (n : ℚ)) →
                          (L : Set (Fin 4 → ℚ)) = O ∨ (L : Set (Fin 4 → ℚ)) = M) ∧
                  (∀ a, (U M (f a) ↔ a ∈ large) ∧ (U O (f a) ↔ a ∈ small)) ∧
                    small.card = 6 ∧
                      large.card = 12 ∧
                        (∀ s : Finset (Fin 4 → ZMod 3),
                            0 ∈ s →
                              (∀ v ∈ s, -v ∈ s) → s.card = 3 → ∃! v, v ∈ S ∧ s = {0, v, -v}) ∧
                          S.card = 40 ∧
                            S.filter (fun v ↦ test prodO v = true) = {![0, 0, 1, 0]} ∧
                              S.filter (fun v ↦ test m v = true) = ∅ := by
  intro m op e l f o max b G U sm big S test
  refine
    ⟨embMul, closedO, linMem, indexThree, dets.1, dets.2, ?_, lists, by decide +kernel, by
      decide +kernel, classifyLines, scan⟩
  intro L h1 h2 h3; exact gap L h1 (contained L h1 h2 h3)

end MetaMathlibExt
