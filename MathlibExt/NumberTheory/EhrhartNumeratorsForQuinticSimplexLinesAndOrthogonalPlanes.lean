/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Box heights for a determinant-one quintic simplex
-/
namespace QuinticSimplexAge
open Finset
private instance instFivePrime : Fact (Nat.Prime 5) :=
  ⟨by decide⟩

private abbrev K :=
  ZMod 5

private abbrev J :=
  Fin 5

private abbrev V :=
  J → K

private abbrev I :=
  Fin 31

private def point : I → V :=
  ![![0, 0, 1, 4, 0], ![0, 1, 0, 4, 0], ![0, 1, 1, 3, 0], ![0, 1, 2, 2, 0],
    ![0, 1, 3, 1, 0], ![0, 1, 4, 0, 0], ![1, 0, 0, 4, 0], ![1, 0, 1, 3, 0],
    ![1, 0, 2, 2, 0], ![1, 0, 3, 1, 0], ![1, 0, 4, 0, 0], ![1, 1, 0, 3, 0],
    ![1, 1, 1, 2, 0], ![1, 1, 2, 1, 0], ![1, 1, 3, 0, 0], ![1, 1, 4, 4, 0],
    ![1, 2, 0, 2, 0], ![1, 2, 1, 1, 0], ![1, 2, 2, 0, 0], ![1, 2, 3, 4, 0],
    ![1, 2, 4, 3, 0], ![1, 3, 0, 1, 0], ![1, 3, 1, 0, 0], ![1, 3, 2, 4, 0],
    ![1, 3, 3, 3, 0], ![1, 3, 4, 2, 0], ![1, 4, 0, 0, 0], ![1, 4, 1, 4, 0],
    ![1, 4, 2, 3, 0], ![1, 4, 3, 2, 0], ![1, 4, 4, 1, 0]]

private def tag : I → Fin 3 :=
  ![0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 2, 2, 1, 1, 2, 0, 2, 0, 1, 2,
    2, 1]

private def affine (x : V) (k b : K) : V := fun j => k * x j + b

private def kernel (w : V) : Prop :=
  ∑ j, w j = 0

private def dot (v w : V) : K :=
  ∑ j, v j * w j

private def age (w : V) : ℕ :=
  (∑ j, (w j).val) / 5

private def line (v : V) : Finset V :=
  (univ : Finset (K × K)).image fun q => affine v q.1 q.2

private def fill (t : Fin 4 → K) : V :=
  ![t 0, t 1, t 2, t 3, -(t 0 + t 1 + t 2 + t 3)]

private def plane (v : V) : Finset V :=
  (univ.filter (fun t : Fin 4 → K => dot v (fill t) = 0)).image fill

private lemma memLine (v w : V) : w ∈ line v ↔ ∃ k b : K, affine v k b = w := by
  simp [line]

private lemma sumEq (w : V) : ∑ j, w j = w 0 + w 1 + w 2 + w 3 + w 4 := by
  rw [Fin.sum_univ_five]

private lemma memPlane (v w : V) : w ∈ plane v ↔ kernel w ∧ dot v w = 0 := by
  constructor
  · rintro h; obtain ⟨a, ha, rfl⟩ := mem_image.mp h; refine ⟨?_, (mem_filter.mp ha).2⟩
    unfold kernel; rw [sumEq]; simp [fill]
  · rintro ⟨h, hd⟩; let a : Fin 4 → K := fun j => w j.castSucc
    have e : fill a = w := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · change -(w 0 + w 1 + w 2 + w 3) = w 4; unfold kernel at h; rw [sumEq] at h
        linear_combination -h
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, by rwa [e]⟩, e⟩

private def orient (a : Fin 3 → K) : V :=
  ![a 0, a 1, a 2, -(a 0 + a 1 + a 2), 0]

private lemma normalization :
    ∀ a : Fin 3 → K, a ≠ 0 → ∃ i : I, ∃ z : K, z ≠ 0 ∧ affine (point i) z 0 = orient a :=
  by decide +kernel

private lemma lines (w : V) (hw : kernel w) (nn : ¬∀ j, w j = w 4) :
    ∃ i : I, ∃ z t : K, z ≠ 0 ∧ affine (point i) z t = w := by
  let a : Fin 3 → K := fun j => w (Fin.ofNat 5 j.val) - w 4
  have eq : affine (orient a) 1 (w 4) = w := by
    funext j; fin_cases j
    · change 1 * (w 0 - w 4) + w 4 = w 0; ring
    · change 1 * (w 1 - w 4) + w 4 = w 1; ring
    · change 1 * (w 2 - w 4) + w 4 = w 2; ring
    · change 1 * (-((w 0 - w 4) + (w 1 - w 4) + (w 2 - w 4))) + w 4 = w 3
      unfold kernel at hw; rw [sumEq] at hw; have z : (5 : K) = 0 := by decide
      linear_combination -hw + (w 4) * z
    · change 1 * 0 + w 4 = w 4; ring
  have nz : a ≠ 0 := by
    intro h; apply nn; intro j
    have z : orient (0 : Fin 3 → K) = 0 := by funext k; fin_cases k <;> decide
    have e := congrFun eq j; rw [h, z] at e; change 1 * 0 + w 4 = w j at e
    simpa using e.symm
  obtain ⟨i, z, h, e⟩ := normalization a nz; refine ⟨i, z, w 4, h, ?_⟩; rw [← e] at eq
  apply Eq.trans _ eq; funext j; simp [affine]

private lemma pointData :
    ∀ i : I, kernel (point i) ∧ (¬∀ j, point i j = point i 4) ∧ point i 4 = 0 := by
  unfold kernel; decide +kernel

private lemma separate :
    ∀ i j : I, ∀ z t : K, z ≠ 0 → affine (point i) z t = point j → i = j := by
  decide +kernel

private lemma distinct : Function.Injective (fun i : I => line (point i)) := by
  intro i j h; change line (point i) = line (point j) at h
  have mem : point j ∈ line (point i) := by
    rw [h]; apply (memLine ..).mpr
    exact ⟨1, 0, by funext a; simp [affine]⟩
  obtain ⟨z, t, e⟩ := (memLine ..).mp mem; apply separate i j z t _ e; intro a; subst z
  apply (pointData j).2.1; intro k; rw [← e]; simp [affine]

private def permutes (v w : V) : Prop :=
  ∃ z b : K, z ≠ 0 ∧ (List.ofFn (affine v z b)).Perm (List.ofFn w)

private instance instPerm (v w : V) : Decidable (permutes v w) := by
  unfold permutes
  infer_instance

private def heights (S : Finset V) (k : J) : ℕ :=
  (S.filter (fun w => age w = k.val)).card

private def lineH : Fin 3 → J → ℕ :=
  ![![1, 7, 9, 7, 1], ![1, 5, 13, 5, 1], ![1, 1, 21, 1, 1]]

private def planeH : Fin 3 → J → ℕ :=
  ![![1, 31, 61, 31, 1], ![1, 21, 81, 21, 1], ![1, 21, 81, 21, 1]]

private def ok (i : I) : Prop :=
  (∀ j : I, permutes (point i) (point j) ↔ tag i = tag j) ∧
    ((line (point i) ⊆ plane (point i)) ↔ tag i = 2) ∧
      (∀ k : J,
          heights (line (point i)) k = lineH (tag i) k ∧
            heights (plane (point i)) k = planeH (tag i) k) ∧
        (∀ v ∈ line (point i), kernel v) ∧
          ∃ c : K,
            (univ.filter (fun j : J => point i j = c)).card = 3 - (tag i).val ∧
              ∀ c' : K, (univ.filter (fun j : J => point i j = c')).card ≤ 3 - (tag i).val

private instance instAgeKernel (v : V) : Decidable (kernel v) := by
  unfold kernel
  infer_instance

private instance instAgeCheck (i : I) : Decidable (ok i) := by unfold ok; infer_instance

private def pL (i : I) (k : J) : ℕ :=
  (univ.filter (fun q : K × K => age (affine (point i) q.1 q.2) = k.val)).card

private def pP (i : I) (k : J) : ℕ :=
  (univ.filter
      (fun t : Fin 4 → K => dot (point i) (fill t) = 0 ∧ age (fill t) = k.val)).card

private lemma linMap (i : I) :
    Function.Injective (fun q : K × K => affine (point i) q.1 q.2) := by
  intro ⟨k, b⟩ ⟨r, t⟩ h; have h4 := congrFun h 4
  change k * point i 4 + b = r * point i 4 + t at h4
  rw [(pointData i).2.2, mul_zero, zero_add, mul_zero, zero_add] at h4; subst t
  have n : ∃ j, point i j ≠ 0 := by
    by_contra! nn
    exact (pointData i).2.1 (fun j => (nn j).trans (nn 4).symm)
  obtain ⟨j, nj⟩ := n; have e := congrFun h j
  change k * point i j + b = r * point i j + b at e
  exact Prod.ext (mul_right_cancel₀ nj (add_right_cancel e)) rfl

private lemma fillInj : Function.Injective fill := by
  intro x y h; funext j
  fin_cases j <;>
    first
    | exact congrFun h 0
    | exact congrFun h 1
    | exact congrFun h 2
    | exact congrFun h 3

private lemma lfast (i : I) (k : J) : heights (line (point i)) k = pL i k := by
  unfold heights pL line; rw [← card_image_of_injective _ (linMap i)]
  apply congrArg Finset.card; ext w
  simp only [mem_filter, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨⟨q, rfl⟩, hk⟩; exact ⟨q, hk, rfl⟩
  · rintro ⟨q, hk, rfl⟩; exact ⟨⟨q, rfl⟩, hk⟩

private lemma pfast (i : I) (k : J) : heights (plane (point i)) k = pP i k := by
  unfold heights pP plane; rw [← card_image_of_injective _ fillInj]
  apply congrArg Finset.card; ext w
  simp only [mem_filter, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨⟨q, h, rfl⟩, hk⟩; exact ⟨q, ⟨h, hk⟩, rfl⟩
  · rintro ⟨q, ⟨h, hk⟩, rfl⟩; exact ⟨⟨q, h, rfl⟩, hk⟩

private lemma affK (i : I) {v : V} (hv : v ∈ line (point i)) : kernel v := by
  obtain ⟨k, b, rfl⟩ := (memLine ..).mp hv; change ∑ j : J, (k * point i j + b) = 0
  rw [sum_add_distrib, ← mul_sum, (pointData i).1, mul_zero, zero_add, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [show (5 : K) = 0 by decide]

private lemma self (i : I) :
    line (point i) ⊆ plane (point i) ↔ dot (point i) (point i) = 0 := by
  constructor
  · intro h
    apply ((memPlane ..).mp (h ((memLine ..).mpr ⟨1, 0, by funext j; simp [affine]⟩))).2
  · intro h w hw; apply (memPlane ..).mpr; refine ⟨affK i hw, ?_⟩
    obtain ⟨k, b, rfl⟩ := (memLine ..).mp hw; unfold dot affine
    simp only [mul_add, mul_left_comm (point i _) k, sum_add_distrib, ← sum_mul,
      ← mul_sum]
    change k * dot (point i) (point i) + (∑ j, point i j) * b = 0
    rw [h, (pointData i).1, mul_zero, zero_mul, add_zero]

private def wit (i j : I) : ℕ :=
  ((#[6822927302364205289600891736637778690213, 6822927302364205289600891736637778690213,
            19982077483891653864103759450063817332852331520,
            12845621239655056886202832468137282026035391488,
            19982077483891653864103759450063817332852331520,
            6822927302364205289600891736637778690213,
            6822927302364205289600891736637778690213,
            19982077483891653864103759450063817332852331520,
            12845621239655056886202832468137282026035391488,
            19982077483891653864103759450063817332852331520,
            6822927302364205289600891736637778690213,
            19982077483891653864103759450063817332852331520,
            12264786717107612187604808267243949392169,
            12264786717107612187604808267243949392169,
            19982077483891653864103759450063817332852331520,
            7136456244262031120783077573669171093614834688,
            12845621239655056886202832468137282026035391488,
            12264786717107612187604808267243949392169,
            12845621239655056886202832468137282026035391488,
            229976647744024787398427291244887193430261760,
            229976647744024787398427291244887193430261760,
            19982077483891653864103759450063817332852331520,
            19982077483891653864103759450063817332852331520,
            229976647744024787398427291244887193430261760,
            19062458687551865389956253591950784987598,
            229976647744024787398427291244887193430261760,
            6822927302364205289600891736637778690213,
            7136456244262031120783077573669171093614834688,
            229976647744024787398427291244887193430261760,
            229976647744024787398427291244887193430261760,
            7136456244262031120783077573669171093614834688].getD
        i.val 0) >>>
      (5 * j.val)) %
    32

private def occur (v : V) (a : K) : ℕ :=
  ((List.ofFn v).count a)

private lemma frequency :
    ∀ i : I,
      ∀ c : K, occur (point i) c = (univ.filter (fun j : J => point i j = c)).card :=
  by decide +kernel

private def quick (i : I) : Prop :=
  (∀ j : I,
      tag i = tag j →
        let u := wit i j
        ((u / 5 : ℕ) : K) ≠ 0 ∧
          (List.ofFn (affine (point i) (u / 5 : ℕ) (u % 5 : ℕ))).Perm
            (List.ofFn (point j))) ∧
    (dot (point i) (point i) = 0 ↔ tag i = 2) ∧
      (∀ k : J, pL i k = lineH (tag i) k ∧ pP i k = planeH (tag i) k) ∧
        ∃ c : K,
          occur (point i) c = 3 - (tag i).val ∧
            ∀ a : K, occur (point i) a ≤ 3 - (tag i).val

private instance instQuick (i : I) : Decidable (quick i) := by
  unfold quick
  infer_instance

private lemma c0 : quick 0 := by decide +kernel

private lemma c1 : quick 1 := by decide +kernel

private lemma c2 : quick 2 := by decide +kernel

private lemma c3 : quick 3 := by decide +kernel

private lemma c4 : quick 4 := by decide +kernel

private lemma c5 : quick 5 := by decide +kernel

private lemma c6 : quick 6 := by decide +kernel

private lemma c7 : quick 7 := by decide +kernel

private lemma c8 : quick 8 := by decide +kernel

private lemma c9 : quick 9 := by decide +kernel

private lemma c10 : quick 10 := by decide +kernel

private lemma c11 : quick 11 := by decide +kernel

private lemma c12 : quick 12 := by decide +kernel

private lemma c13 : quick 13 := by decide +kernel

private lemma c14 : quick 14 := by decide +kernel

private lemma c15 : quick 15 := by decide +kernel

private lemma c16 : quick 16 := by decide +kernel

private lemma c17 : quick 17 := by decide +kernel

private lemma c18 : quick 18 := by decide +kernel

private lemma c19 : quick 19 := by decide +kernel

private lemma c20 : quick 20 := by decide +kernel

private lemma c21 : quick 21 := by decide +kernel

private lemma c22 : quick 22 := by decide +kernel

private lemma c23 : quick 23 := by decide +kernel

private lemma c24 : quick 24 := by decide +kernel

private lemma c25 : quick 25 := by decide +kernel

private lemma c26 : quick 26 := by decide +kernel

private lemma c27 : quick 27 := by decide +kernel

private lemma c28 : quick 28 := by decide +kernel

private lemma c29 : quick 29 := by decide +kernel

private lemma c30 : quick 30 := by decide +kernel

private lemma fast (i : I) : quick i := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30

private lemma invariant (i j : I) (e : permutes (point i) (point j)) : tag i = tag j := by
  obtain ⟨k, b, nz, h⟩ := e
  have oc (c : K) : occur (point j) (k * c + b) = occur (point i) c := by
    have f : Function.Injective (fun x : K => k * x + b) := fun x y e =>
      mul_left_cancel₀ nz (add_right_cancel e)
    unfold occur; rw [← h.count_eq]
    change (List.ofFn ((fun x : K => k * x + b) ∘ point i)).count (k * c + b) = _
    rw [← List.map_ofFn, List.count_map_of_injective _ _ f]
  obtain ⟨ci, ei, bi⟩ := (fast i).2.2.2; obtain ⟨cj, ej, bj⟩ := (fast j).2.2.2
  have g := bj (k * ci + b); rw [oc, ei] at g; have x := bi ((cj - b) / k)
  rw [← oc, show k * ((cj - b) / k) + b = cj by
  field_simp; ring, ej] at x; apply Fin.ext
  have a := (tag i).isLt; have c := (tag j).isLt; omega

private lemma checked (i : I) : ok i := by
  obtain ⟨w, h, c, ⟨a, ha, v⟩⟩ := fast i
  refine
    ⟨fun j => ⟨invariant i j, ?_⟩, (self i).trans h, ?_, fun _ => affK i, ⟨a, ?_, ?_⟩⟩
  · intro e; exact ⟨_, _, w j e⟩
  · intro k; exact ⟨(lfast i k).trans (c k).1, (pfast i k).trans (c k).2⟩
  · rw [← frequency]; exact ha
  · intro b; rw [← frequency]; exact v b

private lemma cnt :
    ∀ t : Fin 3,
      (univ.filter (fun i : I => tag i = t)).card = (![10, 15, 6] : Fin 3 → ℕ) t :=
  by decide +kernel

private lemma decompose (S : Finset V) (x : J → ℕ) :
    (fun j => (x j : K)) ∈ S ↔
      ∃! y : (J → ℕ) × ↥S, ∀ j, x j = 5 * y.1 j + (y.2.val j).val := by
  constructor
  · intro h; let r : V := fun j => x j; refine ⟨(fun j => x j / 5, ⟨r, h⟩), ?_, ?_⟩
    · intro j; change x j = 5 * (x j / 5) + ((x j : K)).val; rw [ZMod.val_natCast]; omega
    · rintro ⟨v, ⟨z, hz⟩⟩ e; apply Prod.ext
      · funext j; have h := e j; have lt : (z j).val < 5 := (z j).val_lt
        change x j = 5 * v j + (z j).val at h; change v j = x j / 5; omega
      · apply Subtype.ext; funext j; apply ZMod.val_injective
        change (z j).val = (x j : K).val; rw [ZMod.val_natCast]; have h := e j
        have lt : (z j).val < 5 := (z j).val_lt; change x j = 5 * v j + (z j).val at h
        omega
  · rintro ⟨⟨v, ⟨z, hz⟩⟩, eq, _⟩
    have e : (fun j => (x j : K)) = z := by
      funext j; rw [eq]
      simp [show (5 : K) = 0 by decide]
    exact e ▸ hz

private lemma freq :
    ∀ i : I,
      ∀ h : Fin 6,
        (univ.filter
              (fun c : K =>
                (univ.filter (fun j : J => point i j = c)).card = h.val)).card =
          (![![2, 2, 0, 1, 0, 0], ![2, 1, 2, 0, 0, 0], ![0, 5, 0, 0, 0, 0]] :
              Fin 3 → Fin 6 → ℕ)
            (tag i) h :=
  by decide +kernel

private lemma heightSplit (v : J → ℕ) (z : V) :
    (∑ j : J, (5 * v j + (z j).val)) / 5 = (∑ j : J, v j) + age z := by
  rw [sum_add_distrib, ← mul_sum]; unfold age; omega

private lemma highest (z : V) : age z ≤ 4 := by
  have bound (j : J) : (z j).val ≤ 4 := by have h := (z j).val_lt; omega
  have h := sum_le_sum (s := univ) (fun j _ => bound j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h; unfold age; omega

/-- **Ehrhart numerators for quintic simplex lines and orthogonal planes.**
In $\mathbf F_5^5$, quotient the sum-zero hyperplane by the line of constant
vectors. For a line $H$ of the quotient, let $L$ be its inverse image in the
hyperplane and let $P$ be the inverse image of its orthogonal plane. For either
space $A$ the lattice is $\mathbf Z^5+A/5$ using integer representatives.
For the simplex in the nonnegative orthant cut out by $\sum x_j=1$, its
numerator is $\sum_{r\in A} T^{\sum_j[r_j]_5/5}$, where $0\le[r_j]_5<5$.
Every nonnegative lattice vector has a unique integral translate in this box.

Write $Q(a,b)=1+aT+bT^2+aT^3+T^4$. The 31 lines form three orbits under
coordinate permutations. If three residues of a nonconstant representative
coincide, the orbit has size ten; the line and plane numerators are $Q(7,9)$
and $Q(31,61)$. If two residues each occur twice, the size is fifteen;
the numerators are $Q(5,13)$ and $Q(21,81)$. If all residues are different,
the size is six; they are $Q(1,21)$ and $Q(21,81)$. Precisely the six lines
in the last orbit lie in their orthogonal plane.

Source: Victor V. Batyrev,
[Cohomology, periods and the Hodge structure of toric hypersurfaces](https://swc-math.github.io/aws/2004/04BatyrevNotes.pdf#page=8),
lecture notes, Arizona Winter School 2004, §2, Example 2.20, printed p. 8. The fundamental
parallelepiped gives the height numerator. The permutation orbits and paired numerators are
derived here. -/
public theorem ehrhart_numerators_for_quintic_simplex_lines_and_orthogonal_planes :
    let K := ZMod 5
    let J := Fin 5
    let V := J → K
    let I := Fin 31
    let aff (v : V) (k b : K) : V := fun j => k * v j + b
    let age (w : V) : ℕ := (∑ j, (w j).val) / 5
    ∃ (v : I → V) (t : I → Fin 3) (L P : I → Finset V),
      Function.Injective L ∧
        (∀ i, (∑ j, v i j) = 0 ∧ ¬∀ j, v i j = v i 4) ∧
          (∀ w : V,
              (∑ j, w j) = 0 → (¬∀ j, w j = w 4) → ∃ i z b, z ≠ 0 ∧ aff (v i) z b = w) ∧
            (∀ i w, w ∈ L i ↔ ∃ k b : K, aff (v i) k b = w) ∧
              (∀ i w, w ∈ P i ↔ (∑ j, w j) = 0 ∧ (∑ j, v i j * w j) = 0) ∧
                (∀ i j,
                    (∃ z b : K,
                        z ≠ 0 ∧ (List.ofFn (aff (v i) z b)).Perm (List.ofFn (v j))) ↔
                      t i = t j) ∧
                  (∀ a : Fin 3,
                      (univ.filter (fun i => t i = a)).card =
                        (![10, 15, 6] : Fin 3 → ℕ) a) ∧
                    (∀ i h,
                        (univ.filter
                              (fun c : K =>
                                (univ.filter (fun j : J => v i j = c)).card =
                                  (h : Fin 6).val)).card =
                          (![![2, 2, 0, 1, 0, 0], ![2, 1, 2, 0, 0, 0],
                                ![0, 5, 0, 0, 0, 0]] :
                              Fin 3 → Fin 6 → ℕ)
                            (t i) h) ∧
                      (∀ i,
                          (L i ⊆ P i ↔ t i = 2) ∧
                            ∀ k : J,
                              ((L i).filter fun w => age w = k.val).card =
                                  (![![1, 7, 9, 7, 1], ![1, 5, 13, 5, 1],
                                        ![1, 1, 21, 1, 1]] :
                                      Fin 3 → J → ℕ)
                                    (t i) k ∧
                                ((P i).filter fun w => age w = k.val).card =
                                  (![![1, 31, 61, 31, 1], ![1, 21, 81, 21, 1],
                                        ![1, 21, 81, 21, 1]] :
                                      Fin 3 → J → ℕ)
                                    (t i) k) ∧
                        (∀ S : Finset V,
                            ∀ x : J → ℕ,
                              (fun j => (x j : K)) ∈ S ↔
                                ∃! y : (J → ℕ) × ↥S,
                                  ∀ j, x j = 5 * y.1 j + (y.2.val j).val) ∧
                          (∀ q : J → ℕ,
                              ∀ r : V,
                                (∑ j : J, (5 * q j + (r j).val)) / 5 =
                                  (∑ j : J, q j) + age r) ∧
                            ∀ r : V, age r ≤ 4 := by
  intro K J V I aff age
  refine
    ⟨point, tag, fun i => line (point i), fun i => plane (point i), distinct, fun i =>
      ⟨(pointData i).1, (pointData i).2.1⟩, lines, fun i => memLine (point i), fun i =>
      memPlane (point i), fun i => (checked i).1, cnt, freq, ?_, decompose, heightSplit,
      highest⟩
  intro i; exact ⟨(checked i).2.1, (checked i).2.2.1⟩


end QuinticSimplexAge
