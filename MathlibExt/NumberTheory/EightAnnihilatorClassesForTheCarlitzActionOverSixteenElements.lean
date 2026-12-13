/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Eight annihilator classes for the Carlitz action over sixteen elements -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def L {K : Type} [_i : Field K] (t z : K) : K :=
  t * z + z ^ 2

private def wd (m i : ℕ) : ℕ :=
  m / 2 ^ i % 2

private noncomputable def pol (m : Fin 32) : Polynomial (ZMod 2) :=
  ∑ i : Fin 5, Polynomial.C ((wd m.val i.val : ℕ) : ZMod 2) * Polynomial.X ^ i.val

private noncomputable def act {K : Type} [_i : Field K] (t : K) (p : Polynomial (ZMod 2))
    (z : K) : K :=
  ∑ i ∈ range (p.natDegree + 1), if p.coeff i = 0 then 0 else (L t)^[i] z

private def ann : Fin 16 → Fin 32 :=
  ![1, 6, 2, 3, 9, 14, 18, 7, 7, 18, 14, 9, 9, 14, 18, 7]

private def types : Fin 8 → Fin 32 :=
  ![1, 2, 3, 6, 7, 14, 9, 18]

private def mults : Fin 8 → ℕ :=
  ![1, 1, 1, 1, 3, 3, 3, 3]

private def mat : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  !![1, 0, 1, 1; 1, 0, 1, 1; 0, 0, 0, 1; 0, 0, 1, 1]

private def raw {K : Type} [_i : Field K] (t : K) (m : Fin 32) (z : K) : K :=
  ∑ i : Fin 5, if wd m.val i.val = 0 then 0 else (L t)^[i.val] z

private structure E where
  v : Fin 16
  deriving DecidableEq, Fintype

private def en : Fin 16 ≃ E :=
  ⟨E.mk, E.v, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance zE : Zero E :=
  ⟨⟨0⟩⟩

private instance oE : One E :=
  ⟨⟨1⟩⟩

private def sums : Fin 16 → Fin 16 → Fin 16 := fun i j ↦
  Fin.ofNat 16
    ((((![18364758544493064720, 17279655951921914625, 15924333258477015090,
              14839230665905864995, 13445776909200815700, 12360674316629665605,
              11005351623184766070, 9920249030613615975, 8526495043095935640,
              7441392450524785545, 6086069757079886010, 5000967164508735915,
              3607513407803686620, 2522410815232536525, 1167088121787636990,
              81985529216486895] :
            Fin 16 → ℕ)
          i) >>>
        (4 * j.val)) %
      16)

private def prods : Fin 16 → Fin 16 → Fin 16 := fun i j ↦
  Fin.ofNat 16
    ((((![0, 18364758544493064720, 16112567834934535200, 2398146510454543920,
              11319144720916269120, 7190301088718256720, 4796044659625012320,
              13569983039165931120, 1813401767952954240, 16714764584102298000,
              14317269079835989920, 4066067423308735920, 9529565590517545920,
              8855039980955847120, 6603550811139940320, 11923346953555488240] :
            Fin 16 → ℕ)
          i) >>>
        (4 * j.val)) %
      16)

private def negs : Fin 16 → Fin 16 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def invs : Fin 16 → Fin 16 :=
  ![0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]

private instance aE : Add E :=
  ⟨fun a b ↦ ⟨sums a.v b.v⟩⟩

private instance mE : Mul E :=
  ⟨fun a b ↦ ⟨prods a.v b.v⟩⟩

private instance nE : Neg E :=
  ⟨fun a ↦ ⟨negs a.v⟩⟩

private instance iE : Inv E :=
  ⟨fun a ↦ ⟨invs a.v⟩⟩

private instance fieldE : Field E := by
  apply Field.ofMinimalAxioms
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · rintro ⟨a⟩ ⟨b⟩; revert a b; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · rintro ⟨a⟩; revert a; decide +kernel
  · decide +kernel
  · rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide +kernel
  · exact ⟨0, 1, by decide⟩

private theorem realize (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 16) :
    Nonempty (E ≃+* K) :=
  ⟨FiniteField.ringEquivOfCardEq (K := E) (K' := K) (by rw [h]; decide)⟩

private theorem evalBit (m : Fin 32) (i : Fin 5) :
    (pol m).coeff i.val = (wd m.val i.val : ℕ) := by simp [pol, Fin.val_eq_val]

private theorem bit0 (m : Fin 32) (i : Fin 5) :
    (pol m).coeff i.val = 0 ↔ wd m.val i.val = 0 := by
  rw [evalBit]; revert m i
  decide +kernel

private theorem lowP (m : Fin 32) : (pol m).natDegree < 5 := by
  have h : (pol m).degree < (5 : WithBot ℕ) := Polynomial.degree_sum_fin_lt _;
  by_cases hz : pol m = 0
  · rw [hz]; decide
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr h

private theorem represent (p : Polynomial (ZMod 2)) (h : p.natDegree < 5) :
    ∃ m : Fin 32, pol m = p := by
  have ex :
    ∀ v : Fin 5 → ZMod 2, ∃ m : Fin 32, ∀ i : Fin 5, (wd m.val i.val : ℕ) = (v i : ZMod 2) :=
    by decide +kernel
  obtain ⟨m, hm⟩ := ex (fun i ↦ p.coeff i.val); refine ⟨m, ?_⟩; ext k; by_cases hk : k < 5
  · exact (evalBit m ⟨k, hk⟩).trans (hm ⟨k, hk⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lowP m) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h (by omega))]

private theorem actP {K : Type} [Field K] (t z : K) (m : Fin 32) :
    act t (pol m) z = raw t m z := by
  unfold act raw
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if wd m.val k = 0 then 0 else (L t)^[k] z) 5];
  calc
    _ = ∑ i ∈ range 5, if (pol m).coeff i = 0 then 0 else (L t)^[i] z := by
      apply sum_subset (range_mono (by
      have hh := lowP m; omega)); intro b hb hn
      simp only [mem_range, not_lt] at hn;
      simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (pol m).natDegree < b),
        ↓reduceIte]
    _ = _ := by apply sum_congr rfl; intro i hi; simp only [bit0 m ⟨i, mem_range.mp hi⟩]

private def degW (m : Fin 32) : ℕ :=
  m.val.log2

private theorem topW (m : Fin 32) (hm : m ≠ 0) : (pol m).natDegree = degW m ∧ (pol m).Monic := by
  have h :
    ∀ m : Fin 32,
      m ≠ 0 →
        (∃ i : Fin 5, i.val = degW m ∧ (wd m.val i.val : ZMod 2) = 1) ∧
          ∀ j : Fin 5, degW m < j.val → wd m.val j.val = 0 :=
    by decide +kernel
  obtain ⟨⟨i, hi, ht⟩, hh⟩ := h m hm;
  have htop : (pol m).coeff (degW m) = 1 := hi ▸ (evalBit _ _).trans ht
  have hd : (pol m).natDegree = degW m := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj; by_cases hj5 : j < 5
      · exact (bit0 m ⟨j, hj5⟩).mpr (hh _ hj)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (lowP m) (by omega))
    · rw [htop]; exact one_ne_zero
  exact ⟨hd, by change (pol m).leadingCoeff = 1; rw [← Polynomial.coeff_natDegree, hd, htop]⟩

private theorem zeroW : pol 0 = 0 := by simp [pol, wd]

private theorem eRaw :
    (∀ n : Fin 16, raw (en 2) (ann n) (en n) = 0 ∧ ann n ≠ 0) ∧
      (∀ n : Fin 16, ∀ m : Fin 32, m ≠ 0 → degW m < degW (ann n) → raw (en 2) m (en n) ≠ 0) :=
  by decide +kernel

private theorem mainE :
    en 0 = 0 ∧
      en 1 = 1 ∧
        (en 2) ^ 4 + en 2 + 1 = 0 ∧
          (∀ n : Fin 16,
              en n = ∑ j : Fin 4, if wd n.val j.val = 0 then 0 else (en 2) ^ j.val) ∧
            (∀ n : Fin 16, (L (en 2))^[4] (en n) = L (en 2) (en n)) ∧
              (∀ j : Fin 4,
                  L (en 2) ((en 2) ^ j.val) =
                    ∑ i : Fin 4, if mat i j = 0 then 0 else (en 2) ^ i.val) ∧
                (∀ n : Fin 16, (pol (ann n)).Monic ∧ act (en 2) (pol (ann n)) (en n) = 0) ∧
                  (∀ n : Fin 16,
                      ∀ p : Polynomial (ZMod 2),
                        p.Monic →
                          act (en 2) p (en n) = 0 → (pol (ann n)).natDegree ≤ p.natDegree) ∧
                    (∀ i : Fin 8, (univ.filter (fun n ↦ ann n = types i)).card = mults i) ∧
                      (∀ n : Fin 16, ann n = 18 ↔ n = 6 ∨ n = 9 ∨ n = 14) ∧
                        (∀ n : Fin 16,
                          ann n = 18 ↔
                            ∀ j : Fin 16,
                              ∃! m : Fin 16, raw (en 2) (Fin.ofNat 32 m.val) (en n) = en j) := by
  refine
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, by decide +kernel, by
      unfold ExistsUnique; decide +kernel⟩
  · intro n; exact ⟨(topW _ (eRaw.1 n).2).2, (actP _ _ _).trans (eRaw.1 n).1⟩
  · intro n p hm ha; by_contra! lt; have hp : p.natDegree < 5 := lt_trans lt (lowP _);
    obtain ⟨m, rfl⟩ := represent p hp;
    have nz : m ≠ 0 := by rintro rfl; rw [zeroW] at hm; exact hm.ne_zero rfl
    rw [(topW _ nz).1, (topW _ (eRaw.1 n).2).1] at lt;
    exact (eRaw.2 n m nz lt) ((actP _ _ _).symm.trans ha)

private theorem mapIt {K : Type} [Field K] (f : E ≃+* K) (i : ℕ) (t z : E) :
    (L (f t))^[i] (f z) = f ((L t)^[i] z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (L (f t))^[i] (f t * f z + (f z) ^ 2) = _; rw [← map_pow, ← map_mul, ← map_add];
    apply ih

private theorem mapA {K : Type} [Field K] (f : E ≃+* K) (t z : E) (p : Polynomial (ZMod 2)) :
    act (f t) p (f z) = f (act t p z) := by
  unfold act; rw [map_sum]; apply sum_congr rfl
  intro i _; split_ifs <;> simp [mapIt]

private theorem mapRaw {K : Type} [Field K] (f : E ≃+* K) (t z : E) (m : Fin 32) :
    raw (f t) m (f z) = f (raw t m z) := by
  unfold raw; rw [map_sum]; apply sum_congr rfl
  intro i _; split_ifs <;> simp [mapIt]

/-- **Eight annihilator classes for the Carlitz action over sixteen elements**

In the field of sixteen elements choose $t$ with $t^4+t+1=0$ and put $L(z)=tz+z^2$.
In the basis $1,t,t^2,t^3$ its matrix is
$\begin{pmatrix}1&0&1&1\\1&0&1&1\\0&0&0&1\\0&0&1&1\end{pmatrix}$ and $L^4=L$.
Writing $D=T^2+T+1$, the least monic annihilators for $T=L$ are
$1,T,T+1,T(T+1),D,TD,(T+1)D,T(T+1)D$ with multiplicities $1,1,1,1,3,3,3,3$.
The three elements with full annihilator are $t+t^2,1+t^3,t+t^2+t^3$.

Source: Bjorn Poonen, [Introduction to Drinfeld modules](https://math.mit.edu/~poonen/papers/drinfeld.pdf#page=10),
§5, p. 10, the rank-one Carlitz action. The matrix, generators and annihilators at
$t^4+t+1$ are derived here. -/
public theorem eight_annihilator_classes_for_the_carlitz_action_over_sixteen_elements :
    let L {K : Type} [_i : Field K] (t z : K) : K := t * z + z ^ 2
    let wd (m i : ℕ) : ℕ := m / 2 ^ i % 2
    let pol (m : Fin 32) : Polynomial (ZMod 2) :=
      ∑ i : Fin 5, Polynomial.C ((wd m.val i.val : ℕ) : ZMod 2) * Polynomial.X ^ i.val
    let act {K : Type} [_i : Field K] (t : K) (p : Polynomial (ZMod 2)) (z : K) : K :=
      ∑ i ∈ range (p.natDegree + 1), if p.coeff i = 0 then 0 else (L t)^[i] z
    let ann : Fin 16 → Fin 32 := ![1, 6, 2, 3, 9, 14, 18, 7, 7, 18, 14, 9, 9, 14, 18, 7]
    let types : Fin 8 → Fin 32 := ![1, 2, 3, 6, 7, 14, 9, 18]
    let mults : Fin 8 → ℕ := ![1, 1, 1, 1, 3, 3, 3, 3]
    let mat : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      !![1, 0, 1, 1; 1, 0, 1, 1; 0, 0, 0, 1; 0, 0, 1, 1]
    let raw {K : Type} [_i : Field K] (t : K) (m : Fin 32) (z : K) : K :=
      ∑ i : Fin 5, if wd m.val i.val = 0 then 0 else (L t)^[i.val] z
    ∀ (K : Type) [_i : Field K] [_j : Fintype K],
      Fintype.card K = 16 →
        ∃ e : Fin 16 ≃ K,
          e 0 = 0 ∧
            e 1 = 1 ∧
              (e 2) ^ 4 + e 2 + 1 = 0 ∧
                (∀ n : Fin 16,
                    e n = ∑ j : Fin 4, if wd n.val j.val = 0 then 0 else (e 2) ^ j.val) ∧
                  (∀ n : Fin 16, (L (e 2))^[4] (e n) = L (e 2) (e n)) ∧
                    (∀ j : Fin 4,
                        L (e 2) ((e 2) ^ j.val) =
                          ∑ i : Fin 4, if mat i j = 0 then 0 else (e 2) ^ i.val) ∧
                      (∀ n : Fin 16,
                          (pol (ann n)).Monic ∧ act (e 2) (pol (ann n)) (e n) = 0) ∧
                        (∀ n : Fin 16,
                            ∀ p : Polynomial (ZMod 2),
                              p.Monic →
                                act (e 2) p (e n) = 0 →
                                  (pol (ann n)).natDegree ≤ p.natDegree) ∧
                          (∀ i : Fin 8,
                              (univ.filter (fun n ↦ ann n = types i)).card = mults i) ∧
                            (∀ n : Fin 16, ann n = 18 ↔ n = 6 ∨ n = 9 ∨ n = 14) ∧
                              (∀ n : Fin 16,
                                ann n = 18 ↔
                                  ∀ j : Fin 16,
                                    ∃! m : Fin 16,
                                      raw (e 2) (Fin.ofNat 32 m.val) (e n) = e j) := by
  intro L wd pol act ann types mults mat raw K _ _ hK; obtain ⟨f⟩ := realize K hK;
  refine ⟨en.trans f.toEquiv, ?_⟩
  have it0 (p : Prop) [Decidable p] (x : E) :
    (if p then 0 else f x) = f (if p then 0 else x) := by split_ifs <;> simp
  have eL (t z : E) : MetaMathlibExt.L (f t) (f z) = f (MetaMathlibExt.L t z) := by
    simp [MetaMathlibExt.L]
  have e1 (x : E) : f x + 1 = f (x + 1) := by rw [map_add, map_one]
  have hs (v : Fin 4 → E) : (∑ i : Fin 4, f (v i)) = f (∑ i : Fin 4, v i) :=
    (map_sum _ _ _).symm
  change
    (en.trans f.toEquiv) 0 = 0 ∧
      (en.trans f.toEquiv) 1 = 1 ∧
        ((en.trans f.toEquiv) 2) ^ 4 + (en.trans f.toEquiv) 2 + 1 = 0 ∧
          (∀ n : Fin 16,
              (en.trans f.toEquiv) n =
                ∑ j : Fin 4,
                  if wd n.val j.val = 0 then 0 else ((en.trans f.toEquiv) 2) ^ j.val) ∧
            (∀ n : Fin 16,
                (MetaMathlibExt.L ((en.trans f.toEquiv) 2))^[4] ((en.trans f.toEquiv) n) =
                  MetaMathlibExt.L ((en.trans f.toEquiv) 2) ((en.trans f.toEquiv) n)) ∧
              (∀ j : Fin 4,
                  MetaMathlibExt.L ((en.trans f.toEquiv) 2)
                      (((en.trans f.toEquiv) 2) ^ j.val) =
                    ∑ i : Fin 4,
                      if mat i j = 0 then 0 else ((en.trans f.toEquiv) 2) ^ i.val) ∧
                (∀ n : Fin 16,
                    (pol (ann n)).Monic ∧
                      MetaMathlibExt.act ((en.trans f.toEquiv) 2) (pol (ann n))
                          ((en.trans f.toEquiv) n) =
                        0) ∧
                  (∀ n : Fin 16,
                      ∀ p : Polynomial (ZMod 2),
                        p.Monic →
                          MetaMathlibExt.act ((en.trans f.toEquiv) 2) p
                                ((en.trans f.toEquiv) n) =
                              0 →
                            (pol (ann n)).natDegree ≤ p.natDegree) ∧
                    (∀ i : Fin 8, (univ.filter (fun n ↦ ann n = types i)).card = mults i) ∧
                      (∀ n : Fin 16, ann n = 18 ↔ n = 6 ∨ n = 9 ∨ n = 14) ∧
                        (∀ n : Fin 16,
                          ann n = 18 ↔
                            ∀ j : Fin 16,
                              ∃! m : Fin 16,
                                MetaMathlibExt.raw ((en.trans f.toEquiv) 2)
                                    (Fin.ofNat 32 m.val) ((en.trans f.toEquiv) n) =
                                  (en.trans f.toEquiv) j)
  simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, mapA, mapRaw,
    mapIt, eL, e1, ← map_pow, ← map_add, f.map_eq_one_iff, map_eq_zero,
    EmbeddingLike.apply_eq_iff_eq, it0, hs]
  convert! mainE using 30

end MetaMathlibExt
