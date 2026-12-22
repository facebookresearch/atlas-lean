/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.Homology
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-!
# Degrees and torsion in the orthogonal cell model

The $k$-th pair in zero-based numbering consists of $2k+2,2k+1$. Empty and full pairs
therefore give the free weights $3,7,11,\ldots$. A highest singleton accounts for the extra
odd shift when passing from $SO(2k+1)$ to $SO(2k+2)$.
-/

public noncomputable section

namespace OrthogonalCells

def slotOf (hi lo : Bool) : Slot := if hi then (if lo then .both else .upper)
  else (if lo then .lower else .empty)

def select : (k : ℕ) → (ℕ → Bool) → Cell (odd k)
  | 0, _ => ()
  | k+1, p => (slotOf (p (evenIndex k)) (p (oddIndex k)), select k p)

lemma select_mem (k : ℕ) (p : ℕ → Bool) (i : ℕ) :
    i ∈ labels (odd k) (select k p) ↔ 0 < i ∧ i ≤ 2*k ∧ p i = true := by
  induction k with
  | zero => simp [odd, pairs, select, labels]; omega
  | succ k ih =>
    have e : i ∈ labels (odd (k+1)) (select (k+1) p) ↔
        (i = evenIndex k ∧ p (evenIndex k) = true) ∨ (i = oddIndex k ∧ p (oddIndex k) = true) ∨
          i ∈ labels (odd k) (select k p) := by
      change i ∈ labels (.pair k _) (slotOf (p _) (p _), select k p) ↔ _
      cases h : p (evenIndex k) <;> cases l : p (oddIndex k) <;> simp [slotOf, labels]
    rw [e, ih]; simp only [evenIndex, oddIndex]; constructor
    · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨h₁,h₂,h⟩) <;> exact ⟨by omega,by omega,h⟩
    · rintro ⟨h₁,h₂,h⟩
      by_cases he : i = 2*k+2
      · exact Or.inl ⟨he,he ▸ h⟩
      by_cases ho : i = 2*k+1
      · exact Or.inr (Or.inl ⟨ho,ho ▸ h⟩)
      exact Or.inr (Or.inr ⟨h₁,by omega,h⟩)

lemma slots_bound (k : ℕ) (c : Cell (odd k)) {i} (h : i ∈ labels (odd k) c) :
    0 < i ∧ i ≤ 2*k := by
  induction k with
  | zero => cases c; cases h
  | succ k ih =>
    rcases c with ⟨p,c⟩
    have H (h : i ∈ labels (pairs k) c) : 0 < i ∧ i ≤ 2*(k+1) :=
      ⟨(ih c h).1, by have := (ih c h).2; omega⟩
    cases p with
    | empty => exact H h
    | upper | lower => simp only [odd, pairs, labels, List.mem_cons] at h
                       rcases h with rfl|h; · simp only [evenIndex, oddIndex]; constructor <;> omega
                       exact H h
    | both => simp only [odd, pairs, labels, List.mem_cons] at h
              rcases h with rfl|rfl|h
              · simp only [evenIndex]; constructor <;> omega
              · simp only [oddIndex]; constructor <;> omega
              · exact H h

lemma labels_descending (k : ℕ) (c : Cell (odd k)) : (labels (odd k) c).Pairwise (· > ·) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rcases c with ⟨p,c⟩
    have L (i) (hi : i ∈ labels (pairs k) c) := (slots_bound k c hi).2
    cases p with
    | empty => exact ih c
    | lower | upper => exact .cons (fun i h => by
                         have := L i h; simp only [oddIndex, evenIndex]; omega) (ih c)
    | both => refine .cons ?_ (.cons (fun i h => by
                have := L i h; simp only [oddIndex]; omega) (ih c))
              intro i hi; rcases List.mem_cons.mp hi with rfl|h
              · dsimp [oddIndex, evenIndex]; omega
              · have := L i h; simp only [evenIndex]; omega

private def subsetOf (k : ℕ) (c : Cell (odd k)) : Finset (Fin (2*k)) :=
  Finset.univ.filter (fun i => i.val + 1 ∈ labels (odd k) c)

private lemma wordCount (k : ℕ) : Fintype.card (Cell (odd k)) = 4^k := by
  induction k with
  | zero => exact (show Fintype.card Unit = 1 by decide)
  | succ k ih => change Fintype.card (Slot × Cell (pairs k)) = _
                 rw [Fintype.card_prod, show Fintype.card Slot = 4 by decide, ih,
                   pow_succ, mul_comm]

/-- **The orthogonal cell words select precisely the admissible index subsets.** For
$SO(2k+1)$ the paired states are in bijection with subsets of the indices $1$ through $2k$.
In the finite ordinal used here, position $i$ stands for index $i+1$ in the cell word.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.1, printed p. 295, for the decreasing indices. -/
def cellSubset (k : ℕ) : Cell (odd k) ≃ Finset (Fin (2*k)) := Equiv.ofBijective (subsetOf k)
  ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨by
    intro S
    let p (j : ℕ) := decide (∃ i : Fin (2*k), i ∈ S ∧ i.val+1 = j)
    refine ⟨select k p, ?_⟩; ext i
    simp only [subsetOf, Finset.mem_filter, Finset.mem_univ, true_and, select_mem, p,
      decide_eq_true_eq]
    constructor
    · rintro ⟨-, -, j, hj, e⟩; exact (Fin.ext (Nat.add_right_cancel e) : j = i) ▸ hj
    · exact fun h => ⟨by omega, by omega, i,h,rfl⟩, by
    rw [wordCount, Fintype.card_finset, Fintype.card_fin, pow_mul]; rfl⟩)

lemma cellSubset_read (k) (c : Cell (odd k)) (i : Fin (2 * k)) :
    i ∈ cellSubset k c ↔ i.val + 1 ∈ labels (odd k) c := by
  change i ∈ subsetOf k c ↔ _; simp [subsetOf]

private def freeSelect : (k : ℕ) → (Fin k → Bool) → Cell (odd k)
  | 0, _ => ()
  | k+1, b => (if b (Fin.last k) then .both else .empty, freeSelect k (Fin.init b))

private lemma free_kind (k b) : kind (odd k) (freeSelect k b) = .free := by
  induction k with
  | zero => rfl
  | succ k ih => change kind (.pair k _) (_,_) = _; cases h : b (Fin.last k) <;>
                  exact ih _

private lemma free_weight (k b) : weight (odd k) (freeSelect k b) =
    ∑ i : Fin k, if b i then (4 * (i.val : ℤ) + 3) else 0 := by
  induction k with
  | zero => simp [weight, odd, pairs, labels]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, freeSelect]; change weight (.pair k _) (_,_) = _
    rw [weight_pair, ih]
    let S : ℤ := ∑ i : Fin k, if b i.castSucc then (4 * (i.val : ℤ) + 3) else 0
    change slotDim k (if b (Fin.last k) then .both else .empty) + S =
      S + (if b (Fin.last k) then (4 * (k : ℤ) + 3) else 0)
    cases b (Fin.last k) <;> simp [slotDim, oddIndex, evenIndex]; omega

private lemma free_injective (k : ℕ) : Function.Injective (freeSelect k) := by
  induction k with
  | zero => intro x y _; exact Subsingleton.elim ..
  | succ k ih =>
    intro x y h; have h₁ := congrArg Prod.fst h; have h₂ := ih (congrArg Prod.snd h)
    apply funext; intro i; cases i using Fin.lastCases with
    | last => change (if x (Fin.last k) then Slot.both else .empty) =
                (if y (Fin.last k) then .both else .empty) at h₁
              cases hx : x (Fin.last k) <;> cases hy : y (Fin.last k) <;> simp_all
    | cast i => exact congrFun h₂ i

private lemma free_onto (k : ℕ) (c : Cell (odd k)) (h : kind (odd k) c = .free) :
    ∃ b, freeSelect k b = c := by
  induction k with
  | zero => exact ⟨Fin.elim0, by cases c; rfl⟩
  | succ k ih =>
    rcases c with ⟨p,c⟩; cases p with
    | lower | upper => cases h
    | empty => obtain ⟨b,rfl⟩ := ih c h; exact ⟨Fin.snoc b false, by simp [freeSelect]; rfl⟩
    | both => obtain ⟨b,rfl⟩ := ih c h; exact ⟨Fin.snoc b true, by simp [freeSelect]; rfl⟩

/-- **Free orthogonal homology coordinates by subset sums.** For the cell complex of
$SO(2k+1)$, the free coordinates in degree $n$ are indexed by subsets of
$3,7,\ldots,4k-1$ with sum $n$. The empty subset supplies the coordinate in degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3 and the following discussion, printed
pp. 299–300, for the free additive basis of the odd orthogonal group. -/
def freeIndex (k : ℕ) (n : ℤ) :
    {b : Fin k → Bool // (∑ i, if b i then (4 * (i.val : ℤ) + 3) else 0) = n} ≃
      Index (odd k) n .free := Equiv.ofBijective
  (fun b => ⟨freeSelect k b, (free_weight ..).trans b.2, free_kind ..⟩) ⟨by
    intro b d h; exact Subtype.ext (free_injective k (congrArg Subtype.val h)), by
    rintro ⟨c,hw,hk⟩; obtain ⟨b,rfl⟩ := free_onto k c hk
    exact ⟨⟨b,(free_weight ..).symm.trans hw⟩,rfl⟩⟩

private def splitIndex (k : ℕ) (n : ℤ) (m : Kind) : Index (even k) n m ≃
    Index (odd k) n m ⊕ Index (odd k) (n - oddIndex k) m where
  toFun := fun ⟨⟨b,c⟩,hw,hk⟩ => by
    rw [weight_single] at hw; cases b with
    | false => exact .inl ⟨c,by simpa [bitDim] using hw,hk⟩
    | true => exact .inr ⟨c,by change (oddIndex k : ℤ) + weight (odd k) c = n at hw; omega,hk⟩
  invFun := fun x => match x with
    | .inl c => ⟨(false,c.val),by rw [weight_single]; simp [bitDim,c.2.1],c.2.2⟩
    | .inr c => ⟨(true,c.val),by rw [weight_single]; simp [bitDim,c.2.1],c.2.2⟩
  left_inv := by rintro ⟨⟨b,c⟩,hw,h⟩; cases b <;> rfl
  right_inv := by rintro (c|c) <;> rfl

private def splitReads (k : ℕ) (n : ℤ) (m : Kind) (M : Type*) [AddCommGroup M] :=
  (LinearEquiv.funCongrLeft ℤ M (splitIndex k n m).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ M)

/-- **The extra odd index splits off a shifted homology copy.** In each degree $n$ the
integral homology of the signed $SO(2k+2)$ cell complex is the direct product of the
corresponding $SO(2k+1)$ group and its group in degree $n-(2k+1)$. The second coordinates
come from words containing the extra odd index; the first omit it.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3 and following remark, printed pp. 299–300,
for the extra sphere factor on additive homology. -/
def evenSplit (k : ℕ) (n : ℤ) : (chains (even k)).homology n ≃+
    (chains (odd k)).homology n × (chains (odd k)).homology (n - oddIndex k) :=
  (homologyEquiv (even k) n).toAddEquiv.trans <|
    ((splitReads k n .free ℤ).prodCongr (splitReads k n .low (ZMod 2))).toAddEquiv.trans <|
    (AddEquiv.prodProdProdComm _ _ _ _).trans
      ((homologyEquiv (odd k) n).symm.toAddEquiv.prodCongr
        (homologyEquiv (odd k) (n - oddIndex k)).symm.toAddEquiv)

/-- **Torsion classes of the orthogonal cellular complex are killed by two.** An integral
homology class has finite additive order precisely when its free coordinates vanish. This
is equivalent to twice the class being zero, in every degree of the paired or unpaired
word model.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the integral
homology summands. The test on these marked free coordinates is derived here. -/
theorem torsion_coordinates (s : Shape) (n : ℤ) (z : (chains s).homology n) :
    (IsOfFinAddOrder z ↔ (homologyEquiv s n z).1 = 0) ∧
      (IsOfFinAddOrder z ↔ (2 : ℕ) • z = 0) := by
  let E := homologyEquiv s n
  have f (h : IsOfFinAddOrder z) : (E z).1 = 0 := by
    obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    have eq := congrArg (fun x => (E x).1) he
    simp only [map_nsmul, Prod.smul_fst, map_zero, Prod.fst_zero] at eq
    exact (isOfFinAddOrder_iff_eq_zero _).mp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,eq⟩)
  have a (h : (E z).1 = 0) : (2 : ℕ) • z = 0 := by
    apply E.injective; rw [map_nsmul, map_zero]; apply Prod.ext
    · simp [h]
    · funext c; change (2 : ℕ) • (E z).2 c = (0 : ZMod 2); rw [nsmul_eq_mul, ZMod.natCast_self,
        zero_mul]
  have b (h : (2 : ℕ) • z = 0) : IsOfFinAddOrder z :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide,h⟩
  exact ⟨⟨f, b ∘ a⟩, ⟨a ∘ f, b⟩⟩

lemma lower_order (s : Shape) (n : ℤ) (i : Index s n .low) :
    addOrderOf ((homologyEquiv s n).symm (0, Pi.single i 1)) = 2 := by
  let z := (homologyEquiv s n).symm (0, Pi.single i 1)
  have hz : homologyEquiv s n z = (0, Pi.single i 1) := LinearEquiv.apply_symm_apply ..
  apply addOrderOf_eq_prime
  · exact (torsion_coordinates s n z).2.mp ((torsion_coordinates s n z).1.mpr (by rw [hz]))
  · intro e; change z = 0 at e; rw [e, map_zero] at hz
    have := congrFun (congrArg Prod.snd hz) i
    simp at this

end OrthogonalCells
