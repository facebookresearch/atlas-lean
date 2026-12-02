/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklacePiCyclic
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.OrderOfElement
import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklace

/-!
# Homogeneous necklaces

For a finite group and positive tuple length, cyclic adjacent differences identify orbits
under rotation and common left multiplication with rotation orbits of identity-product tuples.
A tuple is recovered from its differences and its initial entry by ordered prefix products.

## References

* Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorems 5 and 19, Section 7,
  pp. 13–20. https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
-/

namespace MetaMathlibExt

variable {G : Type*} [Group G]

private theorem prod_adjacent_ratios {n : ℕ} (f : Fin (n + 1) → G) :
    (List.ofFn fun i : Fin n => (f i.castSucc)⁻¹ * f i.succ).prod =
      (f 0)⁻¹ * f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat]
    rw [show (fun i : Fin n => (f i.castSucc.castSucc)⁻¹ * f i.castSucc.succ) =
        (fun i : Fin n => (f i.castSucc.castSucc)⁻¹ * f i.succ.castSucc) from rfl,
      ih (fun i => f i.castSucc)]
    simp [mul_assoc]

private theorem finRotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))

omit [Group G] in
private theorem snoc_succ_eq_rotate {n : ℕ} (x : Fin (n + 1) → G) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => G) x (x 0) i.succ = x (finRotate (n + 1) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, Fin.snoc_last, finRotate_last]
  · rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
    exact congrArg x (finRotate_castSucc j).symm

/-- **Cyclic adjacent differences.** For a tuple of positive length in a group, the entry at
`i` is the inverse of the old entry at `i` times the next old entry, with cyclic indexing.
Their ordered product is one, with no commutativity assumption on the group. -/
public def cyclicTupleDifference {n : ℕ} (x : Fin (n + 1) → G) :
    {a : Fin (n + 1) → G // (List.ofFn a).prod = 1} :=
  ⟨fun i => (x i)⁻¹ * x (finRotate (n + 1) i), by
    have h : (fun i => (x i)⁻¹ * x (finRotate (n + 1) i)) =
        fun i => ((Fin.snoc (α := fun _ => G) x (x 0)) i.castSucc)⁻¹ *
          (Fin.snoc (α := fun _ => G) x (x 0)) i.succ := by
      funext i
      rw [Fin.snoc_castSucc, snoc_succ_eq_rotate]
    rw [h, prod_adjacent_ratios]
    simp⟩

/- The coordinate formula for the cyclic adjacent difference. -/
public theorem cyclicTupleDifference_apply {n : ℕ} (x : Fin (n + 1) → G) (i : Fin (n + 1)) :
    (cyclicTupleDifference x).val i = (x i)⁻¹ * x (finRotate (n + 1) i) := by
  rfl

private def integrate {n : ℕ} (g : G) (a : Fin n → G) (i : Fin (n + 1)) : G :=
  g * ((List.ofFn a).take i.val).prod

private theorem integrate_step {n : ℕ} (g : G) (a : Fin n → G) (i : Fin n) :
    integrate g a i.succ = integrate g a i.castSucc * a i := by
  simp only [integrate, Fin.val_succ, Fin.val_castSucc]
  rw [List.take_succ_eq_append_getElem (by simp), List.prod_append,
    List.prod_singleton, List.getElem_ofFn, mul_assoc]

private def cyclicTupleDifferenceEquiv (n : ℕ) :
    (Fin (n + 1) → G) ≃ G × {a : Fin (n + 1) → G // (List.ofFn a).prod = 1} where
  toFun x := (x 0, cyclicTupleDifference x)
  invFun p i := integrate p.1 p.2.val i.castSucc
  left_inv x := by
    funext i
    change integrate (x 0) (cyclicTupleDifference x).val i.castSucc = x i
    induction i using Fin.induction with
    | zero => simp [integrate]
    | succ i ih =>
      rw [show i.succ.castSucc = i.castSucc.succ from rfl, integrate_step, ih,
        cyclicTupleDifference_apply]
      rw [mul_inv_cancel_left, finRotate_castSucc]
  right_inv := by
    rintro ⟨g, a⟩
    let f (i : Fin (n + 2)) := integrate g a.val i
    let x (i : Fin (n + 1)) := f i.castSucc
    have h0 : x 0 = g := by simp [x, f, integrate]
    change (x 0, cyclicTupleDifference x) = (g, a)
    refine Prod.ext h0 (Subtype.ext (funext fun i => ?_))
    have hlast : f (Fin.last (n + 1)) = g := by
      change g * ((List.ofFn a.val).take (n + 1)).prod = g
      rw [List.take_of_length_le (by simp), a.property, mul_one]
    have hf : Fin.snoc (α := fun _ => G) x (x 0) = f := by
      funext j
      exact Fin.lastCases (by rw [Fin.snoc_last, h0, hlast])
        (fun j => Fin.snoc_castSucc _ _ j) j
    rw [cyclicTupleDifference_apply, ← snoc_succ_eq_rotate x i, hf]
    change (f i.castSucc)⁻¹ * f i.succ = a.val i
    rw [show f i.succ = f i.castSucc * a.val i from integrate_step g a.val i,
      inv_mul_cancel_left]

private def homogeneousOrbit {n : ℕ} (x : Fin n → G) : Set (Fin n → G) :=
  {y | ∃ (m : ℕ) (h : G), y = fun i => h * x (((finRotate n) ^ m) i)}

private theorem self_mem_homogeneousOrbit {n : ℕ} (x : Fin n → G) : x ∈ homogeneousOrbit x :=
  ⟨0, 1, by simp⟩

private theorem homogeneousOrbit_subset_of_mem {n : ℕ} {x y : Fin n → G}
    (hy : y ∈ homogeneousOrbit x) : homogeneousOrbit y ⊆ homogeneousOrbit x := by
  obtain ⟨l, g, rfl⟩ := hy
  rintro z ⟨m, h, rfl⟩
  refine ⟨l + m, h * g, funext fun i => ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, mul_assoc]

private theorem homogeneousOrbit_eq_of_mem {n : ℕ} {x y : Fin n → G}
    (hy : y ∈ homogeneousOrbit x) : homogeneousOrbit y = homogeneousOrbit x := by
  apply Set.Subset.antisymm (homogeneousOrbit_subset_of_mem hy)
  apply homogeneousOrbit_subset_of_mem
  obtain ⟨m, h, rfl⟩ := hy
  let r := finRotate n ^ m
  have hr : r * r ^ (orderOf r - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos r), pow_orderOf_eq_one]
  refine ⟨m * (orderOf r - 1), h⁻¹, funext fun i => ?_⟩
  rw [pow_mul]
  change x i = h⁻¹ * (h * x (r ((r ^ (orderOf r - 1)) i)))
  rw [← Equiv.Perm.mul_apply, hr, Equiv.Perm.one_apply, inv_mul_cancel_left]

private theorem cyclicTupleDifference_shift {n : ℕ} (x : Fin (n + 1) → G) (m : ℕ) (g : G) :
    (cyclicTupleDifference (fun i => g * x ((finRotate (n + 1) ^ m) i))).val =
      (cyclicTupleDifference x).val ∘ ⇑(finRotate (n + 1) ^ m) := by
  funext i
  simp only [cyclicTupleDifference_apply, Function.comp_apply, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']

private theorem image_homogeneousOrbit {n : ℕ} (x : Fin (n + 1) → G) :
    (fun z => (cyclicTupleDifference z).val) '' homogeneousOrbit x =
      tupleRotationOrbit (cyclicTupleDifference x).val := by
  ext z
  rw [mem_tupleRotationOrbit_iff]
  constructor
  · rintro ⟨_, ⟨m, h, rfl⟩, rfl⟩
    exact ⟨m, cyclicTupleDifference_shift x m h⟩
  · rintro ⟨m, rfl⟩
    exact ⟨_, ⟨m, 1, rfl⟩, cyclicTupleDifference_shift x m 1⟩

private theorem mem_homogeneousOrbit_of_difference_eq {n : ℕ} {x y : Fin (n + 1) → G}
    (h : (cyclicTupleDifference x).val = (cyclicTupleDifference y).val) :
    x ∈ homogeneousOrbit y := by
  let g := x 0 * (y 0)⁻¹
  let z : Fin (n + 1) → G := fun i => g * y ((finRotate (n + 1) ^ 0) i)
  refine ⟨0, g, (cyclicTupleDifferenceEquiv n).injective ?_⟩
  change (x 0, cyclicTupleDifference x) = (z 0, cyclicTupleDifference z)
  refine Prod.ext (by simp [z, g]) (Subtype.ext ?_)
  rw [cyclicTupleDifference_shift]
  simpa using h

private noncomputable def homogeneousOrbitEquiv (n : ℕ) :
    {O : Set (Fin (n + 1) → G) | ∃ x, O = homogeneousOrbit x} ≃
      {O : Set (Fin (n + 1) → G) | ∃ x, (List.ofFn x).prod = 1 ∧ O = tupleRotationOrbit x} :=
  Equiv.ofBijective (fun O => ⟨(fun z => (cyclicTupleDifference z).val) '' O.val, by
    obtain ⟨x, hx⟩ := O.property
    rw [hx]
    exact ⟨_, (cyclicTupleDifference x).property, image_homogeneousOrbit x⟩⟩) (by
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
      have himage := congrArg Subtype.val h
      change (fun z => (cyclicTupleDifference z).val) '' homogeneousOrbit x =
        (fun z => (cyclicTupleDifference z).val) '' homogeneousOrbit y at himage
      have hm : (cyclicTupleDifference x).val ∈
          (fun z => (cyclicTupleDifference z).val) '' homogeneousOrbit y := by
        rw [← himage]
        exact ⟨x, self_mem_homogeneousOrbit x, rfl⟩
      obtain ⟨z, hz, heq⟩ := hm
      exact Subtype.ext ((homogeneousOrbit_eq_of_mem (mem_homogeneousOrbit_of_difference_eq
        heq.symm)).trans (homogeneousOrbit_eq_of_mem hz))
    · rintro ⟨_, a, ha, rfl⟩
      let p : G × {a : Fin (n + 1) → G // (List.ofFn a).prod = 1} := (1, ⟨a, ha⟩)
      let x := (cyclicTupleDifferenceEquiv n).symm p
      refine ⟨⟨homogeneousOrbit x, x, rfl⟩, Subtype.ext ?_⟩
      have hx : (cyclicTupleDifference x).val = a :=
        congrArg (fun p => p.2.val) ((cyclicTupleDifferenceEquiv n).apply_symm_apply p)
      change (fun z => (cyclicTupleDifference z).val) '' homogeneousOrbit x = tupleRotationOrbit a
      rw [image_homogeneousOrbit, hx])

/-- **Counting tuples up to rotation and left multiplication.** Let $G$ be a finite group and let
$n \ge 1$. Let $C_n \times G$ act on $G^n$, the cyclic group $C_n$ rotating tuples and $h \in G$
multiplying every entry on the left, so that the orbit of $x = (x_0, \dots, x_{n-1})$ is the set
of tuples $(h x_m, h x_{m+1}, \dots, h x_{m+n-1})$, indices taken modulo $n$, for $m \in \mathbb{N}$
and $h \in G$. The number of these orbits is
$$\frac{1}{n} \sum_{d \mid n} \varphi(n/d)\, N(n/d)\, |G|^{d-1},$$
where $\varphi$ is Euler's totient function and $N(e)$ is the number of $g \in G$ with $g^e = 1$.

The same formula counts the identity-product $n$-necklaces over $G$ (Theorem 5 of the paper), so
the two counts agree.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 19, with the action of
Section 7 of the arXiv text (`jis-2026-26.4.6-thm-19`). -/
public theorem homogeneousNecklace_count (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (n : ℕ) (hn : 0 < n) :
    (Set.ncard {O : Set (Fin n → G) | ∃ x : Fin n → G,
        O = {y | ∃ (m : ℕ) (h : G), y = fun i => h * x (((finRotate n) ^ m) i)}} : ℚ) =
      (1 / n : ℚ) * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) *
        (Fintype.card {g : G // g ^ (n / d) = 1} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc := Nat.card_congr (homogeneousOrbitEquiv (G := G) n)
  change Set.ncard {O : Set (Fin (n + 1) → G) | ∃ x, O = homogeneousOrbit x} =
    Set.ncard {O : Set (Fin (n + 1) → G) | ∃ x, (List.ofFn x).prod = 1 ∧
      O = tupleRotationOrbit x} at hc
  change (Set.ncard {O : Set (Fin (n + 1) → G) | ∃ x, O = homogeneousOrbit x} : ℚ) = _
  rw [hc]
  simp_rw [tupleRotationOrbit_eq_shifts hn]
  exact identity_product_necklace_count G (n + 1) hn

end MetaMathlibExt
