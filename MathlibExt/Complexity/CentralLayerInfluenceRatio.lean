/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Analysis.Fourier.BooleanCubeSymmetrization
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Filter BooleanCube
open scoped Topology

private lemma shiftedRight (j : ℕ) : Tendsto (fun m : ℕ =>
    ((2*m).choose (m+j):ℝ)/((2*m).choose m:ℝ)) atTop (𝓝 1) := by
  have center m : (0:ℝ)<(2*m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m≤2*m)
  induction j with
  | zero => simp [(center _).ne']
  | succ j ih =>
    have grow : Tendsto (fun m : ℕ => (m:ℝ)+j+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have rat := (tendsto_const_nhds.div_atTop (a := 2*(j:ℝ)+1) grow).const_sub (1:ℝ)
    have h := ih.mul rat
    convert h.congr' ((eventually_ge_atTop j).mono fun m hm => ?_) using 1
    · norm_num
    · have e := Nat.choose_succ_right_eq (2*m) (m+j)
      rw [show 2*m-(m+j)=m-j by omega] at e
      have er : ((2*m).choose (m+j+1):ℝ)*((m:ℝ)+j+1)=((2*m).choose (m+j):ℝ)*(m-j:ℕ) := by
        exact_mod_cast e
      rw [Nat.cast_sub hm] at er; rw [show m+(j+1)=m+j+1 by omega]
      field_simp [(center m).ne']; nlinarith only [er]

private lemma shifted (z : ℤ) : Tendsto (fun m : ℕ =>
    ((2*m).choose ((m:ℤ)+z).toNat:ℝ)/((2*m).choose m:ℝ)) atTop (𝓝 1) := by
  cases z with
  | ofNat j =>
    apply (shiftedRight j).congr; intro m
    change _= ((2*m).choose ((m:ℤ)+(j:ℤ)).toNat:ℝ)/((2*m).choose m:ℝ)
    rw [← Nat.cast_add,Int.toNat_natCast]
  | negSucc j =>
    apply (shiftedRight (j+1)).congr'; filter_upwards [eventually_ge_atTop (j+1)] with m hm
    rw [← Nat.choose_symm (show m+(j+1)≤2*m by omega),
      show 2*m-(m+(j+1))=((m:ℤ)+Int.negSucc j).toNat by omega]

private lemma cubeVal_ne_iff (a b : Bool) : cubeVal a ≠ cubeVal b ↔ a ≠ b := by
  cases a <;> cases b <;> norm_num [cubeVal]

private lemma weight_eq {n : ℕ} (x : BoolCube n) (i : Fin n) :
    hammingWeight x = ((univ.filter fun j => x j = true).erase i).card +
      if x i = true then 1 else 0 := by
  unfold hammingWeight
  split_ifs with h
  · rw [card_erase_add_one (by simpa using h)]
  · rw [erase_eq_of_notMem (by simpa using h), add_zero]

private lemma filter_flip_erase {n : ℕ} (x : BoolCube n) (i : Fin n) :
    (univ.filter fun j => flipCoord x i j = true).erase i =
      (univ.filter fun j => x j = true).erase i := by
  ext j; by_cases h : j = i <;> simp [h]

private lemma sum_cube_erase {n : ℕ} (i : Fin n) (h : ℕ → ℝ) :
    (∑ x : BoolCube n, h (((univ.filter fun j => x j = true).erase i).card)) =
      2 * ∑ S ∈ (univ.erase i).powerset, h S.card := by
  classical
  have hbij : (∑ x : BoolCube n, h (((univ.filter fun j => x j = true).erase i).card)) =
      ∑ T : Finset (Fin n), h ((T.erase i).card) := by
    refine Fintype.sum_bijective (fun x : BoolCube n => univ.filter fun j => x j = true)
      ⟨fun x y hxy => ?_, fun T => ⟨fun j => decide (j ∈ T), by ext; simp⟩⟩ _ _ fun _ => rfl
    funext j
    have := congrArg (j ∈ ·) hxy
    simp only [mem_filter, mem_univ, true_and] at this
    cases hx : x j <;> cases hy : y j <;> simp_all
  have key := sum_powerset_insert (notMem_erase i univ) (fun T => h ((T.erase i).card))
  rw [insert_erase (mem_univ i), powerset_univ] at key
  rw [hbij, key, two_mul]
  congr 1 <;> refine sum_congr rfl fun t ht => ?_
  · rw [erase_eq_of_notMem fun hi => notMem_erase i univ (mem_powerset.1 ht hi)]
  · rw [erase_insert fun hi => notMem_erase i univ (mem_powerset.1 ht hi)]

/-- **Total influence of a weight-profile function as a count of crossing sets.** Let $m$ be a
natural number and $f : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$. Let $g$ be the
function on the Boolean cube in $2m+1$ coordinates given by $g(x) = \sigma(f(|x|))$, where $|x|$
is the number of true coordinates of $x$ and $\sigma(\mathrm{true}) = 1$,
$\sigma(\mathrm{false}) = -1$. Then the total influence of $g$ equals $2^{-2m}$ times the number
of pairs $(i, S)$ of a coordinate $i$ and a set $S$ of coordinates other than $i$ with
$f(|S|) \ne f(|S|+1)$. -/
theorem boolTotalInfluence_weight (m : ℕ) (f : ℕ → Bool) :
    boolTotalInfluence (fun x : BoolCube (2*m+1) => cubeVal (f (hammingWeight x))) =
      (∑ i : Fin (2*m+1), ∑ S∈(univ.erase i).powerset,
        if f S.card≠f (S.card+1) then (1:ℝ) else 0)/(2:ℝ)^(2*m) := by
  classical
  unfold boolTotalInfluence; rw [sum_div]; refine sum_congr rfl fun i _ => ?_
  rw [boolInfluence_eq_expect_ite_ne (fun x => by cases f (hammingWeight x) <;> simp [cubeVal]),
    expect_eq_sum_div_two_pow]
  have pt (x : BoolCube (2*m+1)) : (if cubeVal (f (hammingWeight (flipCoord x i))) ≠
      cubeVal (f (hammingWeight x)) then (1:ℝ) else 0) =
      (fun r => if f r≠f (r+1) then (1:ℝ) else 0)
        (((univ.filter fun j => x j = true).erase i).card) := by
    rw [weight_eq x i, weight_eq (flipCoord x i) i, filter_flip_erase, flipCoord_apply_self]
    simp only [cubeVal_ne_iff]
    cases x i
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, add_zero]
      exact if_congr ne_comm rfl rfl
    · simp
  rw [sum_congr rfl fun x _ => pt x,
    sum_cube_erase i (fun r => if f r≠f (r+1) then (1:ℝ) else 0), pow_succ]
  field_simp

/-- **Each fixed change near the middle layer contributes one majority's worth of influence.**
Let $m$ be a natural number and $f : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$. Write
$I_m(f)$ for the total influence of the function $x \mapsto \sigma(f(|x|))$ on the Boolean cube
in $2m+1$ coordinates, where $|x|$ is the number of true coordinates of $x$ and
$\sigma(\mathrm{true}) = 1$, $\sigma(\mathrm{false}) = -1$; and write $C_m(f)$ for the set of
$r \le 2m$ with $f(r) \ne f(r+1)$. Then:
1. $I_m(f) = (2m+1) \sum_{r \in C_m(f)} \binom{2m}{r} / 2^{2m}$;
2. for strict majority, $f(r) = [m < r]$, this is $(2m+1)\binom{2m}{m}/2^{2m}$;
3. if $J$ is a finite set of integers and $(f_m)$ is a sequence of such functions with
   $C_m(f_m) = \{m + j : j \in J\}$ for all large $m$, then $I_m(f_m)$ divided by the total
   influence of strict majority in $2m+1$ coordinates tends to $|J|$ as $m \to \infty$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.41, p. 139, referring to the symmetric candidate on p. 133.
It asks for that rule’s influence asymptotics, not an extremality proof. For odd input
dimensions the relative asymptotic for a fixed finite pattern of changes at fixed offsets from
the middle layer and the finite binomial formula are proved here; global extremality is not
claimed. -/
theorem central_layer_influence_ratio :
    let cuts (m : ℕ) (f : ℕ → Bool) := (range (2*m+1)).filter fun r => f r≠f (r+1)
    let I (m : ℕ) (f : ℕ → Bool) :=
      boolTotalInfluence (fun x : BoolCube (2*m+1) => cubeVal (f (hammingWeight x)))
    let maj (m r : ℕ) : Bool := decide (m<r)
    (∀ m f, I m f=(2*(m:ℝ)+1)*(∑ r∈cuts m f, ((2*m).choose r:ℝ))/(2:ℝ)^(2*m)) ∧
      (∀ m, I m (maj m)=(2*(m:ℝ)+1)*((2*m).choose m:ℝ)/(2:ℝ)^(2*m)) ∧
      ∀ (J : Finset ℤ) (f : ℕ → ℕ → Bool),
        (∀ᶠ m in atTop, cuts m (f m)=J.image (fun j => ((m:ℤ)+j).toNat)) →
        Tendsto (fun m => I m (f m)/I m (maj m)) atTop (𝓝 (J.card:ℝ)) := by
  classical
  intro cuts I maj
  have exactI m f : I m f=(2*(m:ℝ)+1)*(∑ r∈cuts m f, ((2*m).choose r:ℝ))/(2:ℝ)^(2*m) := by
    have edge (i : Fin (2*m+1)) : (∑ S∈(univ.erase i).powerset,
        if f S.card≠f (S.card+1) then (1:ℝ) else 0)=∑ r∈cuts m f,((2*m).choose r:ℝ) := by
      rw [sum_powerset_apply_card (fun r => if f r≠f (r+1) then (1:ℝ) else 0)]
      have hc : (univ.erase i).card=2*m := by simp
      rw [hc]; dsimp only [cuts]; rw [sum_filter]; apply sum_congr rfl
      intro r _; split_ifs <;> simp
    dsimp only [I]; rw [boolTotalInfluence_weight]
    simp_rw [edge,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl
  have hmaj m : I m (maj m)=(2*(m:ℝ)+1)*((2*m).choose m:ℝ)/(2:ℝ)^(2*m) := by
    have hc : cuts m (maj m)={m} := by
      ext r; simp only [cuts, maj, mem_filter, mem_range, mem_singleton, ne_eq,
        decide_eq_decide]; omega
    rw [exactI, hc, sum_singleton]
  refine ⟨exactI,hmaj,?_⟩; intro J f eventually
  have h := tendsto_finsetSum J (fun j _ => shifted j)
  have eq : ∀ᶠ m in atTop,(∑ j∈J, ((2*m).choose ((m:ℤ)+j).toNat:ℝ)/((2*m).choose m:ℝ))=
      I m (f m)/I m (maj m) := by
    filter_upwards [eventually,eventually_ge_atTop (J.sup Int.natAbs)] with m he big
    have lb j (hj : j∈J) : 0≤(m:ℤ)+j := by
      have b := (le_sup (f := Int.natAbs) hj).trans big; omega
    have nj : (0:ℝ)<(2*m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m≤2*m)
    rw [hmaj,exactI,he,sum_image,← sum_div]
    · field_simp
    · intro a ha b hb e; change ((m:ℤ)+a).toNat=((m:ℤ)+b).toNat at e
      have := lb a ha; have := lb b hb; omega
  simpa using h.congr' eq

end MathlibExt.Complexity
