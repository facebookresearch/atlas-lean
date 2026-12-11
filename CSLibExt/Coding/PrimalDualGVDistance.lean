/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simultaneous finite Gilbert–Varshamov bounds

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks for simultaneous GV behavior of a
random linear code and its dual. Here fixed-dimension incidence is counted exactly and a finite
sufficient condition for two distance targets is proved.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.PrimalDualGVDistance

open Finset Module LinearCode

variable (F : Type*) [Field F] [Fintype F] {n k d e : ℕ}

/-- **Uniform space of linear codes.**
For a finite field $F$ and natural numbers $n,k$, take each dimension-$k$ linear subspace of
$F^n$ once, not once per generator matrix. The family is nonempty for $k\le n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks about a random linear code and its
dual. The ensemble used here gives each dimension-$k$ subspace one vote rather than sampling
arbitrary generator matrices. -/
noncomputable def grass (n k : ℕ) : Finset (LinearCode F (Fin n)) := by
  classical
  let : Fintype (LinearCode F (Fin n)) := Fintype.ofFinite _
  exact univ.filter (fun C ↦ finrank F C = k)

private lemma mem_grass (C : LinearCode F (Fin n)) : C ∈ grass F n k ↔ finrank F C = k := by
  classical simp [grass]

private lemma grass_pos (hk : k ≤ n) : 0 < (grass F n k).card := by
  have h : k ≤ finrank F (Fin n → F) := by simpa using hk
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  exact card_pos.mpr ⟨_, (mem_grass ..).mpr ((finrank_span_eq_card hv).trans (Fintype.card_fin _))⟩

omit [Fintype F] in
private lemma move (x y : Fin n → F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : (Fin n → F) ≃ₗ[F] (Fin n → F), g x = y := by
  let u := LinearEquiv.toSpanNonzeroSingleton F _ x hx
  let v := LinearEquiv.toSpanNonzeroSingleton F _ y hy
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  refine ⟨g, ?_⟩
  have he := (hg (u 1)).symm
  rw [LinearEquiv.trans_apply, u.symm_apply_apply] at he
  simpa [u, v] using he

/-- **Exact nonzero-word incidence.**
For a finite field of size $q$, fix a nonzero word $v$ of length $n$ and a dimension $k\le n$.
The fraction of dimension-$k$ subspaces containing $v$ is $(q^k-1)/(q^n-1)$. The equality
below is cross-multiplied; $v\ne0$ forces $n>0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, poses the joint GV question. The exact
cross-multiplied incidence formula for a fixed nonzero word in a uniform dimension-$k$ subspace
is proved here. -/
theorem incidence (k : ℕ) (v : Fin n → F) (hv : v ≠ 0) :
    open scoped Classical in
    #{C ∈ grass F n k | v ∈ C} * (Fintype.card F ^ n - 1) =
      (grass F n k).card * (Fintype.card F ^ k - 1) := by
  classical
  let G := grass F n k
  let U := (univ : Finset (Fin n → F)).erase 0
  let hit (x : Fin n → F) := #{C ∈ G | x ∈ C}
  have hc (x) (hx : x ∈ U) : hit x = hit v := by
    obtain ⟨g, hg⟩ := move F x v (mem_erase.mp hx).1 hv
    apply card_equiv (Submodule.orderIsoMapComap g).toEquiv
    intro C
    simp only [G, mem_filter, mem_grass]
    change (_ ∧ _) ↔ finrank F (C.map g.toLinearMap) = k ∧ v ∈ C.map g.toLinearMap
    rw [g.finrank_map_eq, C.mem_map_equiv, ← hg, g.symm_apply_apply]
  have inner (C : LinearCode F (Fin n)) (hC : C ∈ G) :
      #{x ∈ U | x ∈ C} = Fintype.card F ^ k - 1 := by
    have he : U.filter (· ∈ C) = (univ.filter (· ∈ C)).erase 0 := by ext; simp [U, and_comm]
    rw [he, card_erase_of_mem (by simp), card_filter_mem, (mem_grass F C).mp hC]
  calc
    _ = ∑ x ∈ U, hit x := by rw [sum_congr rfl hc]; simp [U, hit, G, Nat.mul_comm]
    _ = ∑ C ∈ G, #{x ∈ U | x ∈ C} := by simp only [hit, card_filter]; rw [sum_comm]
    _ = _ := by rw [sum_congr rfl inner]; simp [G]

/-- **Membership probability for one fixed word.**
For a finite field of size $q$, positive length $n$, $k\le n$ and nonzero $v\in F_q^n$, the
uniformly sampled $k$-dimensional linear code contains $v$ with probability $(q^k-1)/(q^n-1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks about simultaneous primal and dual
distance. The probability $(q^k-1)/(q^n-1)$ at a fixed nonzero word is the finite incidence
calculation used here, not a formula stated in the exercise. -/
theorem membership_probability (hk : k ≤ n) (hn : 0 < n) (v : Fin n → F) (hv : v ≠ 0) :
    open scoped Classical in
    (#{C ∈ grass F n k | v ∈ C} : ℝ) / (grass F n k).card =
      ((Fintype.card F ^ k - 1 : ℕ) : ℝ) / (Fintype.card F ^ n - 1 : ℕ) := by
  classical
  have hp : 0 < Fintype.card F ^ n - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card hn.ne')
  apply (div_eq_div_iff (ne_of_gt (by exact_mod_cast grass_pos F hk))
    (ne_of_gt (by exact_mod_cast hp))).mpr
  rw [mul_comm ((Fintype.card F ^ k - 1 : ℕ) : ℝ)]
  exact_mod_cast incidence F k v hv

private noncomputable def dualPerm : LinearCode F (Fin n) ≃ LinearCode F (Fin n) :=
  ⟨dual, dual, dual_dual, dual_dual⟩

private lemma dual_rank (C : LinearCode F (Fin n)) (hk : k ≤ n) :
    C ∈ grass F n k ↔ C.dual ∈ grass F n (n - k) := by
  rw [mem_grass, mem_grass]
  have h := finrank_add_finrank_dual C
  rw [Fintype.card_fin] at h; omega

/-- **Duality bijection on the uniform ensemble.**
For any finite field, length $n$ and $k\le n$, orthogonal complementation gives a bijection
from the $k$-dimensional codes to the $\max\{n-k,0\}$-dimensional codes. The output is the
orthogonal dual under the standard coordinate dot product.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88 (uniformity under duality). -/
noncomputable def dualEquiv (hk : k ≤ n) : ↥(grass F n k) ≃ ↥(grass F n (n - k)) := by
  classical
  exact (dualPerm F).subtypeEquiv (dual_rank F · hk)

/-- **The bijection sends a code to its orthogonal dual.**
For a finite field and $k\le n$, the code underlying the image of a dimension-$k$ code is its
orthogonal dual for the coordinate dot product, not an independent random code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88 (duality map). -/
theorem dualEquiv_apply (hk : k ≤ n) (C : ↥(grass F n k)) :
    (dualEquiv F hk C).val = C.val.dual := by
  unfold dualEquiv dualPerm
  rfl

/-- **Low-weight ball volume.**
For a $q$-letter alphabet, length $n$, and positive target distance $d$, this is the number of
words at distance strictly below $d$ from a fixed word, including the center. The index $j$
counts disagreements; choosing $j$ positions and their replacement letters gives each summand.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks about the GV bound. Here the
centered ball with weights strictly below the target distance is used to count bad nonzero
words, subtracting the center in the failure bound. -/
@[expose] def volume (q n d : ℕ) := ∑ j ∈ range d, n.choose j * (q - 1) ^ j

private lemma one_side [DecidableEq F] (hd : 0 < d) (k : ℕ) :
    open scoped Classical in
    #{C ∈ grass F n k | C.minDist < (d : ℕ∞)} * (Fintype.card F ^ n - 1) ≤
      (grass F n k).card * ((volume (Fintype.card F) n d - 1) * (Fintype.card F ^ k - 1)) := by
  classical
  let G := grass F n k
  let B := (Hamming.ball (0 : Fin n → F) (d - 1)).erase 0
  let E (v : Fin n → F) := G.filter (fun C ↦ v ∈ C)
  have hb : B.card = volume (Fintype.card F) n d - 1 := by
    simp [B, Hamming.card_ball, volume, Nat.sub_add_cancel hd]
  have hs : G.filter (fun C ↦ C.minDist < (d : ℕ∞)) ⊆ B.biUnion E := by
    intro C hC
    obtain ⟨hg, hm⟩ := mem_filter.mp hC
    rw [minDist_eq_minWeight, ← not_le, le_minWeight_iff] at hm
    push Not at hm
    obtain ⟨v, hv, hv₀, hsmall⟩ := hm
    have hnorm : hammingNorm v < d := by exact_mod_cast hsmall
    refine mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv₀, ?_⟩, mem_filter.mpr ⟨hg, hv⟩⟩
    rw [Hamming.mem_ball, hammingDist_zero_left]; omega
  calc
    _ ≤ (∑ v ∈ B, (E v).card) * (Fintype.card F ^ n - 1) :=
      Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)
    _ = _ := by
      rw [sum_mul, sum_congr rfl (fun v hv ↦ incidence F k v (mem_erase.mp hv).1), sum_const, hb,
        nsmul_eq_mul, Nat.cast_id]; ring

/-- **Simultaneous failure bound.**
Fix a $q$-element field with decidable equality, natural $0\le k\le n$ with $n>0$, and
positive distances $d,e$. Write $x^- = \max\{x-1,0\}$, $h=\max\{n-k,0\}$ and
$V_j=\sum_{i<j}\binom ni(q^-)^i$. Put $B=(V_d)^-(q^k)^-+(V_e)^-(q^h)^-$. For a uniform
$k$-dimensional linear code, the probability that its distance is below $d$ or its orthogonal
dual has distance below $e$ is at most $B/(q^n)^-$. The zero code has infinite minimum
distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks for the two GV bounds. Here
counting nonzero incidences in the two low-weight balls gives the explicit finite upper bound
on the union of failures for one code and its actual dual. -/
theorem failure_bound [DecidableEq F] (hk : k ≤ n) (hn : 0 < n) (hd : 0 < d) (he : 0 < e) :
    open scoped Classical in
    let G := grass F n k
    let q := Fintype.card F
    (#{C ∈ G | C.minDist < (d : ℕ∞) ∨ C.dual.minDist < (e : ℕ∞)} : ℝ) / G.card ≤
      (((volume q n d - 1) * (q ^ k - 1) + (volume q n e - 1) * (q ^ (n - k) - 1) : ℕ) : ℝ) /
        (q ^ n - 1 : ℕ) := by
  classical
  let G := grass F n k
  let G' := grass F n (n - k)
  let q := Fintype.card F
  have hc : G.card = G'.card := card_equiv (dualPerm F) (dual_rank F · hk)
  have hpair : #{C ∈ G | C.dual.minDist < (e : ℕ∞)} = #{C ∈ G' | C.minDist < (e : ℕ∞)} := by
    apply card_equiv (dualPerm F)
    intro C
    simp only [mem_filter]
    exact and_congr (dual_rank F C hk) Iff.rfl
  let A := G.filter fun C ↦ C.minDist < (d : ℕ∞)
  let B := G.filter fun C ↦ C.dual.minDist < (e : ℕ∞)
  let L := q ^ n - 1
  let X := (volume q n d - 1) * (q ^ k - 1)
  let Y := (volume q n e - 1) * (q ^ (n - k) - 1)
  have h₁ : A.card * L ≤ G.card * X := one_side F hd k
  have h₂ : B.card * L ≤ G.card * Y := by
    dsimp only [B]; rw [hpair, hc]; exact one_side F he (n - k)
  have hden : 0 < L := Nat.sub_pos_of_lt (one_lt_pow₀ (Fintype.one_lt_card (α := F)) hn.ne')
  dsimp only
  rw [filter_or]
  apply (div_le_div_iff₀ (by exact_mod_cast grass_pos F hk) (by exact_mod_cast hden)).mpr
  have hcross : (A ∪ B).card * L ≤ (X + Y) * G.card := calc
    _ ≤ (A.card + B.card) * L := Nat.mul_le_mul_right _ (card_union_le A B)
    _ ≤ _ := by rw [Nat.add_mul, Nat.mul_comm (X + Y), Nat.mul_add]; exact Nat.add_le_add h₁ h₂
  exact_mod_cast hcross

/-- **Existence of a code meeting both distance targets.**
Fix a $q$-element field with decidable equality, natural $0\le k\le n$ with $n>0$, and
positive distances $d,e$. Write $x^- = \max\{x-1,0\}$, $h=\max\{n-k,0\}$ and
$V_j=\sum_{i<j}\binom ni(q^-)^i$. Put $B=(V_d)^-(q^k)^-+(V_e)^-(q^h)^-$. If $B<(q^n)^-$, there
exists a $k$-dimensional code with minimum distance at least $d$ whose orthogonal dual has
minimum distance at least $e$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.4, p. 88, asks about random primal and dual GV
distances. Here the strict numerical criterion $B<q^n-1$ proves finite existence for chosen
distance targets, not a separate asymptotic rate theorem. -/
theorem exists_code [DecidableEq F] (hk : k ≤ n) (hn : 0 < n) (hd : 0 < d) (he : 0 < e)
    (hlt : let q := Fintype.card F
      (volume q n d - 1) * (q ^ k - 1) + (volume q n e - 1) * (q ^ (n - k) - 1) < q ^ n - 1) :
    ∃ C : LinearCode F (Fin n), finrank F C = k ∧
      (d : ℕ∞) ≤ C.minDist ∧ (e : ℕ∞) ≤ C.dual.minDist := by
  classical
  by_contra! h
  have hbad : (grass F n k).filter (fun C ↦ C.minDist < (d : ℕ∞) ∨ C.dual.minDist < (e : ℕ∞)) =
      grass F n k := filter_true_of_mem fun C hC ↦ by
    by_cases hd' : (d : ℕ∞) ≤ C.minDist
    · exact Or.inr (h C ((mem_grass F C).mp hC) hd')
    · exact Or.inl (lt_of_not_ge hd')
  have hu := failure_bound F hk hn hd he
  dsimp only at hu hlt
  rw [hbad, div_self (Nat.cast_ne_zero.mpr (grass_pos F hk).ne')] at hu
  have hp : 0 < Fintype.card F ^ n - 1 := Nat.zero_lt_of_lt hlt
  have hl := (one_le_div₀ (show (0 : ℝ) < (Fintype.card F ^ n - 1 : ℕ) by exact_mod_cast hp)).mp hu
  exact hlt.not_ge (by exact_mod_cast hl)

end Cslib.CodingTheory.PrimalDualGVDistance
