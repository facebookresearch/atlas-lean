/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finiteness

/-!
# Average support of a uniformly selected subcode

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(1)–(2), p. 156, asks for an average-support
formula and a Plotkin bound using block length $n$. Here the formula uses the number of active
coordinates, which agrees with $n$ for a full-support code.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace Cslib.CodingTheory.AverageSubcodeSupport

open Finset Module

variable {F I : Type*} [Field F] [Fintype F] [Fintype I]

/-- **Uniform sample space of subcodes.**
For a linear code $C$ on finitely many coordinates over a finite field and a natural $r$, collect
all linear subspaces of $C$ of dimension $r$, each occurring once rather than once per basis.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(1), p. 156, poses a mean-support question
for a uniformly sampled subcode. -/
noncomputable def family (C : LinearCode F I) (r : ℕ) : Finset (Submodule F C) := by
  classical
  let : Fintype (Submodule F C) := Fintype.ofFinite _
  exact univ.filter fun D ↦ finrank F D = r

private lemma mem_family (C : LinearCode F I) (r : ℕ) (D : Submodule F C) :
    D ∈ family C r ↔ finrank F D = r := by classical simp [family]

private lemma nonempty_family (C : LinearCode F I) {r : ℕ} (hr : r ≤ finrank F C) :
    (family C r).Nonempty := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr
  exact ⟨_, (mem_family ..).mpr ((finrank_span_eq_card hv).trans (Fintype.card_fin r))⟩

private def coord (C : LinearCode F I) (i : I) : Dual F C := (LinearMap.proj i).comp C.subtype

/-- **Coordinate support of a subcode.**
For a subspace $D$ of a finite linear code $C$, count the coordinates where some word of $D$
has a nonzero entry. Taking $D=C$ inside itself gives the effective length of the ambient code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, p. 156: Exercise 7.15 defines support; Exercise 7.16(1)
asks about its mean size. -/
noncomputable def supportSize (C : LinearCode F I) (D : Submodule F C) : ℕ := by
  classical
  exact #{i | ¬D ≤ (coord C i).ker}

/-- **Support size by coordinate witnesses.**
For a subcode $D$ of a finite linear code $C$, its support size counts exactly the indices $i$
for which a word $w$ in $D$ has $w_i\ne0$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, p. 156: the support convention in Exercise 7.15 is used in
the mean-support problem posed in Exercise 7.16(1). -/
theorem supportSize_eq (C : LinearCode F I) (D : Submodule F C) :
    open scoped Classical in supportSize C D = #{i | ∃ w : C, w ∈ D ∧ w.val i ≠ 0} := by
  classical
  unfold supportSize
  congr 1
  apply filter_congr
  intro i _
  change (¬∀ w : C, w ∈ D → w.val i = 0) ↔ _
  simp only [not_forall, exists_prop]

private lemma equal_hits (C : LinearCode F I) (r : ℕ) (f g : Dual F C) (hf : f ≠ 0) (hg : g ≠ 0) :
    open scoped Classical in
    #{D ∈ family C r | ¬D ≤ f.ker} = #{D ∈ family C r | ¬D ≤ g.ker} := by
  classical
  have hdim : finrank F f.ker = finrank F g.ker := by
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    have := Dual.finrank_ker_add_one_of_ne_zero hg
    omega
  let : Free F f.ker := Module.Free.of_divisionRing F f.ker
  let : Free F g.ker := Module.Free.of_divisionRing F g.ker
  let e := LinearEquiv.ofFinrankEq f.ker g.ker hdim
  obtain ⟨u, hu⟩ := Submodule.exists_linearEquiv_restrict_eq e
  let T := Submodule.orderIsoMapComap u
  have hmap : T f.ker = g.ker := by
    change f.ker.map u.toLinearMap = g.ker
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hu ⟨v, hv⟩) ▸ (e ⟨v, hv⟩).property
    · intro hx
      let v := e.symm ⟨x, hx⟩
      exact ⟨v.val, v.prop, (hu v).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  apply card_equiv T.toEquiv
  intro D
  simp only [mem_filter, mem_family]
  change (_ ∧ _) ↔ finrank F (D.map u.toLinearMap) = r ∧ ¬T D ≤ g.ker
  rw [u.finrank_map_eq, ← hmap, T.le_iff_le]

private lemma active_count (C : LinearCode F I) (r : ℕ) (f : Dual F C) (hf : f ≠ 0) :
    open scoped Classical in
    #{D ∈ family C r | ¬D ≤ f.ker} * (Fintype.card F ^ finrank F C - 1) =
      (family C r).card * (Fintype.card F ^ finrank F C - Fintype.card F ^ (finrank F C - r)) := by
  classical
  let G := family C r
  let U := Dual F C
  let : _root_.Finite U := Finite.of_injective (fun f : U ↦ (f : C → F)) DFunLike.coe_injective
  let : Fintype U := Fintype.ofFinite _
  let q := Fintype.card F
  let k := finrank F C
  have hcard : Fintype.card U = q ^ k := (Module.card_eq_pow_finrank (K := F)).trans (by
    rw [Subspace.dual_finrank_eq])
  let hit (g : U) := #{D ∈ G | ¬D ≤ g.ker}
  have same (g : U) (hg : g ∈ univ.erase 0) : hit g = hit f :=
    equal_hits C r g f (mem_erase.mp hg).1 hf
  have hz : hit 0 = 0 := by simp [hit]
  have per (D : Submodule F C) (hD : D ∈ G) : #{g : U | ¬D ≤ g.ker} = q ^ k - q ^ (k - r) := by
    have hd := (mem_family ..).mp hD
    have hd' := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    have hdim : finrank F D.dualAnnihilator = k - r := by dsimp [k]; omega
    have he : univ.filter (fun g : U ↦ ¬D ≤ g.ker) =
        (univ.filter (fun g : U ↦ g ∈ D.dualAnnihilator))ᶜ := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_compl]
      exact not_congr (Submodule.mem_dualAnnihilator g).symm
    rw [he, card_compl, hcard]
    have hh : #{g : U | g ∈ D.dualAnnihilator} = Nat.card D.dualAnnihilator := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun g : U ↦ g ∈ D.dualAnnihilator)).symm
    rw [hh, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hdim]
  calc
    _ = ∑ g : U, hit g := by
      rw [← sum_erase_add univ hit (mem_univ 0), hz, add_zero, sum_congr rfl same]
      simp [hcard, q, k, G, hit, Nat.mul_comm]
    _ = ∑ D ∈ G, #{g : U | ¬D ≤ g.ker} := by simp only [hit, card_filter]; rw [sum_comm]
    _ = _ := by rw [sum_congr rfl per]; simp [G, q, k]

private lemma total (C : LinearCode F I) (r : ℕ) :
    let q := Fintype.card F
    let k := finrank F C
    (∑ D ∈ family C r, supportSize C D) * (q ^ k - 1) =
      supportSize C ⊤ * ((family C r).card * (q ^ k - q ^ (k - r))) := by
  classical
  let H (i : I) := #{D ∈ family C r | ¬D ≤ (coord C i).ker}
  let q := Fintype.card F
  let k := finrank F C
  have hsum : (∑ D ∈ family C r, supportSize C D) = ∑ i, H i := by
    simp only [supportSize, H, card_filter]; exact sum_comm
  have he i : H i * (q ^ k - 1) = if coord C i ≠ 0 then
      (family C r).card * (q ^ k - q ^ (k - r)) else 0 := by
    split_ifs with hi
    · exact active_count C r (coord C i) hi
    · simp [H, not_ne_iff.mp hi]
  change _ * (q ^ k - 1) = supportSize C ⊤ * ((family C r).card * (q ^ k - q ^ (k-r)))
  rw [hsum, sum_mul]
  simp_rw [he]
  simp [supportSize, sum_ite, q, k]

/-- **Mean support size of a uniform subcode.**
Let $C$ be a $k$-dimensional linear code over a field of size $q$, on finitely many coordinates,
and $1\le r\le k$. Write $n_{\rm eff}$ for the number of coordinates nonzero somewhere on $C$.
The arithmetic mean of support sizes over all distinct $r$-dimensional subspaces of $C$ is
$n_{\rm eff}(1-1/q^r)q^k/(q^k-1)$. For full support $n_{\rm eff}$ is the block length.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(1), p. 156, asks for an exact mean with the
full block length $n$. As proved here for $1\le r\le k$, it is the effective length that enters
the formula. For a full-support code of dimension $k$ over a field of size $q$, substituting
$|C|=q^k$ gives the printed expression. -/
theorem mean_support (C : LinearCode F I) {r : ℕ} (hr : 0 < r) (hk : r ≤ finrank F C) :
    let q : ℝ := Fintype.card F
    let k := finrank F C
    ((∑ D ∈ family C r, supportSize C D : ℕ) : ℝ) / (family C r).card =
      supportSize C ⊤ * (1 - 1 / q ^ r) * q ^ k / (q ^ k - 1) := by
  classical
  let q := Fintype.card F
  let k := finrank F C
  have hq : 1 < q := Fintype.one_lt_card
  have hqk : 1 < q ^ k := one_lt_pow₀ hq (hr.trans_le hk).ne'
  have hqr : q ^ (k - r) ≤ q ^ k := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
  have hn := total C r
  change (∑ D ∈ family C r, supportSize C D) * (q ^ k - 1) =
    supportSize C ⊤ * ((family C r).card * (q ^ k - q ^ (k - r))) at hn
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) hn
  push_cast [Nat.cast_sub hqk.le, Nat.cast_sub hqr] at he
  have hmul : (q : ℝ) ^ (k - r) * q ^ r = q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hnr : (0 : ℝ) < (family C r).card := by exact_mod_cast card_pos.mpr (nonempty_family C hk)
  have hden : (0 : ℝ) < (q : ℝ) ^ k - 1 := by exact sub_pos.mpr (by exact_mod_cast hqk)
  have hpow : (0 : ℝ) < (q : ℝ) ^ r := by positivity
  change _ / _ = _ * (1 - 1 / (q : ℝ) ^ r) * (q : ℝ) ^ k / ((q : ℝ) ^ k - 1)
  apply (div_eq_div_iff hnr.ne' hden.ne').mpr
  rw [Nat.cast_sum, he]
  field_simp
  linear_combination -(supportSize C ⊤ : ℝ) * hmul

/-- **Generalized Hamming weight.**
For a finite linear code $C$ and $r\le\dim C$, the $r$th generalized weight is the minimum
number of active coordinates among its $r$-dimensional subcodes. A coordinate is active if some
word in the subcode is nonzero there.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.15, p. 156 (the $r$-th generalized Hamming distance
$d_r(C)$, used in Exercise 7.16(2)). The book takes $1\le r\le n$; $r=0$ is also allowed here. -/
noncomputable def weight (C : LinearCode F I) (r : ℕ) (hk : r ≤ finrank F C) : ℕ :=
  (family C r).inf' (nonempty_family C hk) (supportSize C)

/-- **Minimum support is at most the uniform mean.**
For a finite linear code $C$ and $0\le r\le\dim C$, its $r$th generalized weight is at most
the mean support size over all distinct $r$-dimensional subcodes of $C$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(2), p. 156, poses the generalized Plotkin bound as
an exercise ("from previous part or otherwise"); this minimum-to-mean step is not written there and
is proved here. -/
theorem weight_le_mean (C : LinearCode F I) {r : ℕ} (hk : r ≤ finrank F C) :
    (weight C r hk : ℝ) ≤ ((∑ D ∈ family C r, supportSize C D : ℕ) : ℝ) / (family C r).card := by
  have hmin : (family C r).card * weight C r hk ≤ ∑ D ∈ family C r, supportSize C D := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      card_nsmul_le_sum (family C r) (supportSize C) (weight C r hk) (fun D hD ↦ inf'_le _ hD)
  have hn : (0 : ℝ) < (family C r).card := by exact_mod_cast card_pos.mpr (nonempty_family C hk)
  apply (le_div_iff₀ hn).mpr
  rw [mul_comm]; exact_mod_cast hmin

/-- **Generalized Plotkin bound.**
Let $C$ have dimension $k$ over a field of size $q$, let $1\le r\le k$, and let $d_r$ be the
minimum support size of an $r$-dimensional subcode. Put $a=n_{\rm eff}(1-1/q^r)$, where
$n_{\rm eff}$ counts coordinates active somewhere on $C$. If $d_r>a$, then $|C|\le d_r/(d_r-a)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(2), p. 156, asks for a finite Plotkin bound
with threshold $n(1-q^{-r})$. Here effective length replaces $n$ in both the strict hypothesis
and the denominator, recovering the requested expression for full-support codes. -/
theorem plotkin (C : LinearCode F I) {r : ℕ} (hr : 0 < r) (hk : r ≤ finrank F C) :
    let a := (supportSize C ⊤ : ℝ) * (1 - 1 / (Fintype.card F : ℝ) ^ r)
    let d : ℝ := weight C r hk
    a < d → (Nat.card C : ℝ) ≤ d / (d - a) := by
  intro a d ha
  have hm := weight_le_mean C hk
  rw [mean_support C hr hk] at hm
  have hqk : 1 < (Fintype.card F : ℝ) ^ finrank F C := by
    exact_mod_cast one_lt_pow₀ (Fintype.one_lt_card (α := F)) (hr.trans_le hk).ne'
  have hprod := (le_div_iff₀ (sub_pos.mpr hqk)).mp hm
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, Nat.cast_pow]
  apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
  change d * (_ - 1) ≤ a * _ at hprod
  linarith only [hprod]

end Cslib.CodingTheory.AverageSubcodeSupport
