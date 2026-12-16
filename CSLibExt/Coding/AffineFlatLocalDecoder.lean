/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# One-shot affine restriction decoding of a Reed–Muller symbol

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1 and Lemma 13.1.5, pp. 275–277. The book
uses a single affine restriction and interpolation inside an amplified decoder. Here only the
single-symbol step is formalized, using a punctured sum instead of interpolation.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller
open Finset MvPolynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m s r : ℕ}

private abbrev Pt (F : Type*) (m : ℕ) := Fin m → F
private abbrev Dirs (F : Type*) (m s : ℕ) := Fin s → Fin m → F

/-- **Punctured affine decoder.** Given a received table $w:F^m\to F$, a target $x$, and
$s$ direction vectors $A_j$ over the finite field $F$, return the negative sum of the
answers at $x+\sum_j z_j A_j$ over $z\in F^s\setminus\{0\}$. The query budget is $\max\{q^s-1,0\}$
for $q=|F|$; if different parameters give the same query, its multiplicity is retained.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Algorithm 13.1.1 and Lemma 13.1.5, pp. 275–277, recover a
missing value by interpolating the punctured affine restriction. The negative-sum
implementation and its multiplicity convention are given here. -/
def flatDecode (w : (Fin m → F) → F) (x : Fin m → F) (A : Fin s → Fin m → F) : F :=
  -∑ z ∈ (univ : Finset (Fin s → F)).erase 0, w (x + ∑ j, z j • A j)

omit [DecidableEq F] in
private lemma sum_clean (w : Pt F m → F) (hw : w ∈ code F (Fin m) r)
    (hdeg : r < s * (Fintype.card F - 1)) (x : Pt F m) (A : Dirs F m s) :
    ∑ z : Pt F s, w (x + ∑ j, z j • A j) = 0 := by
  obtain ⟨p,hp,hev⟩ := mem_code_iff.mp hw
  let H (i : Fin m) : MvPolynomial (Fin s) F := C (x i) + ∑ j, C (A j i) * X j
  have hH i : (H i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _; exact (totalDegree_mul ..).trans (by simp)
  let P : MvPolynomial (Fin s) F := ∑ e ∈ p.support, C (p.coeff e) * ∏ i, (H i)^(e i)
  have hP : P.totalDegree ≤ p.totalDegree := by
    apply totalDegree_finsetSum_le; intro e he
    apply (totalDegree_mul ..).trans; simp only [totalDegree_C, zero_add]
    calc _ ≤ ∑ i, ((H i)^(e i)).totalDegree := totalDegree_finsetProd ..
         _ ≤ ∑ i, e i := sum_le_sum fun i _ ↦
             (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (e i) (hH i))
         _ ≤ _ := by
           have hh := le_totalDegree he
           rwa [Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)] at hh
  have hsum := sum_eval_eq_zero P (hP.trans_lt (hp.trans_lt (by simpa [Nat.mul_comm] using hdeg)))
  have hpt (z : Pt F s) : eval z P = w (x + ∑ j, z j • A j) := by
    rw [← hev, eval_eq' (x + ∑ j, z j • A j) p]
    simp [P,H,Pi.add_apply, Finset.sum_apply, mul_comm]
  simpa only [hpt] using hsum

private lemma card_query (x : Pt F m) {z : Pt F s} (hz : z ≠ 0) (E : Finset (Pt F m)) :
    #{A : Dirs F m s | x + ∑ j, z j • A j ∈ E} * Fintype.card (Pt F m) =
      E.card * Fintype.card (Dirs F m s) := by
  let f : Dirs F m s →+ Pt F m :=
    { toFun := fun A ↦ ∑ j, z j • A j
      map_zero' := by simp
      map_add' := fun A B ↦ by simp [smul_add, sum_add_distrib] }
  have hs : Function.Surjective f := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
    change z j ≠ 0 at hj
    intro y
    refine ⟨Pi.single j ((z j)⁻¹ • y), ?_⟩
    change ∑ i, z i • Pi.single j ((z j)⁻¹ • y) i = y
    rw [sum_eq_single j, Pi.single_eq_same, smul_smul, mul_inv_cancel₀ hj, one_smul]
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, smul_zero]
    · simp
  let b := #{A | f A = 0}
  have hf (v : Pt F m) : #{A | x + f A = v} = b := by
    simp_rw [add_comm x, ← eq_sub_iff_add_eq]
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hs _) (hs _)
  have hcount (T : Finset (Pt F m)) : #{A | x + f A ∈ T} = T.card*b := by
    rw [← sum_card_fiberwise_eq_card_filter univ T (fun A ↦ x + f A)]
    simp only [hf, sum_const, nsmul_eq_mul, Nat.cast_id]
  have htotal := hcount univ
  simp only [mem_univ, filter_true, card_univ] at htotal
  change #{A | x + f A ∈ E} * _ = _
  rw [hcount, htotal]; ac_rfl

/-- **One-shot local decoding guarantee.** Let $c$ be a degree-$r$ Reed–Muller evaluation
table on $F^m$ for a finite field of size $q$, and let $w$ disagree with $c$ at $e$ points.
For $r<s(q-1)$ and any target $x$, sample the $s$ columns of $A$ independently and uniformly
in $F^m$. The decoder succeeds with probability at least $1-(q^s-1)e/q^m$, hence at least
$2/3$ if $3eq^s\le q^m$. The fractions are uniform counts on all matrices, without a rank
condition. One may take $s=\lceil(r+1)/(q-1)\rceil$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §13.1, Lemma 13.1.5 and (13.1), pp. 276–277, bound bad-query
probability by $(q^s-1)e/q^m$ and give success at least $2/3$ for $s=\lceil(r+1)/(q-1)\rceil$
and $3eq^s\le q^m$. Here the bound is proved for the negative-sum decoder for every $s$ with
$r<s(q-1)$, without assuming full rank. -/
theorem flatDecode_success {c : (Fin m → F) → F} (hc : c ∈ code F (Fin m) r)
    (w : (Fin m → F) → F) (x : Fin m → F) (hr : r < s * (Fintype.card F - 1)) :
    let q := Fintype.card F
    let e := hammingDist w c
    let prob := (#{A : Fin s → Fin m → F | flatDecode w x A = c x} : ℝ) /
      Fintype.card (Fin s → Fin m → F)
    1 - (q^s-1 : ℝ)*e/q^m ≤ prob ∧ (3*e*q^s ≤ q^m → 2/3 ≤ prob) := by
  classical
  let Z := (univ : Finset (Pt F s)).erase 0
  let E := univ.filter fun y ↦ w y ≠ c y
  let N := Fintype.card (Dirs F m s)
  let Q := Fintype.card (Pt F m)
  let B (z : Pt F s) := univ.filter fun A : Dirs F m s ↦ x + ∑ j, z j • A j ∈ E
  let good := univ.filter fun A : Dirs F m s ↦ flatDecode w x A = c x
  have hcov : goodᶜ ⊆ Z.biUnion B := by
    intro A hA; by_contra hn
    have hagree (z) (hz : z ∈ Z) : w (x + ∑ j, z j • A j) = c (x + ∑ j, z j • A j) := by
      by_contra hbad
      exact hn (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩⟩)
    have hzero := sum_clean c hc hr x A
    rw [← sum_erase_add _ _ (mem_univ (0 : Pt F s))] at hzero
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at hzero
    apply (mem_compl.mp hA) (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    change -(∑ z ∈ Z, _) = _
    rw [sum_congr rfl hagree]; apply neg_eq_iff_add_eq_zero.mpr
    change (∑ z ∈ Z, c (x + ∑ j, z j • A j)) + c x = 0 at hzero
    exact hzero
  have hfail : goodᶜ.card * Q ≤ Z.card * (E.card * N) := calc
    _ ≤ (∑ z ∈ Z, (B z).card) * Q :=
      Nat.mul_le_mul_right _ ((card_le_card hcov).trans card_biUnion_le)
    _ = _ := by
      rw [sum_mul, sum_congr rfl (fun z hz ↦ card_query x (mem_erase.mp hz).1 E), sum_const,
        nsmul_eq_mul]
      rfl
  have hsplit : goodᶜ.card + good.card = N := card_compl_add_card _
  have hQ : Q = Fintype.card F ^ m := by simp [Q]
  have hZ : Z.card + 1 = Fintype.card F ^ s := by
    rw [Finset.card_erase_add_one (mem_univ (0 : Pt F s))]; simp [Pt]
  have hQpos : (0:ℝ) < Q := by exact_mod_cast Fintype.card_pos
  have hNpos : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  change 1 - ((Fintype.card F : ℝ)^s-1)*E.card/(Fintype.card F : ℝ)^m ≤ good.card/N ∧
    (3*E.card*Fintype.card F^s ≤ Fintype.card F^m → (2:ℝ)/3 ≤ good.card/N)
  have hZ' : (Z.card:ℝ) + 1 = (Fintype.card F:ℝ)^s := by exact_mod_cast hZ
  have hQ' : (Q:ℝ) = (Fintype.card F:ℝ)^m := by exact_mod_cast hQ
  rw [← hQ', ← hZ']
  have hfr : (goodᶜ.card:ℝ)*Q ≤ Z.card*(E.card*(N:ℝ)) := by exact_mod_cast hfail
  have hsr : (goodᶜ.card:ℝ) + good.card = N := by exact_mod_cast hsplit
  have hlow : 1 - (Z.card:ℝ)*E.card/Q ≤ good.card/N := by
    rw [le_div_iff₀ hNpos]; field_simp; nlinarith only [hfr, congrArg (fun v : ℝ ↦ v*Q) hsr]
  refine ⟨by simpa only [add_sub_cancel_right] using hlow, fun h ↦ ?_⟩
  have hb : 3 * E.card * Z.card ≤ Q := by
    rw [hQ]; exact (Nat.mul_le_mul_left _ (by omega : Z.card ≤ Fintype.card F ^ s)).trans h
  have hbr : 3 * (E.card:ℝ) * Z.card ≤ Q := by exact_mod_cast hb
  apply le_trans _ hlow; rw [le_sub_iff_add_le, ← le_sub_iff_add_le', le_sub_iff_add_le]
  field_simp; linarith

end Cslib.CodingTheory.ReedMuller
