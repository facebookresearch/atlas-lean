/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Tactic

/-!
# Counting compatible multipliers for binary subfield subcodes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. Parts (3)–(4) ask for a
compatible-multiplier bound and a finite distance consequence over a binary extension field.
Here these are obtained by counting nonzero binary witnesses; the asymptotic conclusion in part
(5) is not asserted.
-/

namespace Cslib.CodingTheory.Alternant

open Polynomial Finset

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {n k : ℕ}

/-- **Binary subfield subcode of a weighted evaluation code.** Let $F$ be a field extension of
$\mathbb F_2$, $α_i$ a family of $n$ evaluation points, $v_i$ nonzero field multipliers and $k$
a natural degree cutoff. A binary word belongs when it is the coordinatewise product of $v$
and the evaluations of one polynomial of degree below $k$, using the given subfield embedding.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. The book defines the binary
intersection of a GRS code over a finite field of order 2^m. Here the same intersection is
defined using an embedding of the binary field in an arbitrary extension field. -/
@[expose] public noncomputable def binaryCode (α : Fin n → F) (k : ℕ) (v : Fin n → Fˣ) :
    LinearCode (ZMod 2) (Fin n) :=
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → F) := {
    toFun c i := algebraMap (ZMod 2) F (c i) / (v i : F)
    map_add' x y := by ext i; simp [add_div]
    map_smul' r x := by ext i; simp [Algebra.smul_def, mul_div_assoc] }
  ((ReedSolomon.code α k).restrictScalars (ZMod 2)).comap L

/-- **Binary membership by polynomial evaluation.** Let $F$ be an extension of $\mathbb F_2$,
fix $n$ evaluation points $α_i$, unit multipliers $v_i$ and a natural cutoff $k$. A binary
word $c$ is in the intersection code exactly when some polynomial $f$ of degree below $k$
satisfies $v_i f(α_i)=c_i$ in the extension field at every coordinate.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. The exercise defines membership by
intersection with binary words. Here the condition is expressed coordinatewise as existence of
one degree-below-k polynomial satisfying all multiplier equations over the given extension. -/
public theorem mem_binaryCode {α : Fin n → F} {v : Fin n → Fˣ} {c : Fin n → ZMod 2} :
    c ∈ binaryCode α k v ↔ ∃ f : F[X], f.degree < k ∧
      ∀ i, f.eval (α i) * (v i : F) = algebraMap (ZMod 2) F (c i) := by
  change (fun i ↦ algebraMap (ZMod 2) F (c i) / (v i : F)) ∈ ReedSolomon.code α k ↔ _
  rw [ReedSolomon.mem_code]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [funext_iff]; exact forall_congr' fun i ↦ eq_div_iff (v i).ne_zero

private abbrev zeros (c : Fin n → ZMod 2) := univ.filter fun i ↦ c i = 0

private lemma factor_at_zeros {α : Fin n → F} (hα : Function.Injective α) {v : Fin n → Fˣ}
    {c : Fin n → ZMod 2} (hc : c ≠ 0) (hm : c ∈ binaryCode α k v) :
    let P := ∏ i ∈ zeros c, (X - C (α i))
    ∃ g : F[X], (zeros c).card + g.natDegree < k ∧
      ∀ i, (P * g).eval (α i) * (v i : F) = algebraMap (ZMod 2) F (c i) := by
  intro P
  obtain ⟨f, hf, hv⟩ := mem_binaryCode.mp hm
  have hf0 : f ≠ 0 := by
    intro he
    apply hc
    funext i
    have hh := hv i
    change c i = 0
    apply (algebraMap (ZMod 2) F).injective
    simpa only [he, eval_zero, zero_mul, map_zero] using hh.symm
  have hP : P ∣ f := by
    refine prod_dvd_of_coprime (fun _ _ _ _ h ↦ pairwise_coprime_X_sub_C hα h) fun i hi ↦ ?_
    apply dvd_iff_isRoot.mpr
    exact (mul_eq_zero.mp (by simpa [(mem_filter.mp hi).2] using hv i)).resolve_right (v i).ne_zero
  obtain ⟨g, hg⟩ := hP
  have hdeg := (natDegree_lt_iff_degree_lt hf0).mpr hf
  rw [hg, natDegree_mul (monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (α i))).ne_zero
    (fun hh ↦ hf0 (by rw [hg, hh, mul_zero]))] at hdeg
  have hPd : P.natDegree = (zeros c).card := by
    simp only [P, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (α i)), natDegree_X_sub_C,
      sum_const, smul_eq_mul, mul_one]
  exact ⟨g, hPd ▸ hdeg, hg ▸ hv⟩

/-- **Multiplier bound for a prescribed nonzero word.**
Over a finite field $F$ of size $q$ extending $\mathbb F_2$, take $n$ distinct evaluation
nodes and a natural $k\le n$. Fix a nonzero binary word $c$. At most $u^k$ vectors of unit
multipliers make $c$ a weighted evaluation of a polynomial of degree below $k$, where
$u=\max\{q-1,0\}$. When $c$ is zero at $k$ or more positions, no multiplier vector works.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. Part (3) asks for the upper bound
(q−1)^k when q=2^m. Here it is proved at distinct nodes by counting compatible multipliers,
including impossibility when the prescribed nonzero word has at least k zero positions. -/
public theorem compatible_multiplier_count [Finite F] {α : Fin n → F} (hα : Function.Injective α)
    (hk : k ≤ n) {c : Fin n → ZMod 2} (hc : c ≠ 0) :
    Nat.card {v : Fin n → Fˣ // c ∈ binaryCode α k v} ≤ (Nat.card F - 1) ^ k ∧
      (k ≤ (univ.filter fun i ↦ c i = 0).card → ∀ v, c ∉ binaryCode α k v) := by
  classical
  let Z := zeros c
  have hnone (hh : k ≤ Z.card) (v : Fin n → Fˣ) (h : c ∈ binaryCode α k v) : False := by
    obtain ⟨g, hg, _⟩ := factor_at_zeros hα hc h
    change Z.card + g.natDegree < k at hg
    omega
  refine ⟨?_, hnone⟩
  let A := {v : Fin n → Fˣ // c ∈ binaryCode α k v}
  by_cases hz : k ≤ Z.card
  · have : IsEmpty A := ⟨fun v ↦ hnone hz v.val v.property⟩
    change Nat.card A ≤ _
    simp
  obtain ⟨W, hW, hcard⟩ := exists_subset_card_eq (s := Zᶜ) (n := k - Z.card)
    (by rw [card_compl, Fintype.card_fin]; omega)
  let J := Z ∪ W
  have hdis : Disjoint Z W := disjoint_left.mpr fun i hi h ↦ (mem_compl.mp (hW h)) hi
  have hJ : J.card = k := by rw [card_union_of_disjoint hdis, hcard]; omega
  let key (v : A) (i : J) := v.val i.val
  have hinj : Function.Injective key := by
    intro v w heq
    have he (i : Fin n) (hi : i ∈ J) : v.val i = w.val i := congrFun heq ⟨i, hi⟩
    let P := ∏ i ∈ Z, (X - C (α i))
    obtain ⟨g, hg, hv⟩ := factor_at_zeros hα hc v.property
    obtain ⟨g', hg', hw⟩ := factor_at_zeros hα hc w.property
    change ∀ i, (P * g).eval (α i) * _ = _ at hv
    change ∀ i, (P * g').eval (α i) * _ = _ at hw
    have hPw (i : Fin n) (hi : i ∈ W) : P.eval (α i) ≠ 0 := by
      rw [show P = _ from rfl, eval_prod]
      refine prod_ne_zero_iff.mpr fun j hj ↦ ?_
      simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact hα.ne (fun hh ↦ (mem_compl.mp (hW hi)) (hh ▸ hj))
    let e := W.orderEmbOfFin rfl
    have hdeg (f : F[X]) (h : (zeros c).card + f.natDegree < k) : f ∈ degreeLT F W.card := by
      have hlt : f.natDegree < W.card := by
        rw [hcard]; change Z.card + f.natDegree < k at h; omega
      exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hlt))
    have hgg : g = g' := by
      apply ReedSolomon.injOn_encode (hα.comp e.injective) le_rfl (hdeg g hg) (hdeg g' hg')
      funext t
      let i := e t
      have hi : i ∈ W := W.orderEmbOfFin_mem _ t
      have h := (hv i).trans (hw i).symm
      rw [he i (mem_union_right _ hi), eval_mul, eval_mul] at h
      exact mul_left_cancel₀ (hPw i hi) (mul_right_cancel₀ (w.val i).ne_zero h)
    subst g'
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Z
    · exact he i (mem_union_left _ hi)
    · apply Units.ext
      have hn : algebraMap (ZMod 2) F (c i) ≠ 0 := (_root_.map_ne_zero _).mpr (fun hh ↦
        hi (mem_filter.mpr ⟨mem_univ _, hh⟩))
      have hp : (P * g).eval (α i) ≠ 0 := fun h ↦ hn (by rw [← hv i, h, zero_mul])
      exact mul_left_cancel₀ hp ((hv i).trans (hw i).symm)
  calc
    Nat.card A ≤ Nat.card (J → Fˣ) := Nat.card_le_card_of_injective key hinj
    _ = _ := by
      rw [Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card (α := J), Fintype.card_coe, hJ]

/-- **A binary subfield subcode with prescribed distance.**
Fix a $q$-element field extending $\mathbb F_2$, distinct nodes of evaluation indexed by $n$
positions, a natural $k\le n$, and an integer target $D\ge1$. Set $u=\max\{q-1,0\}$ and
$V=\sum_{0\le j<D}\binom nj$. If $\max\{V-1,0\}<u^{\max\{n-k,0\}}$, there are nonzero column
multipliers for which the binary words among the weighted evaluations of degree below $k$ form
a code of minimum Hamming distance at least $D$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. Part (4) asks for a distance-D code
when the entire binary radius-(D−1) ball has volume V below (q−1)^(n−k). Here only nonzero
witnesses are counted, so the sufficient strict comparison uses V−1. -/
public theorem exists_multiplier_minDist [Finite F] {α : Fin n → F} (hα : Function.Injective α)
    (hk : k ≤ n) {D : ℕ} (hD : 0 < D)
    (hvol : (∑ i ∈ range D, n.choose i) - 1 < (Nat.card F - 1) ^ (n - k)) :
    ∃ v : Fin n → Fˣ, (D : ℕ∞) ≤ (binaryCode α k v).minDist := by
  classical
  let := Fintype.ofFinite F
  let q := Nat.card F - 1
  let B := (Hamming.ball (0 : Fin n → ZMod 2) (D - 1)).erase 0
  let A (c : Fin n → ZMod 2) := univ.filter fun v : Fin n → Fˣ ↦ c ∈ binaryCode α k v
  have hB : B.card = (∑ i ∈ range D, n.choose i) - 1 := by
    have hz : (0 : Fin n → ZMod 2) ∈ Hamming.ball 0 (D - 1) := by simp
    simp only [B, card_erase_of_mem hz, Hamming.card_ball, Fintype.card_fin, ZMod.card,
      Nat.sub_add_cancel hD, show 2 - 1 = 1 by decide, one_pow, mul_one]
  have hA (c) (hc : c ∈ B) : (A c).card ≤ q ^ k := by
    have h := (compatible_multiplier_count (k := k) hα hk (mem_erase.mp hc).1).1
    rwa [Nat.card_eq_fintype_card (α := {v : Fin n → Fˣ // c ∈ binaryCode α k v}),
      Fintype.card_subtype] at h
  have hq : 0 < q := by
    have := Fintype.one_lt_card (α := F)
    simpa only [q, Nat.card_eq_fintype_card, Nat.sub_pos_iff_lt] using this
  have hlt : (B.biUnion A).card < (univ : Finset (Fin n → Fˣ)).card := calc
    _ ≤ ∑ c ∈ B, (A c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ B, q ^ k := sum_le_sum hA
    _ = B.card * q ^ k := by simp
    _ < q ^ (n - k) * q ^ k := Nat.mul_lt_mul_of_pos_right (hB ▸ hvol) (pow_pos hq _)
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel hk]; simp [q, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card (h := hlt)
  refine ⟨v, ?_⟩
  rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
  intro c hc hne
  suffices D ≤ hammingNorm c by exact_mod_cast this
  by_contra! h
  apply hv
  exact mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hne, Hamming.mem_ball.mpr (by
    rw [hammingDist_zero_left]; omega)⟩, mem_filter.mpr ⟨mem_univ _, hc⟩⟩

end Cslib.CodingTheory.Alternant
