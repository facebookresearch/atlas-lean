/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Complementary jumps of the support hierarchies of dual codes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161.
The exercise asks about ordinary minimum weight, code dimension and systematic encoding. The
shortened-dimension profiles and complementary jump theorem are established here; generalized
weight duality is not stated in the exercise. -/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode.SupportJumps

open Finset Module
variable {F I : Type*} [Field F] [Fintype I]

/-- **Words supported on a coordinate set.**
For a field $F$ and coordinates $I$, take functions zero outside the specified finite
set $S$. This is the ambient coordinate subspace; intersect it with a particular code
to shorten that code. Zero coordinates are retained, preserving the ambient word type.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this support subspace is defined here to study complementary restrictions. -/
def box (F : Type*) [Field F] (S : Finset I) : LinearCode F I where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun ha hb i hi ↦ by simp [Pi.add_apply, ha i hi, hb i hi]
  smul_mem' := fun r _ h i hi ↦ by simp [Pi.smul_apply, h i hi]

omit [Fintype I] in
private lemma box_dim (S : Finset I) : finrank F (box F S) = S.card := by
  classical
  let e : box F S ≃ₗ[F] (S → F) := {
    toFun := fun x i ↦ x.val i.val
    invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ S then f ⟨i, h⟩ else 0, fun i hi ↦ dite_eq_right hi⟩
    left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
      dsimp only; split_ifs with h
      · rfl
      · exact (x.property i h).symm)
    right_inv := fun f ↦ funext fun i ↦ dite_eq_left i.property
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  simpa only [finrank_fintype_fun_eq_card, Fintype.card_coe] using e.finrank_eq

private lemma box_dual [DecidableEq I] (S : Finset I) : dual (box F S) = box F Sᶜ := by
  ext x; rw [mem_dual]; constructor
  · intro h i hi; have hh := h (Pi.single i 1) (by
      intro j hj; apply Pi.single_eq_of_ne; exact fun h ↦ hj (h ▸ by simpa using hi))
    simpa using hh
  · intro h y hy; apply sum_eq_zero; intro i _
    by_cases hi : i ∈ S
    · rw [show x i = 0 from h i (by simpa using hi), zero_mul]
    · rw [hy i hi, mul_zero]

private lemma dual_sup (A B : LinearCode F I) : dual (A ⊔ B) = dual A ⊓ dual B := by
  ext x; constructor
  · intro h; exact ⟨dotForm.orthogonal_le le_sup_left h, dotForm.orthogonal_le le_sup_right h⟩
  · rintro ⟨ha, hb⟩; apply mem_dual.mpr; intro c hc
    obtain ⟨a, ha', b, hb', rfl⟩ := Submodule.mem_sup.mp hc
    rw [dotProduct_add, mem_dual.mp ha _ ha', mem_dual.mp hb _ hb', add_zero]

/-- **Complementary shortenings at a fixed coordinate split.**
Over any field on $n$ finite coordinates, the dimension supported by $S$ in $C$ plus $n$
equals $\dim C+|S|$ plus the dimension supported by its complement in $C^\perp$. This is
a fixed-set equality, before taking either a maximum or a minimum over coordinate sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
the source concerns ordinary weight and projections. This complementary dimension identity is
established here for the dot-product dual. -/
theorem complementary [DecidableEq I] (C : LinearCode F I) (S : Finset I) :
    finrank F ↥(C ⊓ box F S) + Fintype.card I =
      finrank F C + S.card + finrank F ↥(dual C ⊓ box F Sᶜ) := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq C (box F S)
  have b := finrank_add_finrank_dual (C ⊔ box F S); rw [dual_sup, box_dual] at b
  rw [box_dim] at a; omega

/-- **Maximum shortened dimension at a prescribed size.**
For a field and a finite set of $n$ coordinates, maximize the dimension supported by an
$s$-element coordinate set. Only $0\le s\le n$ is used for the hierarchy; an empty family
has supremum zero in the natural numbers. The field itself need not be finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this maximum over support subspaces is introduced for the derived hierarchy. -/
noncomputable def profile (C : LinearCode F I) (s : ℕ) := (univ.powersetCard s).sup
  (fun S : Finset I ↦ finrank F ↥(C ⊓ box F S))

private lemma below (C : LinearCode F I) (S : Finset I) :
    finrank F ↥(C ⊓ box F S) ≤ profile C S.card := by
  unfold profile
  exact le_sup (f := fun T ↦ finrank F ↥(C ⊓ box F T)) (mem_powersetCard_univ.mpr rfl)
private lemma attained (C : LinearCode F I) {s : ℕ} (hs : s ≤ Fintype.card I) :
    ∃ S : Finset I, S.card = s ∧ finrank F ↥(C ⊓ box F S) = profile C s := by
  obtain ⟨S, h, e⟩ := exists_mem_eq_sup (univ.powersetCard s)
    (powersetCard_nonempty.mpr (by simpa using hs))
    (fun S : Finset I ↦ finrank F ↥(C ⊓ box F S)); exact ⟨S, mem_powersetCard_univ.mp h, e.symm⟩
private lemma mono (C : LinearCode F I) {s t : ℕ} (h : s ≤ t) (ht : t ≤ Fintype.card I) :
    profile C s ≤ profile C t := by
  obtain ⟨S, rfl, e⟩ := attained C (h.trans ht)
  obtain ⟨T, sub, rfl⟩ := exists_superset_card_eq h ht
  rw [← e]; apply le_trans _ (below C T); apply Submodule.finrank_mono; apply inf_le_inf_left
  exact fun x hx i hi ↦ hx i (fun h ↦ hi (sub h))

/-- **Exact reflection of the two maximal dimensions.**
For a code in $F^I$, with $n=|I|$ and $0\le s\le n$, the two maxima are attained on
complementary masks: $h_C(s)+n=\dim C+s+h_{C^\perp}(n-s)$. No nested choice of maximizers
at different sizes is required. The equality works for infinite fields as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
the relationship between the two maximal dimensions is a local result. -/
theorem reflect (C : LinearCode F I) (s : ℕ) (hs : s ≤ Fintype.card I) :
    profile C s + Fintype.card I = finrank F C + s + profile (dual C) (Fintype.card I - s) := by
  classical
  obtain ⟨S, card, p⟩ := attained C hs
  obtain ⟨T, card', q⟩ := attained (dual C) (Nat.sub_le (Fintype.card I) s)
  have a := complementary C S; have b := complementary C Tᶜ
  have a' := below (dual C) Sᶜ; have b' := below C Tᶜ
  rw [compl_compl] at b; simp only [card_compl, card, card'] at a a' b b'
  rw [show Fintype.card I - (Fintype.card I - s) = s by omega] at b b'
  omega

/-- **Complementation matches all maximizing coordinate sets.**
On a finite coordinate type over any field, a mask of a given size maximizes the dimension
of the shortening precisely when its complement maximizes it for the dual code at the
complementary size. This includes ties, not just one chosen maximizer at each size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3), p. 161; this optimizer correspondence is derived here for the higher support profiles. -/
theorem maximizers [DecidableEq I] (C : LinearCode F I) (S : Finset I) :
    finrank F ↥(C ⊓ box F S) = profile C S.card ↔
      finrank F ↥(dual C ⊓ box F Sᶜ) = profile (dual C) Sᶜ.card := by
  have a := complementary C S; have b := reflect C S.card (card_le_univ S); rw [card_compl]; omega

/-- **Endpoint ranks and unit steps.**
For a linear code over a field on a finite coordinate set, the profile starts at zero and
ends at the code dimension. With each additional coordinate both the primal and the
reflected dual can only grow in their respective forward orders, and their increments
are complementary. In particular the primal profile never skips an integer rank.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
this staircase property follows here from shortening duality, not from systematic encoding alone.
-/
theorem staircase (C : LinearCode F I) :
    profile C 0 = 0 ∧ profile C (Fintype.card I) = finrank F C ∧
    ∀ s < Fintype.card I,
      profile C s ≤ profile C (s + 1) ∧ profile C (s + 1) ≤ profile C s + 1 := by
  have zero (D : LinearCode F I) : profile D 0 = 0 := by
    obtain ⟨S, h, e⟩ := attained D (Nat.zero_le _); rw [← e]; apply Nat.eq_zero_of_le_zero
    exact (Submodule.finrank_mono (inf_le_right : D ⊓ box F S ≤ _)).trans_eq ((box_dim S).trans h)
  refine ⟨zero C, ?_, ?_⟩
  · simpa [zero] using reflect C (Fintype.card I) le_rfl
  · intro s hs; have a := reflect C s hs.le; have b := reflect C (s + 1) hs
    have h := mono (dual C)
      (show Fintype.card I - (s + 1) ≤ Fintype.card I - s by omega) (Nat.sub_le ..)
    exact ⟨mono C (by omega) hs, by omega⟩

/-- **Support of a whole subcode.**
For a subspace $D$ of words on finite $I$ over a field, take the union of the supports
of its words: membership means that at least one word is nonzero there. This is not the
weight of an arbitrary generator, nor a requirement that one word use the entire set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2), p. 160;
the exercise uses the support of one word. This is the subcode-level extension used here. -/
noncomputable def support (D : LinearCode F I) : Finset I := by
  classical exact univ.filter fun i ↦ ∃ x ∈ D, x i ≠ 0
private lemma fits (D : LinearCode F I) (S : Finset I) : support D ⊆ S ↔ D ≤ box F S := by
  classical
  constructor
  · intro h x hx i hi; by_contra ne; exact hi (h (mem_filter.mpr ⟨mem_univ _, x, hx, ne⟩))
  · intro h i hi; obtain ⟨x, hx, ne⟩ := (mem_filter.mp hi).2
    by_contra out; exact ne (h hx i out)

/-- **Indexed generalized Hamming weight.**
For a code of dimension $k$ on $n$ finite coordinates over any field, the index $r$ runs
from zero through $k-1$. The returned value is the usual weight $d_{r+1}$: the first size
at which more than $r$ dimensions fit. The zero-dimensional code has no legal indices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(3), pp. 160–161;
the source asks about ordinary minimum weight and projections. Higher absolute weights and their
indexing are defined here. -/
noncomputable def weight (C : LinearCode F I) (r : Fin (finrank F C)) := Nat.find
  (show ∃ s, s ≤ Fintype.card I ∧ r.val < profile C s from
    ⟨_, le_rfl, (staircase C).2.1.symm ▸ r.isLt⟩)

private lemma crossing (C : LinearCode F I) (r : Fin (finrank F C)) :
    let d := weight C r; 0 < d ∧ d ≤ Fintype.card I ∧ profile C (d - 1) = r.val ∧
      profile C d = r.val + 1 ∧ ∀ s ≤ Fintype.card I, d ≤ s ↔ r.val < profile C s := by
  intro d
  have h : d ≤ Fintype.card I ∧ r.val < profile C d :=
    Nat.find_spec (p := fun s ↦ s ≤ Fintype.card I ∧ r.val < profile C s) _
  have iff (s : ℕ) (hs : s ≤ Fintype.card I) : d ≤ s ↔ r.val < profile C s :=
    ⟨fun hd ↦ h.2.trans_le (mono C hd hs),
      fun hp ↦ Nat.find_min' (p := fun s ↦ s ≤ Fintype.card I ∧ r.val < profile C s) _ ⟨hs, hp⟩⟩
  have pos : 0 < d := by
    by_contra! z; have := (iff 0 (Nat.zero_le _)).mp z; rw [(staircase C).1] at this; omega
  have prev := iff (d - 1) (by omega); have step := ((staircase C).2.2 (d - 1) (by omega)).2
  rw [Nat.sub_add_cancel pos] at step; exact ⟨pos, h.1, by omega, by omega, iff⟩

/-- **Exact minimum over supports of subcodes of the specified dimension.**
For finite $I$, an arbitrary field and valid index $r<\dim C$, a subcode of dimension
$r+1$ attains the indexed weight. No subcode of that dimension has smaller support. The
maximizing mask at the first crossing supports exactly that dimension, not just at least
that many independent words. The minimum is an absolute coordinate count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2), p. 160;
the rank-one motivation is ordinary minimum weight. Attainment and minimality for all subcode
ranks are derived here. -/
theorem minimum_support (C : LinearCode F I) (r : Fin (finrank F C)) :
    (∃ D ≤ C, finrank F D = r.val + 1 ∧ (support D).card = weight C r) ∧
      ∀ D ≤ C, finrank F D = r.val + 1 → weight C r ≤ (support D).card := by
  obtain ⟨_, hn, _, rank, iff⟩ := crossing C r
  have lower (D : LinearCode F I) (sub : D ≤ C) (hd : finrank F D = r.val + 1) :
      weight C r ≤ (support D).card := by
    apply (iff _ (card_le_univ _)).mpr
    have le := Submodule.finrank_mono (le_inf sub ((fits D _).mp Subset.rfl))
    have hh := le.trans (below C _); rw [hd] at hh; exact hh
  obtain ⟨S, hs, dim⟩ := attained C hn; let D := C ⊓ box F S
  have d : finrank F D = r.val + 1 := dim.trans rank
  refine ⟨⟨D, inf_le_left, d, le_antisymm ?_ (lower D inf_le_left d)⟩, lower⟩
  exact (card_le_card ((fits D S).mpr inf_le_right)).trans_eq hs

/-- **Set of the code's generalized weights.**
Over any field on a finite coordinate set, collect the absolute minima for all nonzero
subcode dimensions. The zero subcode and a fictitious weight zero are not included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2), p. 160; this finite set extends the ordinary support question to all ranks. -/
noncomputable def weights (C : LinearCode F I) : Finset ℕ := univ.image (weight C)

/-- **The weights are precisely the unit jumps.**
For a linear code over a field on $n$ finite coordinates, the weight set has exactly
$\dim C$ elements. A natural number $s$ belongs to it exactly when $1\le s\le n$ and the
maximum shortened dimension increases between $s-1$ and $s$. Thus each subcode rank has
a distinct weight, including at the full-space and zero-code boundaries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
the unit-jump characterization and cardinality are established here rather than attributed to the
exercises. -/
theorem jumps (C : LinearCode F I) : (weights C).card = finrank F C ∧ ∀ s,
    s ∈ weights C ↔ 0 < s ∧ s ≤ Fintype.card I ∧ profile C (s - 1) < profile C s := by
  have inj : Function.Injective (weight C) := by
    intro i j h; apply Fin.ext; have e := (crossing C i).2.2.2.1
    rw [h, (crossing C j).2.2.2.1] at e; omega
  refine ⟨by simp [weights, card_image_of_injective _ inj], fun s ↦ ?_⟩
  constructor
  · intro h; obtain ⟨r, _, rfl⟩ := mem_image.mp h
    obtain ⟨pos, hn, prev, cur, _⟩ := crossing C r; exact ⟨pos, hn, by omega⟩
  · rintro ⟨pos, hn, up⟩
    have le := (mono C hn le_rfl).trans_eq (staircase C).2.1
    let r : Fin (finrank F C) := ⟨profile C (s - 1), up.trans_le le⟩
    have cur := ((crossing C r).2.2.2.2 s hn).mpr up
    have prev := (crossing C r).2.2.2.2 (s - 1) (by omega)
    refine mem_image.mpr ⟨r, mem_univ _, ?_⟩
    change weight C r ≤ s - 1 ↔ profile C (s - 1) < profile C (s - 1) at prev; omega

/-- **Primal weights and reflected dual weights partition all positions.**
Let $C$ be a linear code on $n$ finite coordinates over any field, with the dot-product
dual. Reflect every dual weight $d$ to $n+1-d$. The resulting set is disjoint from the
primal weights and their union is the entire integer interval $[1,n]$, empty if $n=0$.
The claim is about weight sets, not a pairing of primal and dual subcodes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161;
the exercises motivate ordinary support and coordinate projections. The reflected dual hierarchy
is proved here and is not asserted in the source. -/
theorem partition (C : LinearCode F I) : let n := Fintype.card I
    let R := (weights (dual C)).image (fun d ↦ n + 1 - d)
    Disjoint (weights C) R ∧ weights C ∪ R = Icc 1 n := by
  intro n R
  have refl (s : ℕ) (pos : 0 < s) (hn : s ≤ n) : s ∈ weights C ↔ n + 1 - s ∉ weights (dual C) := by
    have h₁ := reflect C s hn; have h₂ := reflect C (s - 1) (by omega)
    have mono₁ := mono C (show s - 1 ≤ s by omega) hn
    have mono₂ := mono (dual C) (show n - s ≤ n + 1 - s by omega) (by omega)
    change profile C s + n = _ + s + profile (dual C) (n - s) at h₁
    change profile C (s - 1) + n = _ + (s - 1) + profile (dual C) (n - (s - 1)) at h₂
    simp only [(jumps C).2, (jumps (dual C)).2]
    rw [show n + 1 - s - 1 = n - s by omega]; rw [show n - (s - 1) = n + 1 - s by omega] at h₂
    change _ ∧ s ≤ n ∧ _ ↔ ¬(_ ∧ n + 1 - s ≤ n ∧ _); omega
  have image (s : ℕ) : s ∈ R ↔ 0 < s ∧ s ≤ n ∧ n + 1 - s ∈ weights (dual C) := by
    constructor
    · rintro h; obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      obtain ⟨pos, le, _⟩ := ((jumps (dual C)).2 d).mp hd; change d ≤ n at le
      exact ⟨by omega, by omega, by rwa [show n + 1 - (n + 1 - d) = d by omega]⟩
    · rintro ⟨pos, hn, h⟩; exact mem_image.mpr ⟨_, h, by omega⟩
  constructor
  · exact disjoint_left.mpr fun _ hs hr ↦ by
      obtain ⟨p, h, e⟩ := (image _).mp hr; exact (refl _ p h).mp hs e
  · ext s; rw [mem_union, mem_Icc, image]; by_cases h : 0 < s ∧ s ≤ n
    · rw [refl s h.1 h.2]; tauto
    · rw [(jumps C).2]; change (0 < s ∧ s ≤ n ∧ _) ∨ (0 < s ∧ s ≤ n ∧ _) ↔ 1 ≤ s ∧ s ≤ n; tauto

/-- **Strict ordering and agreement with the ordinary minimum distance.**
Over a field on finite coordinates, larger subcode ranks have strictly larger weights. If
$\dim C>0$, the weight of the first rank is the library's absolute minimum Hamming distance.
The tag of positive dimension matters: the zero code has no first rank. Decidable equality
of field elements is used only to state the library distance and Hamming norm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2), p. 160;
the exercise asks for equality with ordinary minimum weight using a fraction of coordinates. This
identifies the first absolute support size with unnormalized distance and proves strictness for
higher ranks here. -/
theorem ordered (C : LinearCode F I) [DecidableEq F] : StrictMono (weight C) ∧
    ∀ h : 0 < finrank F C, C.minDist = weight C ⟨0, h⟩ := by
  classical
  constructor
  · intro i j hij; by_contra! h
    have e := mono C h (crossing C i).2.1
    rw [(crossing C i).2.2.2.1, (crossing C j).2.2.2.1] at e
    exact (Nat.not_le_of_lt hij) (by omega)
  · intro h; let r : Fin (finrank F C) := ⟨0, h⟩
    obtain ⟨⟨D, sub, dim, d⟩, lower⟩ := minimum_support C r
    change finrank F D = 1 at dim
    rw [minDist_eq_minWeight]; apply le_antisymm
    · obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show D ≠ ⊥ by rintro rfl; simp at dim)
      apply (minWeight_le (sub hv) ne).trans; apply ENat.natCast_le_natCast.mpr
      rw [← d]
      exact card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ _, v, hv, (mem_filter.mp hi).2⟩
    · apply le_minWeight_iff.mpr; intro v hv ne; apply ENat.natCast_le_natCast.mpr
      apply (lower (F ∙ v) ((Submodule.span_singleton_le_iff_mem ..).mpr hv)
        (finrank_span_singleton ne)).trans
      apply card_le_card; intro i hi; obtain ⟨w, hw, nz⟩ := (mem_filter.mp hi).2
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact mem_filter.mpr ⟨mem_univ _, fun z ↦ nz (by simp [Pi.smul_apply, z])⟩

end Cslib.CodingTheory.LinearCode.SupportJumps
