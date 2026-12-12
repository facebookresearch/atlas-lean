/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.TypeTree
public import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Constructible prime models in $\omega$-stable theories

If `T` is $\omega$-stable, $M \models T$ and $A \subseteq M$, then a maximal *construction* over `A`
(a well-ordered sequence of elements, each realizing an isolated type over `A` and the earlier
elements) is the universe of an elementary substructure of `M`, by the Tarski–Vaught test and the
density of isolated types; this substructure is prime over `A`, and each of its finite tuples
realizes an isolated type over `A`.

## Main definitions

* `FirstOrder.Language.IsConstruction`: constructions over a set (Ramsey, proof of Theorem 3.5).

## Main results

* `FirstOrder.Language.isIsolated_tpOver_comp`: isolation passes to sub-tuples (Ramsey, Lemma 2.7).
* `FirstOrder.Language.isIsolated_tpOver_of_insert`: transitivity of isolation, the one-element
  form of Ramsey, Lemma 2.8.
* `FirstOrder.Language.IsConstruction.exists_isElementaryRel`,
  `FirstOrder.Language.IsConstruction.isIsolated_tpOver`: constructions indexed by well-orders give
  prime extensions and atomic sets.
* `FirstOrder.Language.exists_isConstruction_maximal`: maximal constructions exist.
* `FirstOrder.Language.Theory.OmegaStable.exists_elementarySubstructure_isPrimeOver`,
  `FirstOrder.Language.Theory.OmegaStable.exists_isPrimeOver`: constructible prime models over
  arbitrary sets (Ramsey, Theorem 3.5, stated there for a complete theory in a countable
  language).
* `FirstOrder.Language.Theory.OmegaStable.exists_prime_model`: prime models of complete
  $\omega$-stable theories.
* `FirstOrder.Language.Theory.OmegaStable.exists_isPrimeOver_insert_range`: prime models over
  $M \cup \{c\}$ inside an elementary extension of `M` (Ramsey, proof of Lemma 4.11).

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Lemmas 2.7–2.8,
  Thm. 3.5.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217 (2002), Ch. 4
  and 6.
-/

@[expose] public section

universe u v w w'

open Cardinal Set

namespace FirstOrder

namespace Language

/-! ### Isolated types -/

section Isolated

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {α : Type*}

/-- Tuples with the same type over `A` satisfy the same formulas with parameters from `A`, for
parameter tuples indexed by any finite type. -/
theorem realize_iff_of_tpOver_eq {v w : α → M} (h : L.tpOver A v = L.tpOver A w)
    {γ : Type*} [Finite γ] (ψ : L.Formula (α ⊕ γ)) {c : γ → M} (hc : ∀ j, c j ∈ A) :
    ψ.Realize (Sum.elim v c) ↔ ψ.Realize (Sum.elim w c) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin γ
  have := (tpOver_eq_tpOver_iff.1 h) k (ψ.relabel (Sum.map id e))
    (fun i => ⟨c (e.symm i), hc _⟩)
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this
  have hc' : ((Subtype.val ∘ fun i => (⟨c (e.symm i), hc _⟩ : A)) ∘ ⇑e) = c :=
    funext fun j => by simp
  rwa [hc'] at this

/-- Isolation passes to sub-tuples, possibly with repetitions (generalizing Ramsey, Lemma 2.7). -/
theorem isIsolated_tpOver_comp {β : Type*} [Finite α] [Finite β] {v : α → M}
    (hv : (L.tpOver A v).IsIsolated) (σ : β → α) : (L.tpOver A (v ∘ σ)).IsIsolated := by
  obtain ⟨n, φ, a, hφv, hiso⟩ := (isIsolated_tpOver_iff v).1 hv
  let ψ : L.Formula (β ⊕ Fin n) := Formula.iExs α
    ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) ⊓
      Formula.iInf (fun j : β =>
        (Term.var (Sum.inl (Sum.inl j))).equal (Term.var (Sum.inr (σ j)))))
  have hψ : ∀ y : β → M, ψ.Realize (Sum.elim y (Subtype.val ∘ a)) ↔
      ∃ x : α → M, φ.Realize (Sum.elim x (Subtype.val ∘ a)) ∧ y = x ∘ σ := by
    intro y
    simp only [ψ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_iInf, Formula.realize_equal, Term.realize_var]
    refine exists_congr fun x => and_congr ?_ ?_
    · congr! 1
      ext (i | i) <;> rfl
    · simp [funext_iff]
  refine (isIsolated_tpOver_iff _).2 ⟨n, ψ, a, (hψ _).2 ⟨v, hφv, rfl⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (hψ y).1 hy
  have htp := hiso x hx
  rw [tpOver_eq_tpOver_iff]
  intro k χ b
  have := realize_iff_of_tpOver_eq htp (χ.relabel (Sum.map σ id)) (c := Subtype.val ∘ b)
    fun j => (b j).2
  simpa only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] using this

/-- Tuples from `A` realize isolated types over `A`. -/
theorem isIsolated_tpOver_of_mem [Finite α] {v : α → M} (hv : ∀ i, v i ∈ A) :
    (L.tpOver A v).IsIsolated := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let ψ : L.Formula (α ⊕ Fin n) := Formula.iInf (fun i : α =>
    (Term.var (Sum.inl i)).equal (Term.var (Sum.inr (e i))))
  have hψ : ∀ y : α → M, ψ.Realize (Sum.elim y (Subtype.val ∘ fun j => ⟨v (e.symm j), hv _⟩)) ↔
      y = v := by
    intro y
    simp [ψ, Formula.realize_iInf, Formula.realize_equal, funext_iff]
  exact (isIsolated_tpOver_iff _).2 ⟨n, ψ, fun j => ⟨v (e.symm j), hv _⟩, (hψ v).2 rfl,
    fun y hy => by rw [(hψ y).1 hy]⟩

/-- The type of a finite tuple is isolated as soon as that of some tuple indexed by `Fin n`
enumerating it is. -/
theorem isIsolated_tpOver_of_equiv [Finite α] {n : ℕ} (e : α ≃ Fin n) {v : α → M}
    (h : (L.tpOver A (v ∘ e.symm)).IsIsolated) : (L.tpOver A v).IsIsolated := by
  have := isIsolated_tpOver_comp h e
  simpa [Function.comp_assoc] using this

/-- The core of the one-element form of Ramsey, Lemma 2.8: let `A ⊆ P`, let `q` be a tuple
from `P` whose type over `A` is isolated, and let `φ(x, q ∘ ι)` isolate the type of `m` over `P`.
Then the type of `(m, q)` over `A` is isolated, by `φ(x, ȳ ∘ ι) ∧ θ(ȳ)` where `θ` isolates the type
of `q` over `A`. -/
private theorem isIsolated_tpOver_sumElim {P : Set M} (hAP : A ⊆ P) {β : Type*} [Finite β]
    {q : β → M} (hq : ∀ j, q j ∈ P) (hqA : (L.tpOver A q).IsIsolated) {m : M} {k : ℕ}
    {φ : L.Formula (Unit ⊕ Fin k)} {ι : Fin k → β}
    (hφ : φ.Realize (Sum.elim (fun _ => m) (q ∘ ι)))
    (hiso : ∀ x : Unit → M, φ.Realize (Sum.elim x (q ∘ ι)) →
      L.tpOver P x = L.tpOver P (fun _ => m)) :
    (L.tpOver A (Sum.elim (fun _ : Unit => m) q)).IsIsolated := by
  obtain ⟨n, θ, a, hθq, hθiso⟩ := (isIsolated_tpOver_iff q).1 hqA
  let Φ : L.Formula ((Unit ⊕ β) ⊕ Fin n) :=
    φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr ∘ ι)) ⊓
      θ.relabel (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)
  have hΦ : ∀ (x : Unit → M) (q' : β → M), Φ.Realize (Sum.elim (Sum.elim x q') (Subtype.val ∘ a)) ↔
      φ.Realize (Sum.elim x (q' ∘ ι)) ∧ θ.Realize (Sum.elim q' (Subtype.val ∘ a)) := by
    intro x q'
    simp only [Φ, Formula.realize_inf, Formula.realize_relabel]
    congr! 2 <;> ext (_ | _) <;> rfl
  -- formulas true of `(m, q)` over `A` are true of any `(x, q')` with `φ(x, q' ∘ ι)` and
  -- `tp(q'/A) = tp(q/A)`
  have key : ∀ (x : Unit → M) (q' : β → M), φ.Realize (Sum.elim x (q' ∘ ι)) →
      L.tpOver A q' = L.tpOver A q → ∀ (l : ℕ) (χ : L.Formula ((Unit ⊕ β) ⊕ Fin l)) (b : Fin l → A),
      χ.Realize (Sum.elim (Sum.elim (fun _ => m) q) (Subtype.val ∘ b)) →
        χ.Realize (Sum.elim (Sum.elim x q') (Subtype.val ∘ b)) := by
    intro x q' hx hq' l χ b hχ
    let Ξ : L.Formula (β ⊕ Fin l) := Formula.iAlls Unit
      ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ ι))).imp
        (χ.relabel (Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr))))
    have hΞ : ∀ q'' : β → M, Ξ.Realize (Sum.elim q'' (Subtype.val ∘ b)) ↔
        ∀ y : Unit → M, φ.Realize (Sum.elim y (q'' ∘ ι)) →
          χ.Realize (Sum.elim (Sum.elim y q'') (Subtype.val ∘ b)) := by
      intro q''
      simp only [Ξ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel]
      refine forall_congr' fun y => imp_congr (Iff.of_eq (congrArg _ ?_))
        (Iff.of_eq (congrArg _ ?_)) <;> ext ((_ | _) | _) <;> rfl
    have hΞq : Ξ.Realize (Sum.elim q (Subtype.val ∘ b)) := by
      refine (hΞ q).2 fun y hy => ?_
      have htp := hiso y hy
      have := (realize_iff_of_tpOver_eq htp (χ.relabel (Equiv.sumAssoc _ _ _))
        (c := Sum.elim q (Subtype.val ∘ b)) (Sum.forall.2 ⟨hq, fun j => hAP (b j).2⟩)).2
        (by
          rw [Formula.realize_relabel]
          convert hχ using 2
          ext ((_ | _) | _) <;> rfl)
      rw [Formula.realize_relabel] at this
      convert this using 2
      ext ((_ | _) | _) <;> rfl
    have hΞq' := (realize_iff_of_tpOver_eq hq' Ξ (c := Subtype.val ∘ b) fun j => (b j).2).2 hΞq
    exact (hΞ q').1 hΞq' x hx
  refine (isIsolated_tpOver_iff _).2 ⟨n, Φ, a, (hΦ _ _).2 ⟨hφ, hθq⟩, fun z hz => ?_⟩
  have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (_ | _) <;> rfl
  rw [hz'] at hz ⊢
  obtain ⟨hx, hθ⟩ := (hΦ _ _).1 hz
  have hq' := hθiso _ hθ
  rw [tpOver_eq_tpOver_iff]
  intro l χ b
  refine ⟨fun h => ?_, key _ _ hx hq' l χ b⟩
  by_contra h'
  exact (Formula.realize_not.1 (key _ _ hx hq' l χ.not b (Formula.realize_not.2 h'))) h

/-- **Transitivity of isolation**, the one-element form of Ramsey, Lemma 2.8 (the conclusion for
tuples follows the proof of Lemma 2.8 together with Lemma 2.7): if $A \subseteq P$, every finite
tuple from `P` realizes an isolated type over `A`, and `m` realizes an isolated type over `P`, then
every finite tuple from $P \cup \{m\}$ realizes an isolated type over `A`. -/
theorem isIsolated_tpOver_of_insert {P : Set M} (hAP : A ⊆ P)
    (hP : ∀ (n : ℕ) (d : Fin n → M), (∀ i, d i ∈ P) → (L.tpOver A d).IsIsolated) {m : M}
    (hm : (L.tpOver P (fun _ : Unit => m)).IsIsolated) [Finite α] {d : α → M}
    (hd : ∀ i, d i ∈ insert m P) : (L.tpOver A d).IsIsolated := by
  classical
  have hP' : ∀ {β : Type _} [Finite β] (q : β → M), (∀ j, q j ∈ P) →
      (L.tpOver A q).IsIsolated := by
    intro β _ q hq
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
    exact isIsolated_tpOver_of_equiv e (hP n _ fun i => hq _)
  obtain ⟨k, φ, b, hφ, hiso⟩ := (isIsolated_tpOver_iff _).1 hm
  let γ := {i : α // d i ∈ P}
  let q : Fin k ⊕ γ → M := Sum.elim (Subtype.val ∘ b) (fun i => d i.1)
  have hq : ∀ j, q j ∈ P := Sum.forall.2 ⟨fun j => (b j).2, fun i => i.2⟩
  have h := isIsolated_tpOver_sumElim hAP hq (hP' q hq) (ι := Sum.inl) hφ hiso
  let σ : α → Unit ⊕ (Fin k ⊕ γ) := fun i => if h : d i ∈ P then Sum.inr (Sum.inr ⟨i, h⟩)
    else Sum.inl ()
  have hσ : Sum.elim (fun _ : Unit => m) q ∘ σ = d := by
    ext i
    by_cases hi : d i ∈ P
    · simp [σ, hi, q]
    · have hσi : σ i = Sum.inl () := dite_eq_right_iff.2 fun h' => (hi h').elim
      simp [hσi, ((hd i).resolve_right hi).symm]
  have := isIsolated_tpOver_comp h σ
  rwa [hσ] at this

end Isolated

/-! ### Constructions -/

section Construction

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type*}

/-- A finite tuple from `A ∪ c '' S` lies in `A ∪ c '' F` for a finite `F ⊆ S`. -/
private theorem exists_finset_of_mem_union_image [Finite α] {ι : Type*} {c : ι → M} {S : Set ι}
    {d : α → M} (hd : ∀ k, d k ∈ A ∪ c '' S) : ∃ F : Finset ι, ↑F ⊆ S ∧ ∀ k, d k ∈ A ∪ c '' F := by
  classical
  have : ∀ k, ∃ j : Option ι, (j = none → d k ∈ A) ∧ ∀ j' ∈ j, j' ∈ S ∧ c j' = d k := by
    intro k
    rcases hd k with h | ⟨j, hj, hjk⟩
    · exact ⟨none, fun _ => h, by simp⟩
    · exact ⟨some j, by simp, by simp [hj, hjk]⟩
  choose g hg using this
  have := Fintype.ofFinite α
  refine ⟨Finset.univ.biUnion fun k => (g k).toFinset, ?_, fun k => ?_⟩
  · intro j hj
    simp only [Finset.coe_biUnion, Finset.coe_univ, mem_univ, iUnion_true, mem_iUnion,
      Finset.mem_coe, Option.mem_toFinset] at hj
    obtain ⟨k, hk⟩ := hj
    exact ((hg k).2 j hk).1
  · cases h : g k with
    | none => exact Or.inl ((hg k).1 h)
    | some j =>
      exact Or.inr ⟨j, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, by simp [h]⟩,
        ((hg k).2 j (by simp [h])).2⟩

variable [Nonempty M]

variable (L) in
/-- A *construction* over `A`: a sequence `c` in `M`, indexed by a linear order, each term of which
realizes an isolated type over `A` together with the earlier terms (Ramsey, proof of
Theorem 3.5, where the sequence is indexed by ordinals). The constructions used below are indexed
by well-orders. -/
def IsConstruction (A : Set M) {ι : Type*} [LinearOrder ι] (c : ι → M) : Prop :=
  ∀ i, (L.tpOver (A ∪ c '' Iio i) (fun _ : Unit => c i)).IsIsolated

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {c : ι → M}

/-- Along a construction over `A` indexed by a well-order, every finite tuple from
$A \cup \operatorname{range} c$ realizes an isolated type over `A` (Ramsey, Lemma 2.8 and the end
of the proof of Theorem 3.5). -/
theorem IsConstruction.isIsolated_tpOver (hc : L.IsConstruction A c) [Finite α] {d : α → M}
    (hd : ∀ k, d k ∈ A ∪ range c) : (L.tpOver A d).IsIsolated := by
  classical
  -- tuples from `A ∪ c '' F` for a finite `F` covered by the claim at its maximum
  have reduce : ∀ (S : Set ι), (∀ i ∈ S, ∀ (n : ℕ) (d : Fin n → M),
      (∀ k, d k ∈ A ∪ c '' Iic i) → (L.tpOver A d).IsIsolated) →
      ∀ (n : ℕ) (d : Fin n → M), (∀ k, d k ∈ A ∪ c '' S) → (L.tpOver A d).IsIsolated := by
    intro S hS n d hd
    obtain ⟨F, hFS, hdF⟩ := exists_finset_of_mem_union_image hd
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact isIsolated_tpOver_of_mem fun k => by simpa using hdF k
    · refine hS _ (hFS (F.max'_mem hF)) n d fun k => ?_
      rcases hdF k with h | ⟨j, hj, hjd⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, F.le_max' j hj, hjd⟩
  have claim : ∀ i, ∀ (n : ℕ) (d : Fin n → M), (∀ k, d k ∈ A ∪ c '' Iic i) →
      (L.tpOver A d).IsIsolated := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro n d hd
      refine isIsolated_tpOver_of_insert subset_union_left
        (reduce (Iio i) fun j hj => ih j hj) (hc i) fun k => ?_
      have := hd k
      rwa [← insert_Iio, image_insert_eq, union_insert] at this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine isIsolated_tpOver_of_equiv e (reduce univ (fun i _ => claim i) n _ fun k => ?_)
  simpa using hd (e.symm k)

variable {N : Type w'} [L.Structure N]

/-- Along a construction over `A` indexed by a well-order, an elementary relation with domain `A`
extends to an elementary relation with domain $A \cup \operatorname{range} c$ (Ramsey, proof of
Theorem 3.5). -/
theorem IsConstruction.exists_isElementaryRel (hc : L.IsConstruction A c) {G₀ : Set (M × N)}
    (hG₀ : L.IsElementaryRel G₀) (hdom : Prod.fst '' G₀ = A) :
    ∃ G, G₀ ⊆ G ∧ L.IsElementaryRel G ∧ Prod.fst '' G = A ∪ range c := by
  classical
  let S : Set (Set (M × N)) := {G | G₀ ⊆ G ∧ L.IsElementaryRel G ∧
    ∃ J : Set ι, IsLowerSet J ∧ Prod.fst '' G = A ∪ c '' J}
  have hS₀ : G₀ ∈ S := ⟨subset_rfl, hG₀, ∅, isLowerSet_empty, by simp [hdom]⟩
  obtain ⟨G, -, hGmax⟩ := zorn_subset_nonempty S (fun C hCS hC hCne => by
    have hJ : ∀ G : C, ∃ J : Set ι, IsLowerSet J ∧ Prod.fst '' (G : Set (M × N)) = A ∪ c '' J :=
      fun G => (hCS G.2).2.2
    choose J hJl hJd using hJ
    have : Nonempty C := hCne.to_subtype
    refine ⟨⋃₀ C, ⟨?_, IsElementaryRel.sUnion hC hCne fun G hG => (hCS hG).2.1, ⋃ G, J G,
      isLowerSet_iUnion hJl, ?_⟩, fun G hG => subset_sUnion_of_mem hG⟩
    · obtain ⟨G, hG⟩ := hCne
      exact (hCS hG).1.trans (subset_sUnion_of_mem hG)
    · rw [sUnion_eq_iUnion, image_iUnion, image_iUnion]
      simp_rw [hJd]
      rw [← union_iUnion]) G₀ hS₀
  obtain ⟨hG₀G, hG, J, hJ, hGd⟩ := hGmax.prop
  refine ⟨G, hG₀G, hG, ?_⟩
  have hsub : range c ⊆ Prod.fst '' G := by
    by_contra hnot
    have hex : ∃ i, c i ∉ Prod.fst '' G := by
      simpa [range_subset_iff] using hnot
    obtain ⟨i₀, hi₀, hmin⟩ := WellFounded.has_min wellFounded_lt {i | c i ∉ Prod.fst '' G} hex
    have hi₀J : i₀ ∉ J := fun h => hi₀ (hGd ▸ Or.inr ⟨i₀, h, rfl⟩)
    have hJI : J ⊆ Iio i₀ := fun j hj => by
      by_contra h
      exact hi₀J (hJ (not_lt.1 h) hj)
    have hdom : Prod.fst '' G = A ∪ c '' Iio i₀ := by
      refine Subset.antisymm (hGd ▸ union_subset_union_right _ (image_mono hJI)) ?_
      refine union_subset (hGd ▸ subset_union_left) ?_
      rintro _ ⟨j, hj, rfl⟩
      by_contra h
      exact hmin j h hj
    obtain ⟨b, hb⟩ := hG.exists_insert_of_isIsolated (m := c i₀) (by rw [hdom]; exact hc i₀)
    have hS' : insert (c i₀, b) G ∈ S := by
      refine ⟨hG₀G.trans (subset_insert _ _), hb, Iic i₀, IsLowerSet.Iic i₀, ?_⟩
      rw [image_insert_eq, hdom, ← insert_Iio, image_insert_eq]
      simp [insert_union_distrib, union_insert]
    have := hGmax.2 hS' (subset_insert _ _) (mem_insert _ _)
    exact hi₀ ⟨_, this, rfl⟩
  refine Subset.antisymm (hGd ▸ union_subset_union_right _ (image_subset_range _ _)) ?_
  exact union_subset (hGd ▸ subset_union_left) hsub

end Construction

/-! ### Maximal constructions -/

section MaximalConstruction

variable {L : Language.{u, v}} {M : Type} [L.Structure M] [Nonempty M]

/-- The index type of the transfinite recursion building a maximal construction: a well-order
longer than `M`. -/
private abbrev ConstructionIndex (M : Type) : Type := (Order.succ #M).ord.ToType

variable (L) in
/-- The elements outside `P` realizing an isolated type over `P`. -/
private def candidates (P : Set M) : Set M :=
  {m | m ∉ P ∧ (L.tpOver P (fun _ : Unit => m)).IsIsolated}

variable (L) in
/-- The transfinite recursion building a maximal construction over `A`: at each stage, pick a
candidate over `A` together with the elements picked so far, if there is one. -/
private noncomputable def constructionSeq (A : Set M) : ConstructionIndex M → Option M := by
  classical
  exact wellFounded_lt.fix fun i rec =>
    if h : (candidates L (A ∪ {m | ∃ j, ∃ h : j < i, rec j h = some m})).Nonempty then
      some h.some
    else none

variable (L) in
/-- `A` together with the elements picked before stage `i`. -/
private def constructionPre (A : Set M) (i : ConstructionIndex M) : Set M :=
  A ∪ {m | ∃ j, ∃ _ : j < i, constructionSeq L A j = some m}

private theorem constructionSeq_cases (A : Set M) (i : ConstructionIndex M) :
    (∃ m, constructionSeq L A i = some m ∧ m ∈ candidates L (constructionPre L A i)) ∨
      (constructionSeq L A i = none ∧ candidates L (constructionPre L A i) = ∅) := by
  classical
  have h := wellFounded_lt.fix_eq (C := fun _ => Option M) (fun i rec =>
    if h : (candidates L (A ∪ {m | ∃ j, ∃ h : j < i, rec j h = some m})).Nonempty then
      some h.some
    else none) i
  rw [show constructionSeq L A i = _ from h]
  change (∃ m, _ = some m ∧ m ∈ candidates L (constructionPre L A i)) ∨
    (_ = none ∧ candidates L (constructionPre L A i) = ∅)
  split_ifs with h'
  · exact Or.inl ⟨_, rfl, h'.some_mem⟩
  · exact Or.inr ⟨rfl, not_nonempty_iff_eq_empty.1 h'⟩

private theorem mem_candidates_of_constructionSeq_eq_some {A : Set M} {i : ConstructionIndex M}
    {m : M} (h : constructionSeq L A i = some m) : m ∈ candidates L (constructionPre L A i) := by
  rcases constructionSeq_cases (L := L) A i with ⟨m', h', hm'⟩ | ⟨h', -⟩
  · rw [h] at h'
    cases h'
    exact hm'
  · rw [h] at h'
    cases h'

private theorem candidates_eq_empty_of_constructionSeq_eq_none {A : Set M} {i : ConstructionIndex M}
    (h : constructionSeq L A i = none) : candidates L (constructionPre L A i) = ∅ := by
  rcases constructionSeq_cases (L := L) A i with ⟨m', h', -⟩ | ⟨-, h'⟩
  · rw [h] at h'
    cases h'
  · exact h'

/-- The recursion stops: the picked elements are distinct, and there are more stages than
elements of `M`. -/
private theorem exists_constructionSeq_eq_none (A : Set M) :
    ∃ δ, constructionSeq L A δ = none := by
  by_contra hall
  push Not at hall
  have hs : ∀ i, (constructionSeq L A i).isSome := fun i => Option.ne_none_iff_isSome.1 (hall i)
  let h : ConstructionIndex M → M := fun i => (constructionSeq L A i).get (hs i)
  have hinj : Function.Injective h := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have hj := (mem_candidates_of_constructionSeq_eq_some (Option.some_get (hs j)).symm).1
    exact hj (Or.inr ⟨i, hlt, by
      change constructionSeq L A i = some (h j)
      rw [← hij]
      exact (Option.some_get _).symm⟩)
  have := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_ord_toType] at this
  exact (Order.lt_succ (#M)).not_ge this

/-- There is a construction over `A`, indexed by a well-order, that cannot be prolonged: every
element realizing an isolated type over $A \cup \operatorname{range} c$ already lies in
$A \cup \operatorname{range} c$ (Ramsey, proof of Theorem 3.5). -/
theorem exists_isConstruction_maximal (A : Set M) :
    ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (c : ι → M), L.IsConstruction A c ∧
      ∀ m : M, (L.tpOver (A ∪ range c) (fun _ : Unit => m)).IsIsolated → m ∈ A ∪ range c := by
  obtain ⟨δ, hδ, hmin⟩ := WellFounded.has_min wellFounded_lt {i | constructionSeq L A i = none}
    (exists_constructionSeq_eq_none A)
  have hs : ∀ i : Iio δ, (constructionSeq L A i).isSome := fun i =>
    Option.ne_none_iff_isSome.1 fun h => hmin i h i.2
  let c : Iio δ → M := fun i => (constructionSeq L A i).get (hs i)
  have hc : ∀ i : Iio δ, constructionSeq L A i = some (c i) := fun i => (Option.some_get _).symm
  have hval : ∀ (i : Iio δ) (j : ConstructionIndex M) (hj : j < δ) (m : M),
      constructionSeq L A j = some m → c ⟨j, hj⟩ = m := fun i j hj m hjm => by
    have := hc ⟨j, hj⟩
    rw [hjm] at this
    exact (Option.some_injective _ this).symm
  have hPre : ∀ i : Iio δ, A ∪ c '' Iio i = constructionPre L A i := by
    intro i
    congr 1
    ext m
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.1, hj, hc j⟩
    · rintro ⟨j, hj, hjm⟩
      exact ⟨⟨j, hj.trans i.2⟩, hj, hval i j _ m hjm⟩
  have hPreδ : A ∪ range c = constructionPre L A δ := by
    congr 1
    ext m
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.1, j.2, hc j⟩
    · rintro ⟨j, hj, hjm⟩
      exact ⟨⟨j, hj⟩, hval ⟨j, hj⟩ j hj m hjm⟩
  refine ⟨Iio δ, inferInstance, inferInstance, c, fun i => ?_, fun m hm => ?_⟩
  · rw [hPre]
    exact (mem_candidates_of_constructionSeq_eq_some (hc i)).2
  · by_contra h
    rw [hPreδ] at hm h
    have : m ∈ candidates L (constructionPre L A δ) := ⟨h, hm⟩
    rw [candidates_eq_empty_of_constructionSeq_eq_none hδ] at this
    exact this

end MaximalConstruction

/-! ### Prime models -/

section PrimeModel

section

variable {L : Language.{u, v}}

/-- An elementary relation `G` whose domain contains the range of an elementary embedding
`e : P ↪ₑ[L] M` yields an elementary embedding `g : P ↪ₑ[L] N` with $(e(x), g(x)) \in G$ for
every $x \in P$. -/
theorem IsElementaryRel.exists_elementaryEmbedding {M : Type w} [L.Structure M] {N : Type w'}
    [L.Structure N] {G : Set (M × N)} (hG : L.IsElementaryRel G) {P : Type*} [L.Structure P]
    (e : P ↪ₑ[L] M) (h : range e ⊆ Prod.fst '' G) : ∃ g : P ↪ₑ[L] N, ∀ x, (e x, g x) ∈ G := by
  have hx : ∀ x : P, ∃ y : N, (e x, y) ∈ G := fun x => by
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := h ⟨x, rfl⟩
    exact ⟨y, hy⟩
  choose g hg using hx
  refine ⟨⟨g, fun n φ x => ?_⟩, hg⟩
  have := hG.realize_iff φ (fun k => (e (x k), g (x k))) fun k => hg _
  exact this.symm.trans (e.map_formula φ x)

/-- An elementary embedding with range inside an elementary substructure corestricts to it. -/
theorem ElementarySubstructure.exists_elementaryEmbedding_of_range_subset {M : Type w}
    [L.Structure M] {P : Type*} [L.Structure P] (S : L.ElementarySubstructure M) (e : P ↪ₑ[L] M)
    (h : range e ⊆ S) : ∃ e' : P ↪ₑ[L] S, ∀ x, (e' x : M) = e x :=
  ⟨⟨fun x => ⟨e x, h ⟨x, rfl⟩⟩, fun _ φ x =>
    (S.subtype.map_formula φ _).symm.trans (e.map_formula φ x)⟩, fun _ => rfl⟩

end

variable {L : Language.{0, 0}} {M : Type} [L.Structure M]

/-- **Constructible prime models over arbitrary sets** (Ramsey, Theorem 3.5) (the source states it
for a complete theory in a countable language): if `T` is $\omega$-stable, $M \models T$ and
$A \subseteq M$, there is an elementary substructure `S` of `M` containing `A` which is prime over
`A` and every finite tuple of which realizes an isolated type over `A`. -/
theorem Theory.OmegaStable.exists_elementarySubstructure_isPrimeOver [Nonempty M] {T : L.Theory}
    (hT : T.OmegaStable) [M ⊨ T] (A : Set M) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧
      L.IsPrimeOver ((Subtype.val : S → M) ⁻¹' A) ∧
      ∀ (α : Type) [Finite α] (d : α → S), (L.tpOver A (Subtype.val ∘ d)).IsIsolated := by
  obtain ⟨ι, _, _, c, hc, hmax⟩ := exists_isConstruction_maximal (L := L) A
  set C := A ∪ range c with hCdef
  -- `C` meets every nonempty `C`-definable set, by density of isolated types (Tarski–Vaught)
  have hC : L.MeetsDefinable C := by
    rintro D ⟨x, hx⟩ ⟨φ, hφ⟩
    obtain ⟨v, hv, hiso⟩ := hT.exists_realize_isIsolated (A := C) (χ := φ)
      ⟨fun _ => x, by
        have h : (fun _ : Fin 1 => x) ∈ {x : Fin 1 → M | x 0 ∈ D} := hx
        rw [hφ] at h
        exact h⟩
    have hvD : v ∈ {x : Fin 1 → M | x 0 ∈ D} := by rw [hφ]; exact hv
    exact ⟨v 0, hvD, hmax _ (isIsolated_tpOver_comp hiso fun _ => 0)⟩
  let S := hC.toElementarySubstructure
  have hS : (S : Set M) = C := hC.closure_eq_self
  refine ⟨S, hS ▸ subset_union_left, ?_, fun α _ d => hc.isIsolated_tpOver fun k => ?_⟩
  · intro N _ f hf
    let G₀ : Set (M × N) := range fun a : ((Subtype.val : S → M) ⁻¹' A) => (((a : S) : M), f a)
    have hG₀ : L.IsElementaryRel G₀ := by
      intro n φ t ht
      choose a ha using ht
      have e₁ : Prod.fst ∘ t = S.subtype ∘ (Subtype.val ∘ a) := funext fun k => by
        simp only [Function.comp_apply, ← ha k]; rfl
      have e₂ : Prod.snd ∘ t = f ∘ a := funext fun k => by
        simp only [Function.comp_apply, ← ha k]
      rw [e₁, e₂, S.subtype.map_formula]
      exact hf n φ a
    have hdom : Prod.fst '' G₀ = A := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact a.2
      · intro hx
        have hxS : x ∈ (S : Set M) := hS ▸ Or.inl hx
        exact ⟨_, ⟨⟨⟨x, hxS⟩, hx⟩, rfl⟩, rfl⟩
    obtain ⟨G, hG₀G, hG, hGd⟩ := hc.exists_isElementaryRel hG₀ hdom
    obtain ⟨g, hg⟩ := hG.exists_elementaryEmbedding S.subtype (by
      rintro _ ⟨x, rfl⟩
      rw [hGd, ← hCdef, ← hS]
      exact x.2)
    exact ⟨g, fun a => hG.eq_of_mem (hg a) (hG₀G ⟨a, rfl⟩)⟩
  · have := (d k).2
    rw [← hCdef]
    exact hS ▸ this

/-- **Constructible prime models over arbitrary sets, as elementary embeddings** (Ramsey,
Theorem 3.5) (the source states it for a complete theory in a countable language): for
$\omega$-stable `T`, $M \models T$ and $A \subseteq M$ there is `e : M₀ ↪ₑ[L] M` whose range
contains `A`, with `M₀` prime over $e^{-1}(A)$ and every finite tuple of `M₀` realizing (through
`e`) an isolated type over `A`. -/
theorem Theory.OmegaStable.exists_isPrimeOver [Nonempty M] {T : L.Theory} (hT : T.OmegaStable)
    [M ⊨ T] (A : Set M) :
    ∃ (M₀ : Type) (_ : L.Structure M₀) (e : M₀ ↪ₑ[L] M), A ⊆ range e ∧
      L.IsPrimeOver (e ⁻¹' A) ∧
      ∀ (α : Type) [Finite α] (d : α → M₀), (L.tpOver A (e ∘ d)).IsIsolated := by
  obtain ⟨S, hAS, hprime, hiso⟩ := hT.exists_elementarySubstructure_isPrimeOver A
  refine ⟨S, inferInstance, S.subtype, ?_, ?_, fun α _ d => ?_⟩
  · rw [ElementarySubstructure.coe_subtype, Subtype.range_coe]
    exact hAS
  · rw [ElementarySubstructure.coe_subtype]
    exact hprime
  · rw [ElementarySubstructure.coe_subtype]
    exact hiso α d

/-- **Existence of prime models** (Ramsey, Theorem 3.5 with $A = \emptyset$): a complete
$\omega$-stable theory with a model has a prime model, which is prime over $\emptyset$ and
elementarily embeds into every model of the theory. -/
theorem Theory.OmegaStable.exists_prime_model [Nonempty M] {T : L.Theory} (hT : T.OmegaStable)
    (hcomp : T.IsComplete) [M ⊨ T] :
    ∃ (M₀ : Type) (_ : L.Structure M₀) (_ : M₀ ⊨ T) (_ : Nonempty M₀),
      L.IsPrimeOver (∅ : Set M₀) ∧
      ∀ (N : Type) [L.Structure N] [N ⊨ T] [Nonempty N], Nonempty (M₀ ↪ₑ[L] N) := by
  obtain ⟨S, -, hprime, -⟩ := hT.exists_elementarySubstructure_isPrimeOver (∅ : Set M)
  rw [preimage_empty] at hprime
  exact ⟨S, inferInstance, inferInstance, inferInstance, hprime,
    fun N _ _ _ => hprime.nonempty_elementaryEmbedding hcomp N⟩

/-- **Prime models over $M \cup \{c\}$** (Ramsey, proof of Lemma 4.11): if `T` is $\omega$-stable,
$M \models T$, `j : M ↪ₑ[L] M'` and $c \in M'$, there is an elementary substructure `S` of `M'`
containing $j(M)$ and `c`, prime over $j(M) \cup \{c\}$, every finite tuple of which realizes an
isolated type over $j(M) \cup \{c\}$; `j` corestricts to an elementary embedding `M ↪ₑ[L] S`. -/
theorem Theory.OmegaStable.exists_isPrimeOver_insert_range {T : L.Theory} (hT : T.OmegaStable)
    [M ⊨ T] {M' : Type} [L.Structure M'] [Nonempty M'] (j : M ↪ₑ[L] M') (c : M') :
    ∃ S : L.ElementarySubstructure M', ∃ j' : M ↪ₑ[L] S, (∀ x, (j' x : M') = j x) ∧ c ∈ S ∧
      L.IsPrimeOver ((Subtype.val : S → M') ⁻¹' insert c (range j)) ∧
      ∀ (α : Type) [Finite α] (d : α → S),
        (L.tpOver (insert c (range j)) (Subtype.val ∘ d)).IsIsolated := by
  have : M' ⊨ T :=
    (ElementarilyEquivalent.theory_model_iff j.elementarilyEquivalent).1 inferInstance
  obtain ⟨S, hAS, hprime, hiso⟩ := hT.exists_elementarySubstructure_isPrimeOver (insert c (range j))
  obtain ⟨j', hj'⟩ := S.exists_elementaryEmbedding_of_range_subset j
    ((subset_insert _ _).trans hAS)
  exact ⟨S, j', hj', hAS (mem_insert _ _), hprime, hiso⟩

end PrimeModel

end Language

end FirstOrder
