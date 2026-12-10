/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
import MathlibExt.ModelTheory.Morley.ElementaryChain
import MathlibExt.ModelTheory.Morley.PrimeModel
import MathlibExt.ModelTheory.Morley.Stability
import Mathlib.ModelTheory.Skolem

/-!
# Two-cardinal models of `ω`-stable theories

This file proves that an `ω`-stable theory in a countable language with an `(ℵ₁, ℵ₀)`-model has a
`(κ, ℵ₀)`-model for every `κ ≥ ℵ₁`, following N. Ramsey, *Morley's Categoricity Theorem*
(UChicago VIGRE REU 2010), Lemma 4.11 and Theorem 4.12 (compare D. Marker, *Model Theory: An
Introduction* (2002), §6.1).

## Main definitions

* `FirstOrder.Language.ElementaryEmbedding.ReflectsCountableTypes`: an elementary embedding
  `M ↪ₑ[L] N` such that every countable partial type over `M` in one variable realized in `N` is
  realized in `M`.

## Main results

* `FirstOrder.Language.ElementaryEmbedding.ReflectsCountableTypes.defSet_comp_subset_range`: along
  such an embedding, countable definable sets get no new elements.
* `FirstOrder.Language.exists_elementaryEmbedding_realize_typesOver`: complete types over a
  structure are realized in elementary extensions.
* `FirstOrder.Language.Theory.OmegaStable.exists_reflectsCountableTypes` (Ramsey, Lemma 4.11):
  every model of cardinality at least `ℵ₁` of an `ω`-stable theory has a proper elementary
  extension reflecting countable types.
* `FirstOrder.Language.Theory.OmegaStable.exists_reflectsCountableTypes_card_eq`: in a countable
  language, the extension can be taken of the same cardinality (a strengthening of Lemma 4.11).
* `FirstOrder.Language.Theory.OmegaStable.exists_defSet_comp_subset_range`: such an extension adds
  no elements to countable definable sets.
* `FirstOrder.Language.Theory.hasTwoCardinalModel_of_forall_exists_reflectsCountableTypes`: the
  elementary chain argument of Theorem 4.12, from any supply of such extensions.
* `FirstOrder.Language.Theory.OmegaStable.hasTwoCardinalModel_of_aleph_one` (Ramsey,
  Theorem 4.12): an `ω`-stable theory in a countable language with an `(ℵ₁, ℵ₀)`-model has a
  `(κ, ℵ₀)`-model for every `κ ≥ ℵ₁`.

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Lemma 4.11, Thm. 4.12.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics 217 (2002), §6.1.
-/

@[expose] public section

open Cardinal Set

namespace FirstOrder

namespace Language

section ReflectsCountableTypes

universe u v w w' w''

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : Type w'} [L.Structure N]

/-- An elementary embedding `j : M ↪ₑ[L] N` *reflects countable types* if every countable partial
type in one variable over `M`, given as a countable set of formulas `ψ(x, b̄)` with parameters `b̄`
from `M`, that is realized in `N` is already realized in `M`. -/
def ElementaryEmbedding.ReflectsCountableTypes (j : M ↪ₑ[L] N) : Prop :=
  ∀ Γ : Set ((m : ℕ) × L.Formula (Unit ⊕ Fin m) × (Fin m → M)), Γ.Countable →
    ∀ y : N, (∀ x ∈ Γ, y ∈ defSet x.2.1 (j ∘ x.2.2)) → ∃ z : M, ∀ x ∈ Γ, z ∈ defSet x.2.1 x.2.2

namespace ElementaryEmbedding.ReflectsCountableTypes

variable {j : M ↪ₑ[L] N}

/-- If `g ∘ f` reflects countable types, so does `f`. -/
theorem of_comp {P : Type w''} [L.Structure P] {f : M ↪ₑ[L] N} {g : N ↪ₑ[L] P}
    (h : (g.comp f).ReflectsCountableTypes) : f.ReflectsCountableTypes := by
  intro Γ hΓ y hy
  refine h Γ hΓ (g y) fun x hx => ?_
  exact (mem_defSet_comp_iff g (φ := x.2.1) (a := f ∘ x.2.2)).2 (hy x hx)

/-- **No new solutions** (Ramsey, proof of Thm. 4.12): along an elementary embedding reflecting
countable types, a countable definable set gets no new elements. The partial type
`{φ(x, a)} ∪ {x ≠ m : m ∈ φ(M, a)}` is countable and omitted in `M`, hence in `N`. -/
theorem defSet_comp_subset_range (hj : j.ReflectsCountableTypes) {n : ℕ}
    {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M} (hφ : (defSet φ a).Countable) :
    defSet φ (j ∘ a) ⊆ range j := by
  intro y hy
  by_contra hyr
  let ne : L.Formula (Unit ⊕ Fin 1) := ∼((Term.var (Sum.inl ())).equal (Term.var (Sum.inr 0)))
  let Γ : Set ((m : ℕ) × L.Formula (Unit ⊕ Fin m) × (Fin m → M)) :=
    insert ⟨n, φ, a⟩ (range fun m : defSet φ a => ⟨1, ne, fun _ => m.1⟩)
  have := hφ.to_subtype
  obtain ⟨z, hz⟩ := hj Γ ((countable_range _).insert _) y (by
    rintro x (rfl | ⟨m, rfl⟩)
    · exact hy
    · simp only [ne, mem_defSet, Formula.realize_not, Formula.realize_equal, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      exact fun h => hyr ⟨m, h.symm⟩)
  have hz0 : z ∈ defSet φ a := hz _ (mem_insert _ _)
  have := hz _ (mem_insert_of_mem _ ⟨⟨z, hz0⟩, rfl⟩)
  simp [ne] at this

end ElementaryEmbedding.ReflectsCountableTypes

variable {n : ℕ} {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- If a definable set gets no new elements along an elementary embedding, the embedding maps it
onto the set defined by the image parameters. -/
theorem image_defSet_eq_of_subset_range (j : M ↪ₑ[L] N) (h : defSet φ (j ∘ a) ⊆ range j) :
    j '' defSet φ a = defSet φ (j ∘ a) := by
  refine (image_defSet_subset j).antisymm fun y hy => ?_
  obtain ⟨x, rfl⟩ := h hy
  exact ⟨x, (mem_defSet_comp_iff j).1 hy, rfl⟩

/-- If a definable set gets no new elements along an elementary embedding, its cardinality is
preserved. -/
theorem lift_mk_defSet_comp_of_subset_range (j : M ↪ₑ[L] N) (h : defSet φ (j ∘ a) ⊆ range j) :
    lift.{w} #(defSet φ (j ∘ a)) = lift.{w'} #(defSet φ a) := by
  rw [← image_defSet_eq_of_subset_range j h]
  exact mk_image_eq_lift _ _ j.injective

end ReflectsCountableTypes

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M]

/-- Every complete `1`-type over a structure `M` is realized in an elementary extension of `M`. -/
theorem exists_elementaryEmbedding_realize_typesOver (p : L.TypesOver (univ : Set M) Unit) :
    ∃ (M' : Type) (_ : L.Structure M') (j : M ↪ₑ[L] M') (c : M'),
      ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → (univ : Set M)),
        paramSentence ψ b ∈ p ↔ c ∈ defSet ψ (j ∘ Subtype.val ∘ b) := by
  obtain ⟨N, v, hv⟩ := Theory.exists_modelType_is_realized_in _ p
  let _ : L.Structure N := (L.lhomWithConstants (univ : Set M)).reduct N
  let j : M ↪ₑ[L] N :=
    (isPartialElementary_con_of_model (M := M) (A := univ) (N := N)).toElementaryEmbedding
  refine ⟨N, inferInstance, j, v (), fun m ψ b => ?_⟩
  rw [← hv, paramSentence, Theory.CompleteType.mem_typeOf, _root_.Equiv.symm_apply_apply,
    realize_paramFormula', mem_defSet]
  rfl

section ReflectingExtensions

variable {n k : ℕ}

/-- The formula `∃ w, θ(w, v, z̄)` in the variables `v, z̄`. -/
private noncomputable def existsW (θ : L.Formula ((Unit ⊕ Fin n) ⊕ Unit)) :
    L.Formula (Unit ⊕ Fin n) :=
  θ.iExs Unit

/-- The formula `∀ w, θ(w, v, z̄) → ψ(w, ȳ)` in the variables `v, z̄, ȳ`. -/
private noncomputable def forallW (θ : L.Formula ((Unit ⊕ Fin n) ⊕ Unit))
    (ψ : L.Formula (Unit ⊕ Fin k)) : L.Formula (Unit ⊕ Fin (n + k)) :=
  Formula.iAlls Unit ((θ.relabel (Sum.map (Sum.map id (Fin.castAdd k)) id)).imp
    (ψ.relabel (Sum.elim (fun _ => Sum.inr ()) fun i => Sum.inl (Sum.inr (Fin.natAdd n i)))))

private theorem realize_existsW {X : Type} [L.Structure X] (θ : L.Formula ((Unit ⊕ Fin n) ⊕ Unit))
    (v : X) (z : Fin n → X) :
    (existsW θ).Realize (Sum.elim (fun _ => v) z) ↔
      ∃ w : X, θ.Realize (Sum.elim (Sum.elim (fun _ => v) z) fun _ => w) := by
  rw [existsW, Formula.realize_iExs]
  exact ⟨fun ⟨w, hw⟩ => ⟨w (), by convert hw using 2⟩,
    fun ⟨w, hw⟩ => ⟨fun _ => w, hw⟩⟩

private theorem realize_forallW {X : Type} [L.Structure X] (θ : L.Formula ((Unit ⊕ Fin n) ⊕ Unit))
    (ψ : L.Formula (Unit ⊕ Fin k)) (v : X) (z : Fin n → X) (y : Fin k → X) :
    (forallW θ ψ).Realize (Sum.elim (fun _ => v) (Fin.append z y)) ↔
      ∀ w : X, θ.Realize (Sum.elim (Sum.elim (fun _ => v) z) fun _ => w) →
        ψ.Realize (Sum.elim (fun _ => w) y) := by
  rw [forallW, Formula.realize_iAlls]
  refine ⟨fun h w hw => ?_, fun h w => ?_⟩
  · have := h fun _ => w
    rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel] at this
    have h1 := this (by convert hw using 2; ext ((_ | i) | _) <;> simp)
    convert h1 using 2; ext (_ | i) <;> simp
  · rw [Formula.realize_imp, Formula.realize_relabel, Formula.realize_relabel]
    intro hw
    have := h (w ()) (by convert hw using 2; ext ((_ | i) | _) <;> simp)
    convert this using 2; ext (_ | i) <;> simp

private theorem comp_finAppend {α β : Type} (f : α → β) (a : Fin n → α) (b : Fin k → α) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- A formula `θ(w, ē)` with parameters `ē` from `M ∪ {c}`, for `M` elementarily embedded in
`M'` by `j`, can be written as `θ'(w, c, m̄)` with parameters `m̄` from `M`. -/
private theorem exists_formula_insert_range {M' : Type} [L.Structure M'] [Nonempty M]
    (j : M ↪ₑ[L] M') (c : M') (θ : L.Formula (Unit ⊕ Fin k))
    (e : Fin k → (insert c (range j) : Set M')) :
    ∃ (θ' : L.Formula ((Unit ⊕ Fin k) ⊕ Unit)) (mm : Fin k → M), ∀ w : M',
      θ'.Realize (Sum.elim (Sum.elim (fun _ => c) (j ∘ mm)) fun _ => w) ↔
        θ.Realize (Sum.elim (fun _ => w) (Subtype.val ∘ e)) := by
  have hdec : ∀ i, ∃ s : Option M, (e i).1 = s.elim c j := fun i => by
    rcases (e i).2 with h | ⟨m, h⟩
    · exact ⟨none, h⟩
    · exact ⟨some m, h.symm⟩
  choose s hs using hdec
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let ρ : Fin k → Unit ⊕ Fin k := fun i => (s i).elim (Sum.inl ()) fun _ => Sum.inr i
  refine ⟨θ.relabel (Sum.elim (fun _ => Sum.inr ()) (Sum.inl ∘ ρ)), fun i => (s i).getD x₀,
    fun w => ?_⟩
  rw [Formula.realize_relabel,
    show Subtype.val ∘ e = fun i => (s i).elim c j from funext fun i => hs i]
  congr! 1
  ext (_ | i)
  · rfl
  · simp only [Function.comp_apply, Sum.elim_inr, ρ]
    rcases hsi : s i with _ | m <;> simp [hsi]

/-- The core of Ramsey, Lemma 4.11: let `c` realize in `M'` a type `p` over `M`, countably many of
whose formulas always have a common solution in `M`. If the solutions of `θ'(w, c, m̄)` in `M'`
realize a countable partial type `Γ` over `M` and `θ'(w, c, m̄)` has a solution, then `Γ` is
realized in `M`: the formulas `∃ w, θ'(w, v, m̄)` and `∀ w, θ'(w, v, m̄) → γ(w)` for `γ ∈ Γ` lie in
`p`, so they have a common solution `c₀ ∈ M`, and a solution `w` of `θ'(w, c₀, m̄)` realizes
`Γ`. -/
private theorem exists_realize_of_forall_realize {M' : Type} [L.Structure M'] (j : M ↪ₑ[L] M')
    (c : M') (p : L.TypesOver (univ : Set M) Unit)
    (hc : ∀ (m : ℕ) (ψ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → (univ : Set M)),
      paramSentence ψ b ∈ p ↔ c ∈ defSet ψ (j ∘ Subtype.val ∘ b))
    (hp : ∀ Δ : Set (L.ParamFormula (univ : Set M) Unit), Δ.Countable →
      (∀ x ∈ Δ, paramSentence x.2.1 x.2.2 ∈ p) →
        ∃ c₀ : M, ∀ x ∈ Δ, c₀ ∈ defSet x.2.1 (Subtype.val ∘ x.2.2))
    (θ' : L.Formula ((Unit ⊕ Fin k) ⊕ Unit)) (mm : Fin k → M)
    (Γ : Set ((m : ℕ) × L.Formula (Unit ⊕ Fin m) × (Fin m → M))) (hΓ : Γ.Countable) (y : M')
    (hy : θ'.Realize (Sum.elim (Sum.elim (fun _ => c) (j ∘ mm)) fun _ => y))
    (hθ : ∀ w : M', θ'.Realize (Sum.elim (Sum.elim (fun _ => c) (j ∘ mm)) fun _ => w) →
      ∀ x ∈ Γ, w ∈ defSet x.2.1 (j ∘ x.2.2)) :
    ∃ z : M, ∀ x ∈ Γ, z ∈ defSet x.2.1 x.2.2 := by
  let toU : ∀ {m : ℕ}, (Fin m → M) → Fin m → (univ : Set M) := fun b i => ⟨b i, mem_univ _⟩
  let D : Option Γ → L.ParamFormula (univ : Set M) Unit := fun o =>
    o.elim ⟨k, existsW θ', toU mm⟩ fun γ =>
      ⟨k + γ.1.1, forallW θ' γ.1.2.1, toU (Fin.append mm γ.1.2.2)⟩
  have hD : ∀ x ∈ range D, paramSentence x.2.1 x.2.2 ∈ p := by
    rintro _ ⟨o, rfl⟩
    refine (hc _ _ _).2 ?_
    cases o with
    | none => exact (realize_existsW θ' c (j ∘ mm)).2 ⟨y, hy⟩
    | some γ =>
      change (forallW θ' γ.1.2.1).Realize (Sum.elim (fun _ => c) (j ∘ Fin.append mm γ.1.2.2))
      rw [comp_finAppend, realize_forallW]
      exact fun w hw => hθ w hw _ γ.2
  have := hΓ.to_subtype
  obtain ⟨c₀, hc₀⟩ := hp (range D) (countable_range D) hD
  obtain ⟨w₀, hw₀⟩ := (realize_existsW θ' c₀ mm).1 (hc₀ _ ⟨none, rfl⟩)
  exact ⟨w₀, fun γ hγ => (realize_forallW θ' γ.2.1 c₀ mm γ.2.2).1
    (hc₀ _ ⟨some ⟨γ, hγ⟩, rfl⟩) w₀ hw₀⟩

/-- **Ramsey, Lemma 4.11**: if `T` is `ω`-stable and `M ⊨ T` has cardinality at least `ℵ₁`, then
`M` has a proper elementary extension in which every countable partial type over `M` realized in
it is realized in `M`. Take an `ℵ₁`-minimal formula `φ(x, a)` and the type `p` over `M` of the
formulas with uncountably many solutions in `φ(M, a)`, realize it by `c` in an elementary
extension `M'`, and let `S ≼ M'` be prime over `M ∪ {c}` with every element isolated over
`M ∪ {c}`. If `y ∈ S` realizes a countable type `Γ` over `M` and `θ(w, c)` isolates its type over
`M ∪ {c}`, then `Γ` is realized in `M` (`exists_realize_of_forall_realize`). -/
theorem Theory.OmegaStable.exists_reflectsCountableTypes (hω : T.OmegaStable) [M ⊨ T]
    (hM : ℵ₁ ≤ #M) :
    ∃ (N : Type) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ¬ Function.Surjective f ∧ f.ReflectsCountableTypes := by
  have : Nonempty M := by
    rw [← mk_ne_zero_iff]
    exact (aleph0_pos.trans (aleph0_lt_aleph_one.trans_le hM)).ne'
  obtain ⟨n, φ, a, hφ⟩ := hω.exists_isAleph1MinimalFormula hM
  obtain ⟨p, -, hpnot, hpΔ⟩ := hφ.exists_typesOver
  obtain ⟨M', _, j, c, hc⟩ := exists_elementaryEmbedding_realize_typesOver p
  have : Nonempty M' := ⟨c⟩
  obtain ⟨S, f, hf, hcS, -, hiso⟩ := hω.exists_isPrimeOver_insert_range j c
  refine ⟨S, inferInstance, f, fun hs => ?_, fun Γ hΓ y hy => ?_⟩
  · -- `c` is not in `M`: otherwise `p` would be realized in `M`.
    obtain ⟨m, hm⟩ := hs ⟨c, hcS⟩
    have hjm : j m = c := by rw [← hf, hm]
    refine hpnot m (Theory.CompleteType.ext_paramSentence fun k ψ b => ?_)
    rw [paramSentence_mem_tpOver, hc, ← hjm]
    exact (mem_defSet_comp_iff j).symm
  have hy' : ∀ x ∈ Γ, (y : M') ∈ defSet x.2.1 (j ∘ x.2.2) := fun x hx => by
    rw [show j ∘ x.2.2 = S.subtype ∘ f ∘ x.2.2 from funext fun i => (hf _).symm]
    exact (mem_defSet_comp_iff S.subtype).2 (hy x hx)
  -- an isolating formula `θ(w, ē)` of the type of `y` over `M ∪ {c}`, written as `θ'(w, c, m̄)`
  obtain ⟨k, θ, e, hθy, hθ⟩ := (isIsolated_tpOver_iff (A := insert c (range j))
    (Subtype.val ∘ fun _ : Unit => y)).1 (hiso Unit fun _ => y)
  obtain ⟨θ', mm, hθ'⟩ := exists_formula_insert_range j c θ e
  refine exists_realize_of_forall_realize j c p hc (fun Δ hΔ hΔp => ?_) θ' mm Γ hΓ y
    ((hθ' y).2 hθy) fun w hw x hx => ?_
  · obtain ⟨c₀, -, hc₀⟩ : (defSet φ a ∩
        {y | ∀ x ∈ Δ, y ∈ defSet x.2.1 (Subtype.val ∘ x.2.2)}).Nonempty :=
      nonempty_iff_ne_empty.2 fun he => hpΔ Δ hΔ hΔp (he ▸ countable_empty)
    exact ⟨c₀, hc₀⟩
  · let b : Fin x.1 → (insert c (range j) : Set M') :=
      fun i => ⟨j (x.2.2 i), mem_insert_of_mem _ (mem_range_self _)⟩
    exact ((tpOver_eq_tpOver_iff.1 (hθ _ ((hθ' w).1 hw))) x.1 x.2.1 b).2 (hy' x hx)

/-- A strengthening of **Ramsey, Lemma 4.11** that uses a countable language: if `T` is
`ω`-stable in a countable language and `M ⊨ T` has cardinality at least `ℵ₁`, then `M` has a
proper elementary extension *of the same cardinality* in which every countable partial type over
`M` realized in it is realized in `M`. -/
theorem Theory.OmegaStable.exists_reflectsCountableTypes_card_eq (hL : L.card ≤ ℵ₀)
    (hω : T.OmegaStable) [M ⊨ T] (hM : ℵ₁ ≤ #M) :
    ∃ (N : Type) (_ : L.Structure N) (f : M ↪ₑ[L] N),
      ¬ Function.Surjective f ∧ #N = #M ∧ f.ReflectsCountableTypes := by
  obtain ⟨N, _, f, hns, hf⟩ := hω.exists_reflectsCountableTypes hM
  obtain ⟨c, hc⟩ := not_forall.1 hns
  have hM0 : ℵ₀ ≤ #M := aleph0_lt_aleph_one.le.trans hM
  -- downward Löwenheim–Skolem, keeping `M` and the new point `c`
  obtain ⟨S, hsS, hS⟩ := exists_elementarySubstructure_card_eq L (insert c (range f)) #M hM0
    (by
      rw [lift_id, lift_id]
      exact mk_insert_le.trans ((add_le_add_left mk_range_le 1).trans (add_one_eq hM0).le))
    (by rw [lift_id, lift_id]; exact hL.trans hM0)
    (by rw [lift_id, lift_id]; exact mk_le_of_injective f.injective)
  rw [lift_id, lift_id] at hS
  have hfS : ∀ x, f x ∈ S := fun x => hsS (mem_insert_of_mem _ (mem_range_self x))
  let f' : M ↪ₑ[L] S :=
    ⟨fun x => ⟨f x, hfS x⟩, fun n φ x => by
      rw [← f.map_formula, ← S.subtype.map_formula]
      rfl⟩
  have hcomp : S.subtype.comp f' = f := by ext x; rfl
  refine ⟨S, inferInstance, f', fun hs => ?_, hS, ?_⟩
  · obtain ⟨m, hm⟩ := hs ⟨c, hsS (mem_insert _ _)⟩
    exact hc ⟨m, congrArg Subtype.val hm⟩
  · rw [← hcomp] at hf
    exact hf.of_comp

end ReflectingExtensions

section ChainOfReflectingExtensions

/-- The elementary chain of length `κ` in the proof of Ramsey, Theorem 4.12: it starts at a model
`M₀` of `T` of cardinality `ℵ₁`, and its successor step is a given extension `E` of every model
of cardinality at least `ℵ₁` that preserves the cardinality. -/
private noncomputable def reflectingSpec {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ)
    (M₀ : CategoryTheory.Bundled.{0} L.Structure) (hM₀ : M₀ ⊨ T) (hM₀κ : #M₀ = ℵ₁)
    (E : ∀ N : CategoryTheory.Bundled.{0} L.Structure, N ⊨ T → ℵ₁ ≤ #N →
      Σ N' : CategoryTheory.Bundled.{0} L.Structure, N ↪ₑ[L] N')
    (hE : ∀ N h₁ h₂, #(E N h₁ h₂).1 = #N) : ElementaryChain.InvariantSpec L κ.ord.ToType where
  Inv N := N ⊨ T ∧ ℵ₁ ≤ #N
  κ := κ
  start := M₀
  start_inv := ⟨hM₀, hM₀κ.ge⟩
  step _ N h := E N h.1 h.2
  step_inv _ N h := ⟨haveI := h.1; (E N h.1 h.2).2.elementarilyEquivalent.theory_model,
    (hE N h.1 h.2).symm ▸ h.2⟩
  aleph0_le := aleph0_lt_aleph_one.le.trans hκ
  card_index_le := (mk_ord_toType κ).le
  card_start_le := hM₀κ.le.trans hκ
  card_step_le _ N h hN := (hE N h.1 h.2).trans_le hN

/-- Every stage of the chain is a model of `T` of cardinality at least `ℵ₁`. -/
private theorem reflectingSpec_inv {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ)
    (M₀ : CategoryTheory.Bundled.{0} L.Structure) (hM₀ : M₀ ⊨ T) (hM₀κ : #M₀ = ℵ₁)
    (E : ∀ N : CategoryTheory.Bundled.{0} L.Structure, N ⊨ T → ℵ₁ ≤ #N →
      Σ N' : CategoryTheory.Bundled.{0} L.Structure, N ↪ₑ[L] N')
    (hE : ∀ N h₁ h₂, #(E N h₁ h₂).1 = #N) (i : κ.ord.ToType) :
    (reflectingSpec hκ M₀ hM₀ hM₀κ E hE).toTransfiniteSpec.build.obj i ⊨ T ∧
      ℵ₁ ≤ #((reflectingSpec hκ M₀ hM₀ hM₀κ E hE).toTransfiniteSpec.build.obj i) := by
  refine (reflectingSpec hκ M₀ hM₀ hM₀κ E hE).build_inv (fun e h => ?_) (fun i hi ih => ?_) i
  · have := h.1
    exact ⟨e.toElementaryEmbedding.elementarilyEquivalent.theory_model,
      h.2.trans (mk_le_of_injective e.injective)⟩
  · obtain ⟨j₀, hj₀⟩ := not_isMin_iff.1 hi.1
    let g := (reflectingSpec hκ M₀ hM₀ hM₀κ E hE).toTransfiniteSpec.build.map j₀ i hj₀.le
    have := (ih j₀ hj₀).1
    exact ⟨g.elementarilyEquivalent.theory_model,
      (ih j₀ hj₀).2.trans (mk_le_of_injective g.injective)⟩

/-- **Ramsey, Theorem 4.12**, abstract form: if every model of `T` of cardinality at least `ℵ₁`
has a proper elementary extension of the same cardinality reflecting countable types, then an
`(ℵ₁, ℵ₀)`-model of `T` gives a `(κ, ℵ₀)`-model for every `κ ≥ ℵ₁`. Build an elementary chain of
length `κ` from the `(ℵ₁, ℵ₀)`-model by taking such extensions at successor steps and unions at
limit steps; the countable definable set gets no new elements, while the union has cardinality
`κ`. -/
theorem Theory.hasTwoCardinalModel_of_forall_exists_reflectsCountableTypes
    (hext : ∀ (M : Type) [L.Structure M] [M ⊨ T], ℵ₁ ≤ #M →
      ∃ (N : Type) (_ : L.Structure N) (f : M ↪ₑ[L] N),
        ¬ Function.Surjective f ∧ #N = #M ∧ f.ReflectsCountableTypes)
    (h : T.HasTwoCardinalModel ℵ₁ ℵ₀) {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ) :
    T.HasTwoCardinalModel κ ℵ₀ := by
  obtain ⟨M₀, _, hM₀T, n, φ, a, hM₀, hφ⟩ := h
  have hext' : ∀ N : CategoryTheory.Bundled.{0} L.Structure, N ⊨ T → ℵ₁ ≤ #N →
      ∃ E : Σ N' : CategoryTheory.Bundled.{0} L.Structure, N ↪ₑ[L] N',
        #E.1 = #N ∧ ¬ Function.Surjective E.2 ∧ E.2.ReflectsCountableTypes := fun N h₁ h₂ => by
    obtain ⟨N', _, f, h1, h2, h3⟩ := @hext N _ h₁ h₂
    exact ⟨⟨⟨N', inferInstance⟩, f⟩, h2, h1, h3⟩
  choose E hE using hext'
  let I := reflectingSpec hκ ⟨M₀, inferInstance⟩ hM₀T hM₀ E fun N h₁ h₂ => (hE N h₁ h₂).1
  let C := I.toTransfiniteSpec.build
  have hinv := reflectingSpec_inv hκ ⟨M₀, inferInstance⟩ hM₀T hM₀ E fun N h₁ h₂ => (hE N h₁ h₂).1
  have : NoMaxOrder κ.ord.ToType := noMaxOrder (aleph0_lt_aleph_one.le.trans hκ)
  have : Nonempty κ.ord.ToType := mk_ne_zero_iff.1 (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le (aleph0_lt_aleph_one.le.trans hκ)).ne')
  -- each successor step is proper and reflects countable types
  have hsucc : ∀ {p j : κ.ord.ToType} (hpj : p ⋖ j),
      ¬ Function.Surjective (C.map p j hpj.le) ∧ (C.map p j hpj.le).ReflectsCountableTypes := by
    intro p j hpj
    obtain ⟨-, hns, hrefl⟩ := hE (C.obj p) (hinv p).1 (hinv p).2
    let e := I.buildSuccEquiv hpj (hinv p)
    have he : ⇑(C.map p j hpj.le) =
        e.toElementaryEmbedding ∘ (E (C.obj p) (hinv p).1 (hinv p).2).2 :=
      funext fun x => (I.buildSuccEquiv_step hpj (hinv p) x).symm
    refine ⟨fun hs => hns ((I.build_map_surjective_iff hpj (hinv p)).1 hs), ?_⟩
    rw [show C.map p j hpj.le = e.toElementaryEmbedding.comp (E (C.obj p) (hinv p).1 (hinv p).2).2
      from ElementaryEmbedding.ext fun x => congrFun he x]
    refine fun Γ hΓ y hy => hrefl Γ hΓ (e.symm y) fun x hx => ?_
    have h₁ := hy x hx
    rw [← e.apply_symm_apply y] at h₁
    exact (mem_defSet_comp_iff e.toElementaryEmbedding).1 h₁
  -- the minimal index, and the countable definable set in its stage
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : κ.ord.ToType, ∀ j, i₀ ≤ j :=
    ⟨WellFoundedLT.min univ univ_nonempty, fun j => WellFoundedLT.min_le (mem_univ j)⟩
  let e₀ : M₀ ≃[L] C.obj i₀ := I.toTransfiniteSpec.buildStartEquiv fun j _ => hi₀ j
  let a' : Fin n → C.obj i₀ := e₀ ∘ a
  have hφ' : #(defSet φ a') = ℵ₀ := by
    have := lift_mk_defSet_equiv e₀ (φ := φ) (a := a)
    rw [lift_id, lift_id] at this
    rw [this, hφ]
  -- no successor step adds new elements to it
  have hQ := I.toTransfiniteSpec.build_isContinuous.mem_range_of_realize φ i₀ a'
    fun p j hpj hp hpQ z hz => by
      have hcount : (defSet φ (C.map i₀ p hp ∘ a')).Countable := by
        rw [← image_defSet_eq_of_subset_range _ fun z hz => hpQ z hz]
        exact ((le_aleph0_iff_set_countable).1 hφ'.le).image _
      refine (hsucc hpj).2.defSet_comp_subset_range hcount ?_
      rwa [mem_defSet, show ⇑(C.map p j hpj.le) ∘ (C.map i₀ p hp ∘ a') = C.map i₀ j _ ∘ a' from
        funext fun x => C.map_map _ _ _ _ _ _]
  -- the union of the chain
  have hU := I.toTransfiniteSpec.isUnion_limit
  have : I.toTransfiniteSpec.limit ⊨ T :=
    ((I.toTransfiniteSpec.toLimit i₀).comp
      e₀.toElementaryEmbedding).elementarilyEquivalent.theory_model
  have hsub : defSet φ (I.toTransfiniteSpec.toLimit i₀ ∘ a') ⊆
      range (I.toTransfiniteSpec.toLimit i₀) := fun z hz =>
    hU.mem_range_of_realize φ i₀ a' (fun j hj z hz => hQ j hj z hz) z hz
  refine ⟨I.toTransfiniteSpec.limit, inferInstance, inferInstance, n, φ,
    I.toTransfiniteSpec.toLimit i₀ ∘ a', le_antisymm I.toTransfiniteSpec.card_limit_le ?_, ?_⟩
  · have := hU.lift_card_index_le fun i => (hsucc (Order.covBy_succ i)).1
    rwa [lift_id, lift_id, mk_ord_toType] at this
  · have := lift_mk_defSet_comp_of_subset_range (I.toTransfiniteSpec.toLimit i₀) hsub
    rw [lift_id, lift_id] at this
    rw [this, hφ']

end ChainOfReflectingExtensions

/-- **Ramsey, Lemma 4.11 and the first step of Theorem 4.12**: if `T` is `ω`-stable in a
countable language and `M ⊨ T` has cardinality at least `ℵ₁`, then `M` has a proper elementary
extension of the same cardinality in which no countable definable set of `M` gets new elements. -/
theorem Theory.OmegaStable.exists_defSet_comp_subset_range (hL : L.card ≤ ℵ₀)
    (hω : T.OmegaStable) [M ⊨ T] (hM : ℵ₁ ≤ #M) :
    ∃ (N : Type) (_ : L.Structure N) (f : M ↪ₑ[L] N), ¬ Function.Surjective f ∧ #N = #M ∧
      ∀ (n : ℕ) (φ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → M), (defSet φ a).Countable →
        defSet φ (f ∘ a) ⊆ range f := by
  obtain ⟨N, _, f, h1, h2, h3⟩ := hω.exists_reflectsCountableTypes_card_eq hL hM
  exact ⟨N, inferInstance, f, h1, h2, fun _ _ _ h => h3.defSet_comp_subset_range h⟩

/-- **Ramsey, Theorem 4.12**: if `T` is `ω`-stable in a countable language and has an
`(ℵ₁, ℵ₀)`-model, then it has a `(κ, ℵ₀)`-model for every `κ ≥ ℵ₁`. Ramsey states the theorem
for a countable language throughout; here the assumption `hL` is used to keep the successor
extensions of the chain at the cardinality of the current stage
(`exists_reflectsCountableTypes_card_eq`). -/
theorem Theory.OmegaStable.hasTwoCardinalModel_of_aleph_one (hL : L.card ≤ ℵ₀)
    (hω : T.OmegaStable) (h : T.HasTwoCardinalModel ℵ₁ ℵ₀) {κ : Cardinal.{0}} (hκ : ℵ₁ ≤ κ) :
    T.HasTwoCardinalModel κ ℵ₀ :=
  Theory.hasTwoCardinalModel_of_forall_exists_reflectsCountableTypes
    (fun _ _ _ hM => hω.exists_reflectsCountableTypes_card_eq hL hM) h hκ

end Language

end FirstOrder
