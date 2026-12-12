/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Find
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Elementary embeddings of ultraproducts

Small facts about ultraproducts of first-order structures, used in the proof of Morley's
categoricity theorem: the diagonal elementary embedding of a structure into its ultrapower, the
elementary embedding of ultraproducts induced by a family of elementary embeddings, and the
$\aleph_1$-saturation of ultrapowers by the hyperfilter on $\mathbb{N}$ in the form needed for
realizing countable types (C. C. Chang and H. J. Keisler, *Model Theory*, §6.1). Elements of an
ultraproduct are written with the coercion `(x : (𝒰 : Filter α).Product M)` from families
`x : ∀ a, M a`; Łoś's theorem is Mathlib's `FirstOrder.Language.Ultraproduct.realize_formula_cast`.

## Main definitions

* `Filter.Product.map`: the map of filter products induced by a family of maps.
* `FirstOrder.Language.Ultraproduct.diagonalEmbedding`: the diagonal elementary embedding
  $M \hookrightarrow M^{\mathcal U}$.
* `FirstOrder.Language.Ultraproduct.mapElementaryEmbedding`: the elementary embedding of
  ultraproducts induced by elementary embeddings $M_a \hookrightarrow N_a$.

## Main results

* `FirstOrder.Language.Ultraproduct.diagonalEmbedding_not_surjective`: the diagonal embedding of
  an infinite structure into its ultrapower by the hyperfilter on $\mathbb{N}$ is proper.
* `FirstOrder.Language.Ultraproduct.exists_realize_of_forall_exists`: ultrapowers indexed by
  $\mathbb{N}$ (by the hyperfilter) are $\aleph_1$-saturated, for countable families of formulas.
* `FirstOrder.Language.Ultraproduct.exists_forall_realize_onFormula_iff`: realizing a type of a
  countable sublanguage in an ultrapower indexed by $\mathbb{N}$ (by the hyperfilter).

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, §6.1.
-/

@[expose] public section

universe u v w

open Filter

namespace Filter.Product

variable {α : Type*} {l : Filter α} {M N : α → Type*}

/-- Two families have the same class in the filter product iff they agree eventually. -/
theorem coe_eq_coe_iff {x y : ∀ a, M a} :
    (x : l.Product M) = (y : l.Product M) ↔ ∀ᶠ a in l, x a = y a :=
  Quotient.eq''

/-- Every element of a filter product is the class of a family. -/
theorem exists_coe_eq (x : l.Product M) : ∃ y : ∀ a, M a, (y : l.Product M) = x :=
  ⟨x.out, Quotient.out_eq x⟩

/-- Every tuple of elements of a filter product is the class of a tuple of families. -/
theorem exists_coe_comp_eq {β : Type*} (x : β → l.Product M) :
    ∃ y : β → ∀ a, M a, (fun i => (y i : l.Product M)) = x :=
  ⟨fun i => (x i).out, funext fun _ => Quotient.out_eq _⟩

/-- The map of filter products induced by a family of maps. -/
def map (f : ∀ a, M a → N a) : l.Product M → l.Product N :=
  Quotient.map (fun x a => f a (x a)) fun _ _ h => h.mono fun a ha => by simp only [ha]

/-- `Filter.Product.map` acts on classes coordinatewise. -/
@[simp]
theorem map_coe (f : ∀ a, M a → N a) (x : ∀ a, M a) :
    map f (x : l.Product M) = ((fun a => f a (x a) : ∀ a, N a) : l.Product N) :=
  rfl

end Filter.Product

namespace FirstOrder

namespace Language

namespace Ultraproduct

open Filter.Product

variable {L : Language.{u, v}}

section Embeddings

variable {α : Type*} {𝒰 : Ultrafilter α} {M N : α → Type*}

variable (L 𝒰) in
/-- The diagonal embedding of a nonempty structure into its ultrapower, an elementary embedding by
Łoś's theorem. -/
noncomputable def diagonalEmbedding (M : Type*) [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] (𝒰 : Filter α).Product (fun _ => M) where
  toFun x := ((fun _ => x : α → M) : (𝒰 : Filter α).Product fun _ => M)
  map_formula' n φ x := by
    have := realize_formula_cast (L := L) (M := fun _ : α => M) (u := 𝒰) φ (fun i _ => x i)
    simp only [eventually_const] at this
    exact this

/-- The diagonal embedding sends `x` to the class of the constant family. -/
@[simp]
theorem diagonalEmbedding_apply (M : Type*) [L.Structure M] [Nonempty M] (x : M) :
    diagonalEmbedding L 𝒰 M x = ((fun _ => x : α → M) : (𝒰 : Filter α).Product fun _ => M) :=
  rfl

variable [∀ a, L.Structure (M a)] [∀ a, L.Structure (N a)] [∀ a, Nonempty (M a)]
  [∀ a, Nonempty (N a)]

/-- A family of elementary embeddings $M_a \hookrightarrow N_a$ of nonempty structures induces an
elementary embedding of ultraproducts, by Łoś's theorem. -/
noncomputable def mapElementaryEmbedding (f : ∀ a, M a ↪ₑ[L] N a) :
    (𝒰 : Filter α).Product M ↪ₑ[L] (𝒰 : Filter α).Product N where
  toFun := map fun a => f a
  map_formula' n φ x := by
    obtain ⟨y, rfl⟩ := exists_coe_comp_eq x
    refine (realize_formula_cast (M := N) φ (fun i a => f a (y i a))).trans
      (Iff.trans ?_ (realize_formula_cast (M := M) φ y).symm)
    exact eventually_congr (Eventually.of_forall fun a => (f a).map_formula φ (fun i => y i a))

/-- `mapElementaryEmbedding` acts on classes coordinatewise. -/
@[simp]
theorem mapElementaryEmbedding_coe (f : ∀ a, M a ↪ₑ[L] N a) (x : ∀ a, M a) :
    mapElementaryEmbedding f (x : (𝒰 : Filter α).Product M) =
      ((fun a => f a (x a) : ∀ a, N a) : (𝒰 : Filter α).Product N) :=
  rfl

end Embeddings

variable {M : Type w} [L.Structure M] [Nonempty M]

/-- The diagonal embedding of an infinite structure into its ultrapower by the hyperfilter on
$\mathbb{N}$ (`Filter.hyperfilter`, a fixed non-principal ultrafilter) is not surjective. -/
theorem diagonalEmbedding_not_surjective [Infinite M] :
    ¬ Function.Surjective (diagonalEmbedding L (hyperfilter ℕ) M) := by
  intro h
  let g := Infinite.natEmbedding M
  obtain ⟨c, hc⟩ := h ((g : ℕ → M) : (hyperfilter ℕ : Filter ℕ).Product fun _ => M)
  refine Set.Finite.notMem_hyperfilter ?_ (coe_eq_coe_iff.1 hc)
  refine Set.Subsingleton.finite fun i hi j hj => g.injective ?_
  exact (show c = g i from hi).symm.trans (show c = g j from hj)

/-- Łoś's theorem for a pair of tuples of classes, in the form used below. -/
private theorem realize_sumElim_coe {α β : Type*} (φ : L.Formula (α ⊕ β)) (q : α → ℕ → M)
    (y : β → ℕ → M) :
    φ.Realize (Sum.elim (fun i => (q i : (hyperfilter ℕ : Filter ℕ).Product fun _ => M))
      (fun i => (y i : (hyperfilter ℕ : Filter ℕ).Product fun _ => M))) ↔
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
        φ.Realize (Sum.elim (fun i => q i k) (fun i => y i k)) := by
  have h := realize_formula_cast (M := fun _ : ℕ => M) (u := hyperfilter ℕ) φ (Sum.elim q y)
  have e : (fun i => ((Sum.elim q y i : ℕ → M) : (hyperfilter ℕ : Filter ℕ).Product fun _ => M)) =
      Sum.elim (fun i => (q i : (hyperfilter ℕ : Filter ℕ).Product fun _ => M))
        (fun i => (y i : (hyperfilter ℕ : Filter ℕ).Product fun _ => M)) := by
    funext v; cases v <;> rfl
  have e' : ∀ k, (fun v => Sum.elim q y v k) = Sum.elim (fun i => q i k) (fun i => y i k) := by
    intro k; funext v; cases v <;> rfl
  rw [e] at h
  simpa only [e'] using h

/-- **Countably indexed ultrapowers are $\aleph_1$-saturated**, in the form used here: let $M$ be a
nonempty structure and $M^{\mathcal U}$ its ultrapower by the hyperfilter $\mathcal U$ on
$\mathbb{N}$ (`Filter.hyperfilter`, a fixed non-principal ultrafilter). If every finite part of a
sequence of formulas $\theta_j(a, x)$ with parameters $a$ from $M^{\mathcal U}$ is realized in
$M^{\mathcal U}$, then the whole sequence is realized in $M^{\mathcal U}$ (Chang–Keisler, §6.1). -/
theorem exists_realize_of_forall_exists {α β : Type*} (θ : ℕ → L.Formula (α ⊕ β))
    (a : α → (hyperfilter ℕ : Filter ℕ).Product fun _ => M)
    (h : ∀ k, ∃ x : β → (hyperfilter ℕ : Filter ℕ).Product (fun _ => M),
      ∀ j ≤ k, (θ j).Realize (Sum.elim a x)) :
    ∃ x : β → (hyperfilter ℕ : Filter ℕ).Product (fun _ => M),
      ∀ j, (θ j).Realize (Sum.elim a x) := by
  classical
  obtain ⟨q, rfl⟩ := exists_coe_comp_eq (l := (hyperfilter ℕ : Filter ℕ)) a
  let A : ℕ → Set ℕ := fun k =>
    {i | ∃ x : β → M, ∀ j ≤ k, (θ j).Realize (Sum.elim (fun b => q b i) x)}
  have hA : ∀ k, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), i ∈ A k := by
    intro k
    obtain ⟨x, hx⟩ := h k
    obtain ⟨y, rfl⟩ := exists_coe_comp_eq (l := (hyperfilter ℕ : Filter ℕ)) x
    have : ∀ j ∈ Set.Iic k, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
        (θ j).Realize (Sum.elim (fun b => q b i) (fun c => y c i)) := by
      intro j hj
      exact (realize_sumElim_coe (θ j) q y).1 (hx j hj)
    exact ((Filter.eventually_all_finite (Set.finite_Iic k)).2 this).mono
      fun i hi => ⟨fun c => y c i, hi⟩
  let K : ℕ → ℕ := fun i => Nat.findGreatest (fun k => i ∈ A k) i
  let X : ℕ → β → M := fun i => Classical.epsilon fun x : β → M =>
    ∀ j ≤ K i, (θ j).Realize (Sum.elim (fun b => q b i) x)
  refine ⟨fun c => ((fun i => X i c : ℕ → M) : (hyperfilter ℕ : Filter ℕ).Product fun _ => M),
    fun m => ?_⟩
  have hge : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), m ≤ i :=
    Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop m)
  refine (realize_sumElim_coe (θ m) q (fun c i => X i c)).2 ?_
  refine ((hA m).and hge).mono fun i ⟨hi, hmi⟩ => ?_
  have h₁ : m ≤ K i := Nat.le_findGreatest hmi hi
  have h₂ : i ∈ A (K i) := Nat.findGreatest_spec (P := fun k => i ∈ A k) hmi hi
  exact Classical.epsilon_spec h₂ m h₁

/-- **Realizing types in countably indexed ultrapowers.** Let $\phi : L_0 \to L$ be a language map
with $L_0$ countable, $M$ a nonempty $L$-structure and $M^{\mathcal U}$ its ultrapower by the
hyperfilter $\mathcal U$ on $\mathbb{N}$ (`Filter.hyperfilter`, a fixed non-principal ultrafilter).
Let $a, b$ be tuples of $M^{\mathcal U}$ indexed by a countable type $\alpha$, $c$ a tuple indexed
by a countable type $\beta$, and $\rho$ an $L$-formula with variables in $\beta$. If every finite
set of $L_0$-formulas satisfied (through $\phi$) by $(a, c)$ is satisfied by $(b, d)$ for some
$\beta$-indexed tuple $d$ satisfying $\rho$, then some $d$ satisfying $\rho$ makes $(b, d)$ satisfy
exactly the $L_0$-formulas satisfied by $(a, c)$. -/
theorem exists_forall_realize_onFormula_iff {L₀ : Language.{u, v}} [Countable L₀.Symbols]
    (ϕ : L₀ →ᴸ L) {α β : Type*} [Countable α] [Countable β]
    (a b : α → (hyperfilter ℕ : Filter ℕ).Product fun _ => M)
    (c : β → (hyperfilter ℕ : Filter ℕ).Product fun _ => M) (ρ : L.Formula β)
    (h : ∀ F : Finset (L₀.Formula (α ⊕ β)),
      (∀ ψ ∈ F, (ϕ.onFormula ψ).Realize (Sum.elim a c)) →
        ∃ d, ρ.Realize d ∧ ∀ ψ ∈ F, (ϕ.onFormula ψ).Realize (Sum.elim b d)) :
    ∃ d, ρ.Realize d ∧ ∀ ψ : L₀.Formula (α ⊕ β),
      (ϕ.onFormula ψ).Realize (Sum.elim a c) ↔ (ϕ.onFormula ψ).Realize (Sum.elim b d) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (L₀.Formula (α ⊕ β))
  let ψ' : ℕ → L₀.Formula (α ⊕ β) := fun j =>
    if (ϕ.onFormula (e j)).Realize (Sum.elim a c) then e j else (e j).not
  have hnot : ∀ (ψ : L₀.Formula (α ⊕ β))
      (v : α ⊕ β → (hyperfilter ℕ : Filter ℕ).Product fun _ => M),
      (ϕ.onFormula ψ.not).Realize v ↔ ¬ (ϕ.onFormula ψ).Realize v :=
    fun ψ v => Formula.realize_not
  have hψ' : ∀ j, (ϕ.onFormula (ψ' j)).Realize (Sum.elim a c) := by
    intro j
    by_cases hj : (ϕ.onFormula (e j)).Realize (Sum.elim a c)
    · simp only [ψ', hj, ite_true]
    · simpa only [ψ', hj, ite_false, hnot] using hj
  let θ : ℕ → L.Formula (α ⊕ β) := fun j => ϕ.onFormula (ψ' j) ⊓ ρ.relabel Sum.inr
  obtain ⟨d, hd⟩ := exists_realize_of_forall_exists θ b fun k => by
    obtain ⟨d, hρ, hd⟩ := h ((Finset.range (k + 1)).image ψ') (by
      simp only [Finset.mem_image]
      rintro _ ⟨j, -, rfl⟩
      exact hψ' j)
    refine ⟨d, fun j hj => Formula.realize_inf.2 ⟨hd _ (Finset.mem_image.2
      ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩), ?_⟩⟩
    rw [Formula.realize_relabel, Sum.elim_comp_inr]
    exact hρ
  refine ⟨d, ?_, fun ψ => ?_⟩
  · have := (Formula.realize_inf.1 (hd 0)).2
    rwa [Formula.realize_relabel, Sum.elim_comp_inr] at this
  · obtain ⟨j, rfl⟩ := he ψ
    have := (Formula.realize_inf.1 (hd j)).1
    by_cases hj : (ϕ.onFormula (e j)).Realize (Sum.elim a c)
    · simp only [ψ', hj, ite_true] at this
      exact ⟨fun _ => this, fun _ => hj⟩
    · simp only [ψ', hj, ite_false, hnot] at this
      exact ⟨fun h => absurd h hj, fun h => absurd h this⟩

end Ultraproduct

end Language

end FirstOrder
