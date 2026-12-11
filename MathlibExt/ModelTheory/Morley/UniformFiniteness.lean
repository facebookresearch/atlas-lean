/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.Morley.Basic
public import MathlibExt.ModelTheory.Morley.UltraproductEmbedding
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Filter.Cofinite

/-!
# Uniform finiteness without Vaughtian pairs, and strong minimality

If a theory `T` has no Vaughtian pairs, then finite definable families in models of `T` are
uniformly bounded: for every formula $\psi(x, \bar y)$ and every model $M \models T$ there is
$k \in \mathbb{N}$ such that every finite set $\psi(M, b)$ has at most $k$ elements. As a
consequence, every minimal formula in a model of `T` is strongly minimal.

The classical proof (N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU 2010,
Lemma 6.8; cf. D. Marker, *Model Theory: An Introduction*, 2002, §6.1) realizes a type in the
language of pairs by compactness. We use ultrapowers instead: if the sets $\psi(M, b_k)$ are finite
with more than $k$ elements, then for the non-principal ultrafilter $\mathcal U$ on $\mathbb{N}$
given by Mathlib's `hyperfilter ℕ`, the class $b$ of the sequence $(b_k)$ in $M^{\mathcal U}$
defines an infinite set, and the elementary embedding
$M^{\mathcal U} \hookrightarrow (M^{\mathcal U})^{\mathcal U}$ induced by the diagonal embedding
$M \hookrightarrow M^{\mathcal U}$ is proper and adds no new solution of $\psi(x, b)$, since finite
definable sets do not grow along elementary embeddings. This is a Vaughtian pair.

The same ultrapower argument shows that the uniform notion `IsStronglyMinimalFormula` agrees with
Ramsey's definition of strong minimality (minimality in every elementary extension).

## Main results

* `FirstOrder.Language.infinite_defSet_ultrapower`: a definable set in an ultrapower is infinite
  if the sets defined in the factors are eventually arbitrarily large.
* `FirstOrder.Language.Theory.exists_card_bound_of_not_hasVaughtianPair`: Ramsey, Lemma 6.8.
* `FirstOrder.Language.IsMinimalFormula.isStronglyMinimalFormula`: Ramsey, Theorem 6.9.
* `FirstOrder.Language.isStronglyMinimalFormula_iff`: $\varphi(x, a)$ is strongly minimal iff it
  is minimal in every elementary extension (Ramsey, just before Def. 6.2).

## References

* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Lemma 6.8, Theorem 6.9.
* D. Marker, *Model Theory: An Introduction*, Springer GTM 217 (2002), §6.1.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open Cardinal Set Filter Filter.Product Ultraproduct

/-! ### Definable sets in ultrapowers -/

section Ultrapower

variable {L : Language.{u, v}} {α : Type*} {𝒰 : Ultrafilter α} {M : Type w} [L.Structure M]
  [Nonempty M]

/-- A set defined in an ultrapower with parameters given by families $c_i$ is infinite if, for
every $r$, the sets defined in the factors by the coordinates $c_i(k)$ eventually have at least $r$
elements: by Łoś's theorem, "at least $r$ solutions" holds in the ultrapower. -/
theorem infinite_defSet_ultrapower {β : Type*} (θ : L.Formula (Unit ⊕ β)) (c : β → α → M)
    (h : ∀ r : ℕ, ∀ᶠ k in (𝒰 : Filter α), (r : ℕ∞) ≤ (defSet θ fun i => c i k).encard) :
    (defSet θ fun i => ((c i : α → M) : (𝒰 : Filter α).Product fun _ => M)).Infinite := by
  rw [← Set.encard_eq_top_iff, ENat.eq_top_iff_forall_ge]
  intro r
  have := (realize_formula_cast (M := fun _ : α => M) (u := 𝒰) (θ.cardGe r) c).2
    ((h r).mono fun k hk => Formula.realize_cardGe.2 hk)
  exact Formula.realize_cardGe.1 this

variable (L 𝒰 M) in
/-- The elementary embedding $M^{\mathcal U} \hookrightarrow (M^{\mathcal U})^{\mathcal U}$ induced
coordinatewise by the diagonal embedding $M \hookrightarrow M^{\mathcal U}$. -/
noncomputable abbrev ultrapowerDiagonalMap :
    (𝒰 : Filter α).Product (fun _ => M) ↪ₑ[L]
      (𝒰 : Filter α).Product fun _ => (𝒰 : Filter α).Product fun _ => M :=
  mapElementaryEmbedding fun _ => diagonalEmbedding L 𝒰 M

/-- If the sets $\psi(M, b_k)$ are all finite, then $\psi(x, J b)$ has no solutions outside the
range of $J : M^{\mathcal U} \hookrightarrow (M^{\mathcal U})^{\mathcal U}$, where $b$ is the class
of the sequence $(b_k)$: finite definable sets do not grow along the diagonal embedding. -/
theorem defSet_subset_range_ultrapowerDiagonalMap {β : Type*} {ψ : L.Formula (Unit ⊕ β)}
    {b : α → β → M} (hfin : ∀ k, (defSet ψ (b k)).Finite) :
    defSet ψ (ultrapowerDiagonalMap L 𝒰 M ∘ fun l =>
        ((fun k => b k l : α → M) : (𝒰 : Filter α).Product fun _ => M)) ⊆
      range (ultrapowerDiagonalMap L 𝒰 M) := by
  intro z hz
  obtain ⟨z, rfl⟩ := exists_coe_eq z
  let δ := diagonalEmbedding L 𝒰 M
  have hv : Sum.elim (fun _ : Unit => ((z : α → _) : (𝒰 : Filter α).Product fun _ => _))
      (ultrapowerDiagonalMap L 𝒰 M ∘ fun l =>
        ((fun k => b k l : α → M) : (𝒰 : Filter α).Product fun _ => M)) =
      fun i => ((Sum.elim (fun _ : Unit => z) (fun l k => δ (b k l)) i : α → _) :
        (𝒰 : Filter α).Product fun _ => _) := by
    funext i; rcases i with _ | _ <;> rfl
  have hz₂ : ψ.Realize fun i =>
      ((Sum.elim (fun _ : Unit => z) (fun l k => δ (b k l)) i :
        α → (𝒰 : Filter α).Product fun _ => M) :
        (𝒰 : Filter α).Product fun _ => (𝒰 : Filter α).Product fun _ => M) := by
    rw [← hv]
    exact hz
  rw [realize_formula_cast] at hz₂
  have hz' : ∀ᶠ k in (𝒰 : Filter α), z k ∈ range δ := hz₂.mono fun k hk => by
    refine image_subset_range δ (defSet ψ (b k)) ?_
    rw [image_defSet_eq_of_finite δ (hfin k), mem_defSet]
    convert hk using 2 with i; rcases i with _ | _ <;> rfl
  refine ⟨((fun k => Function.invFun δ (z k) : α → M) : (𝒰 : Filter α).Product fun _ => M), ?_⟩
  exact (mapElementaryEmbedding_coe _ _).trans
    (coe_eq_coe_iff.2 (hz'.mono fun k hk => Function.invFun_eq hk))

/-- For an infinite structure and Mathlib's non-principal ultrafilter `hyperfilter ℕ` on
$\mathbb{N}$, the embedding $M^{\mathcal U} \hookrightarrow (M^{\mathcal U})^{\mathcal U}$ induced
by the diagonal embedding is not surjective. -/
theorem ultrapowerDiagonalMap_not_surjective [Infinite M] :
    ¬ Function.Surjective (ultrapowerDiagonalMap L (hyperfilter ℕ) M) := by
  intro hJ
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ ∉ range (diagonalEmbedding L (hyperfilter ℕ) M) := by
    by_contra! h'
    exact diagonalEmbedding_not_surjective (L := L) (M := M) h'
  obtain ⟨x, hx⟩ := hJ ((fun _ => n₀ : ℕ → _) : (hyperfilter ℕ : Filter ℕ).Product fun _ => _)
  obtain ⟨x, rfl⟩ := exists_coe_eq x
  rw [mapElementaryEmbedding_coe] at hx
  obtain ⟨k, hk⟩ := (coe_eq_coe_iff.1 hx).exists
  exact hn₀ ⟨x k, hk⟩

end Ultrapower

/-! ### Uniform finiteness -/

section UniformFiniteness

variable {L : Language.{0, 0}}

namespace Theory

variable {T : L.Theory}

/-- **Uniform finiteness** (Ramsey, REU 2010, Lemma 6.8): if `T` has no Vaughtian pairs, then for
every model `M` of `T` and every formula $\psi(x, \bar y)$ there is a bound $k$ on the sizes of the
finite sets $\psi(M, b)$. -/
theorem exists_card_bound_of_not_hasVaughtianPair (hT : ¬ T.HasVaughtianPair)
    (M : Type) [L.Structure M] [M ⊨ T] {m : ℕ} (ψ : L.Formula (Unit ⊕ Fin m)) :
    ∃ k : ℕ, ∀ b : Fin m → M, (defSet ψ b).Finite → (defSet ψ b).ncard ≤ k := by
  rcases finite_or_infinite M with hM | hM
  · exact ⟨Nat.card M, fun b _ => Set.ncard_le_card _⟩
  by_contra! h
  choose b hbfin hbcard using h
  let 𝒰 := hyperfilter ℕ
  let δ := diagonalEmbedding L 𝒰 M
  let J := ultrapowerDiagonalMap L 𝒰 M
  have hA : (𝒰 : Filter ℕ).Product (fun _ => M) ⊨ T := δ.elementarilyEquivalent.theory_model
  have hB := J.elementarilyEquivalent.theory_model (T := T)
  refine hT ⟨_, _, inferInstance, inferInstance, hA, hB, J, m, ψ,
    fun l => ((fun k => b k l : ℕ → M) : (𝒰 : Filter ℕ).Product fun _ => M),
    ultrapowerDiagonalMap_not_surjective, infinite_defSet_ultrapower ψ _ fun r => ?_,
    defSet_subset_range_ultrapowerDiagonalMap hbfin⟩
  refine ((Nat.cofinite_eq_atTop ▸ eventually_ge_atTop r : ∀ᶠ k in cofinite, r ≤ k).filter_mono
    hyperfilter_le_cofinite).mono fun k hk => ?_
  rw [← (hbfin k).cast_ncard_eq]
  exact_mod_cast hk.trans (hbcard k).le

/-- If `T` has no Vaughtian pairs, then for every model `M` of `T` and every formula
$\psi(x, \bar y)$ there is $k$ such that every set $\psi(M, b)$ with more than $k$ elements is
infinite. -/
theorem exists_infinite_of_lt_encard_of_not_hasVaughtianPair (hT : ¬ T.HasVaughtianPair)
    (M : Type) [L.Structure M] [M ⊨ T] {m : ℕ} (ψ : L.Formula (Unit ⊕ Fin m)) :
    ∃ k : ℕ, ∀ b : Fin m → M, (k : ℕ∞) < (defSet ψ b).encard → (defSet ψ b).Infinite := by
  obtain ⟨k, hk⟩ := exists_card_bound_of_not_hasVaughtianPair hT M ψ
  refine ⟨k, fun b hb hfin => ?_⟩
  rw [← hfin.cast_ncard_eq] at hb
  exact (hk b hfin).not_gt (by exact_mod_cast hb)

end Theory

end UniformFiniteness

/-! ### Strong minimality -/

section StronglyMinimal

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n m : ℕ}

omit [L.Structure M] in
private theorem defSet_relabel_castAdd {N : Type*} [L.Structure N] (φ : L.Formula (Unit ⊕ Fin n))
    (a : Fin n → N) (b : Fin m → N) :
    defSet (φ.relabel (Sum.map id (Fin.castAdd m))) (Fin.append a b) = defSet φ a :=
  Set.ext fun x => by
    have hv : Sum.elim (fun _ : Unit => x) (Fin.append a b) ∘ Sum.map id (Fin.castAdd m) =
        Sum.elim (fun _ : Unit => x) a := by
      funext i; rcases i with _ | _ <;> simp
    simp only [mem_defSet, Formula.realize_relabel, hv]

omit [L.Structure M] in
private theorem defSet_relabel_natAdd {N : Type*} [L.Structure N] (ψ : L.Formula (Unit ⊕ Fin m))
    (a : Fin n → N) (b : Fin m → N) :
    defSet (ψ.relabel (Sum.map id (Fin.natAdd n))) (Fin.append a b) = defSet ψ b :=
  Set.ext fun x => by
    have hv : Sum.elim (fun _ : Unit => x) (Fin.append a b) ∘ Sum.map id (Fin.natAdd n) =
        Sum.elim (fun _ : Unit => x) b := by
      funext i; rcases i with _ | _ <;> simp
    simp only [mem_defSet, Formula.realize_relabel, hv]

omit [L.Structure M] in
/-- `φ(x, a) ∧ ψ(x, b)` as one formula with the parameters `Fin.append a b`. -/
private theorem defSet_inter_eq {N : Type*} [L.Structure N] (φ : L.Formula (Unit ⊕ Fin n))
    (ψ : L.Formula (Unit ⊕ Fin m)) (a : Fin n → N) (b : Fin m → N) :
    defSet (φ.relabel (Sum.map id (Fin.castAdd m)) ⊓ ψ.relabel (Sum.map id (Fin.natAdd n)))
      (Fin.append a b) = defSet φ a ∩ defSet ψ b := by
  rw [defSet_inf, defSet_relabel_castAdd, defSet_relabel_natAdd]

omit [L.Structure M] in
/-- `φ(x, a) ∧ ¬ψ(x, b)` as one formula with the parameters `Fin.append a b`. -/
private theorem defSet_sdiff_eq {N : Type*} [L.Structure N] (φ : L.Formula (Unit ⊕ Fin n))
    (ψ : L.Formula (Unit ⊕ Fin m)) (a : Fin n → N) (b : Fin m → N) :
    defSet (φ.relabel (Sum.map id (Fin.castAdd m)) ⊓ (ψ.relabel (Sum.map id (Fin.natAdd n))).not)
      (Fin.append a b) = defSet φ a \ defSet ψ b := by
  rw [defSet_inf, defSet_not, defSet_relabel_castAdd, defSet_relabel_natAdd, Set.sdiff_eq]

variable {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M}

/-- **Strong minimality from minimality in an ultrapower.** If $\varphi(x, a)$ is minimal in the
ultrapower $M^{\mathcal U}$ of `M` by Mathlib's non-principal ultrafilter `hyperfilter ℕ`, then it
is strongly minimal in `M` (in the uniform sense of `IsStronglyMinimalFormula`). -/
theorem isStronglyMinimalFormula_of_isMinimalFormula_ultrapower [Nonempty M]
    (h : IsMinimalFormula φ (diagonalEmbedding L (hyperfilter ℕ) M ∘ a)) :
    IsStronglyMinimalFormula φ a := by
  rw [isStronglyMinimalFormula_iff_encard]
  refine ⟨(infinite_defSet_comp_iff _).1 h.1, fun m ψ => ?_⟩
  by_contra! hk
  choose b hb₁ hb₂ using hk
  let B : Fin m → (hyperfilter ℕ : Filter ℕ).Product fun _ => M :=
    fun l => ((fun k => b k l : ℕ → M) : (hyperfilter ℕ : Filter ℕ).Product fun _ => M)
  have hc : (fun i => ((fun k => Fin.append a (b k) i : ℕ → M) :
      (hyperfilter ℕ : Filter ℕ).Product fun _ => M)) =
      Fin.append (diagonalEmbedding L (hyperfilter ℕ) M ∘ a) B := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact congrArg (fun f : ℕ → M => (f : (hyperfilter ℕ : Filter ℕ).Product fun _ => M))
        (funext fun k => Fin.append_left a (b k) j)
    · rw [Fin.append_right]
      exact congrArg (fun f : ℕ → M => (f : (hyperfilter ℕ : Filter ℕ).Product fun _ => M))
        (funext fun k => Fin.append_right a (b k) j)
  -- for each `r`, eventually `r ≤ k`, and the `k`-th coordinate set has more than `k` elements
  have hev : ∀ (s : ℕ → Set M), (∀ k : ℕ, (k : ℕ∞) < (s k).encard) → ∀ r : ℕ,
      ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), (r : ℕ∞) ≤ (s k).encard := fun s hs r =>
    ((Nat.cofinite_eq_atTop ▸ eventually_ge_atTop r : ∀ᶠ k in cofinite, r ≤ k).filter_mono
      hyperfilter_le_cofinite).mono fun k hk => (Nat.cast_le.2 hk).trans (hs k).le
  have h₁ : (defSet φ (diagonalEmbedding L (hyperfilter ℕ) M ∘ a) ∩ defSet ψ B).Infinite := by
    rw [← defSet_inter_eq, ← hc]
    exact infinite_defSet_ultrapower _ (fun i k => Fin.append a (b k) i)
      (hev _ fun k => (defSet_inter_eq φ ψ a (b k)).symm ▸ hb₁ k)
  have h₂ : (defSet φ (diagonalEmbedding L (hyperfilter ℕ) M ∘ a) \ defSet ψ B).Infinite := by
    rw [← defSet_sdiff_eq, ← hc]
    exact infinite_defSet_ultrapower _ (fun i k => Fin.append a (b k) i)
      (hev _ fun k => (defSet_sdiff_eq φ ψ a (b k)).symm ▸ hb₂ k)
  exact (h.2 m ψ B).elim h₁ h₂

/-- **Strong minimality is minimality in every elementary extension** (Ramsey's definition, just
before Def. 6.2): $\varphi(x, a)$ is strongly minimal in the uniform sense of
`IsStronglyMinimalFormula` iff it is minimal in every elementary extension of `M` in the same
universe. -/
theorem isStronglyMinimalFormula_iff :
    IsStronglyMinimalFormula φ a ↔
      ∀ (N : Type w) [L.Structure N] (j : M ↪ₑ[L] N), IsMinimalFormula φ (j ∘ a) := by
  refine ⟨fun h N _ j => h.isMinimalFormula_comp j, fun h => ?_⟩
  obtain ⟨x, -⟩ := (h M (ElementaryEmbedding.refl L M)).1.nonempty
  have : Nonempty M := ⟨x⟩
  exact isStronglyMinimalFormula_of_isMinimalFormula_ultrapower (h _ _)

end StronglyMinimal

/-- **Minimal formulas are strongly minimal** without Vaughtian pairs (Ramsey, REU 2010,
Theorem 6.9): if `T` has no Vaughtian pairs and $\varphi(x, a)$ is minimal in a model `M` of `T`,
then it is strongly minimal, with a uniform bound on the finite sides for each formula
$\psi(x, \bar z)$. -/
theorem IsMinimalFormula.isStronglyMinimalFormula {L : Language.{0, 0}} {T : L.Theory}
    (hT : ¬ T.HasVaughtianPair) {M : Type} [L.Structure M] [M ⊨ T] {n : ℕ}
    {φ : L.Formula (Unit ⊕ Fin n)} {a : Fin n → M} (h : IsMinimalFormula φ a) :
    IsStronglyMinimalFormula φ a := by
  refine ⟨h.1, fun m ψ => ?_⟩
  obtain ⟨k₁, hk₁⟩ := Theory.exists_card_bound_of_not_hasVaughtianPair hT M
    (φ.relabel (Sum.map id (Fin.castAdd m)) ⊓ ψ.relabel (Sum.map id (Fin.natAdd n)))
  obtain ⟨k₂, hk₂⟩ := Theory.exists_card_bound_of_not_hasVaughtianPair hT M
    (φ.relabel (Sum.map id (Fin.castAdd m)) ⊓ (ψ.relabel (Sum.map id (Fin.natAdd n))).not)
  refine ⟨max k₁ k₂, fun b => (h.2 m ψ b).imp (fun hb => ⟨hb, ?_⟩) (fun hb => ⟨hb, ?_⟩)⟩
  · have := hk₁ (Fin.append a b) (by rwa [defSet_inter_eq])
    rw [defSet_inter_eq] at this
    exact this.trans (le_max_left _ _)
  · have := hk₂ (Fin.append a b) (by rwa [defSet_sdiff_eq])
    rw [defSet_sdiff_eq] at this
    exact this.trans (le_max_right _ _)

end FirstOrder.Language
