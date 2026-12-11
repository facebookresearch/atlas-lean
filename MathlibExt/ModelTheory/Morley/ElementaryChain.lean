/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Unions of elementary chains

This file develops unions of chains of elementary embeddings, the engine behind transfinite
constructions of models.

## Main results

* `FirstOrder.Language.realize_boundedFormula_comp_of_cover`: the **Tarski–Vaught elementary
  chain theorem**: if `P` is covered by compatible embeddings from a directed system of
  elementary embeddings, then each of these embeddings is elementary
  (`FirstOrder.Language.elementaryEmbeddingOfCover`). In particular
  `FirstOrder.Language.DirectLimit.ofElementary` is the elementary embedding of a stage into the
  direct limit, and `FirstOrder.Language.DirectLimit.equivOfCover` identifies any covered structure
  with the direct limit.
* `FirstOrder.Language.ElementaryChain`: chains of elementary embeddings indexed by a preorder,
  with `ElementaryChain.IsUnion` (a structure covered by compatible maps from the stages),
  `IsUnion.toElementaryEmbedding`, the direct limit `ElementaryChain.Limit` and
  `IsUnion.equivLimit`.
* `FirstOrder.Language.ElementaryChain.ofNat`: the chain obtained from a sequence of elementary
  embeddings `M n ↪ₑ[L] M (n + 1)`.
* `FirstOrder.Language.ElementaryChain.TransfiniteSpec.build`: transfinite chains over a
  well-order, built from a starting structure and a successor step, taking unions at limit stages
  (`TransfiniteSpec.build_isContinuous`, `TransfiniteSpec.buildSuccEquiv_step`,
  `TransfiniteSpec.buildStartEquiv`), together with the union of the whole chain
  (`TransfiniteSpec.isUnion_limit`). All stages are realized as subsets of one ambient type, so the
  construction needs a cardinal $\kappa$ bounding every stage.
* `FirstOrder.Language.ElementaryChain.InvariantSpec`: the same construction when the step is
  only given on structures satisfying an invariant, with `InvariantSpec.build_inv`: an invariant
  transported by isomorphisms and surviving the unions at limit stages holds at every stage.
* Cardinality: `IsUnion.lift_card_le`, `IsUnion.lift_card_le_of_le` and, for chains of proper
  extensions, `IsUnion.lift_card_index_le`.
* `IsUnion.exists_subset_range_of_countable`: for chains indexed by a linear order of
  uncountable cofinality (such as $\omega_1$, see `Ordinal.aleph0_lt_cof_omega_one_toType`), every
  countable subset of the union lies in a single stage.
* `IsUnion.mem_range_of_realize` and `IsContinuous.mem_range_of_realize`: a formula with
  parameters that gets no new solutions in the later stages of a directed chain gets no new
  solutions in the union; for a continuous chain over a well-order it suffices that it gets no
  new solutions at the successor steps.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., §3.1 (elementary chains).
* D. Marker, *Model Theory: An Introduction*, Springer GTM 217 (2002), §2.3 (elementary chains).
* N. Ramsey, *Morley's Categoricity Theorem*, UChicago VIGRE REU (2010), Section 4.
-/

universe u v w w'

@[expose] public section

open Set Cardinal

namespace Order

/-- Every element of a linear order is minimal, a successor, or a successor limit. -/
theorem isMin_or_exists_covBy_or_isSuccLimit {α : Type*} [LinearOrder α] (a : α) :
    IsMin a ∨ (∃ b, b ⋖ a) ∨ IsSuccLimit a := by
  by_cases ha : IsSuccLimit a
  · exact Or.inr (Or.inr ha)
  · rcases not_isSuccLimit_iff.1 ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [IsSuccPrelimit] using h))

/-- In a linear order of uncountable cofinality, every countable set is bounded above. -/
theorem bddAbove_of_countable_of_aleph0_lt_cof {α : Type*} [LinearOrder α]
    (hα : ℵ₀ < cof α) {s : Set α} (hs : s.Countable) : BddAbove s := by
  have hcof : ¬ IsCofinal s := fun h => ((cof_le h).trans hs.le_aleph0 |>.trans_lt hα).false
  simp only [IsCofinal, not_forall, not_exists, not_and] at hcof
  obtain ⟨x, hx⟩ := hcof
  exact ⟨x, fun y hy => (lt_of_not_ge (hx y hy)).le⟩

end Order

namespace Ordinal

/-- $\omega_1$ has uncountable cofinality. -/
theorem aleph0_lt_cof_omega_one_toType : ℵ₀ < Order.cof (omega 1).ToType := by
  rw [cof_toType, Cardinal.cof_omega_one]
  exact aleph0_lt_aleph_one

/-- $\omega_1$ has no maximal element. -/
theorem noMaxOrder_omega_one_toType : NoMaxOrder (omega 1).ToType :=
  isSuccPrelimit_type_lt_iff.1 (by
    rw [type_toType]
    exact (Cardinal.isSuccLimit_omega 1).isSuccPrelimit)

end Ordinal


namespace FirstOrder.Language

open Structure CategoryTheory

variable {L : Language.{u, v}}

section Cocone

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
variable {G : ι → Type*} [∀ i, L.Structure (G i)]
variable (f : ∀ i j, i ≤ j → G i ↪[L] G j)
variable {P : Type*} [L.Structure P] (g : ∀ i, G i ↪[L] P)

/-- **Tarski–Vaught elementary chain theorem**, bounded-formula form: if `P` is covered by
compatible embeddings `g i` from a directed system of elementary embeddings `f`, then each `g i`
preserves and reflects every bounded formula. -/
theorem realize_boundedFormula_comp_of_cover
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x)
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (i : ι) (v : α → G i) (xs : Fin n → G i) :
    φ.Realize (g i ∘ v) (g i ∘ xs) ↔ φ.Realize v xs := by
  induction φ generalizing i with
  | falsum => rfl
  | equal t₁ t₂ =>
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.realize_embedding (g i)
  | rel R ts =>
    exact (BoundedFormula.IsAtomic.rel R ts).isQF.realize_embedding (g i)
  | imp φ ψ ihφ ihψ => simp only [BoundedFormula.realize_imp, ihφ, ihψ]
  | all θ ih =>
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h b
      have := h (g i b)
      rwa [← Fin.comp_snoc, ih] at this
    · intro h a
      obtain ⟨j, y, rfl⟩ := hcover a
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      let e : G i ↪ₑ[L] G k := ⟨f i k hik, fun n φ x => hf i k hik φ x⟩
      have hk : (∀' θ).Realize (e ∘ v) (e ∘ xs) := by
        rw [e.map_boundedFormula]; exact h
      rw [BoundedFormula.realize_all] at hk
      have := (ih k (e ∘ v) (Fin.snoc (e ∘ xs) (f j k hjk y))).2 (hk _)
      have h1 : (g k : G k → P) ∘ e ∘ v = g i ∘ v := by
        funext x; exact hg i k hik (v x)
      have h2 : (g k : G k → P) ∘ Fin.snoc (e ∘ xs) (f j k hjk y) =
          Fin.snoc (g i ∘ xs) (g j y) := by
        rw [Fin.comp_snoc]; congr 1
        · funext x; exact hg i k hik (xs x)
        · exact hg j k hjk y
      rwa [h1, h2] at this

/-- **Tarski–Vaught elementary chain theorem**, formula form: if `P` is covered by compatible
embeddings `g i` from a directed system of elementary embeddings `f`, then each `g i` preserves
and reflects every formula. -/
theorem realize_formula_comp_of_cover
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x)
    {α : Type*} (φ : L.Formula α) (i : ι) (x : α → G i) :
    φ.Realize (g i ∘ x) ↔ φ.Realize x := by
  rw [Formula.Realize, Formula.Realize,
    ← realize_boundedFormula_comp_of_cover f g hf hg hcover φ i x default,
    Unique.eq_default (g i ∘ default)]

/-- In a structure `P` covered by compatible embeddings from a directed system of elementary
embeddings, each of these embeddings is elementary (Tarski–Vaught elementary chain theorem). -/
def elementaryEmbeddingOfCover
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x) (i : ι) : G i ↪ₑ[L] P :=
  ⟨g i, fun _ φ x => realize_formula_comp_of_cover f g hf hg hcover φ i x⟩

@[simp]
theorem coe_elementaryEmbeddingOfCover
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x)
    (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x) (i : ι) :
    ⇑(elementaryEmbeddingOfCover f g hf hg hcover i) = g i := rfl

namespace DirectLimit

variable [DirectedSystem G fun i j h => f i j h] [Nonempty ι]

/-- If all maps of a directed system are elementary, so are the canonical maps into its direct
limit (Tarski–Vaught elementary chain theorem). -/
noncomputable def ofElementary
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x) (i : ι) : G i ↪ₑ[L] DirectLimit G f :=
  elementaryEmbeddingOfCover f (DirectLimit.of L ι G f) hf (fun _ _ _ _ => DirectLimit.of_f)
    DirectLimit.exists_of i

@[simp]
theorem ofElementary_apply
    (hf : ∀ i j (h : i ≤ j) {n} (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j h ∘ x) ↔ φ.Realize x) (i : ι) (x : G i) :
    ofElementary f hf i x = DirectLimit.of L ι G f i x := rfl

/-- Every finite tuple of the direct limit of a system over a nonempty directed order comes from a
single stage. -/
theorem exists_comp_eq {α : Type*} [Finite α] (x : α → DirectLimit G f) :
    ∃ i, ∃ y : α → G i, DirectLimit.of L ι G f i ∘ y = x := by
  obtain ⟨i, y, rfl⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f x
  exact ⟨i, y, rfl⟩

/-- A structure `P` with compatible embeddings from the stages whose ranges cover `P` is
isomorphic to the direct limit. -/
noncomputable def equivOfCover (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x) : DirectLimit G f ≃[L] P :=
  letI F := DirectLimit.lift L ι G f g hg
  { toEquiv := Equiv.ofBijective F ⟨F.injective, fun x => by
        obtain ⟨i, y, rfl⟩ := hcover x
        exact ⟨_, DirectLimit.lift_of g hg y⟩⟩
    map_fun' := F.map_fun'
    map_rel' := F.map_rel' }

theorem equivOfCover_of (hg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hcover : ∀ x : P, ∃ i y, g i y = x) (i : ι) (x : G i) :
    equivOfCover f g hg hcover (DirectLimit.of L ι G f i x) = g i x :=
  DirectLimit.lift_of g hg x

end DirectLimit

end Cocone

variable (L) in
/-- A chain of elementary embeddings indexed by a preorder `ι`: bundled structures `obj i` with
elementary embeddings `map i j : obj i ↪ₑ[L] obj j` for $i \le j$, satisfying the laws of a
directed system. -/
structure ElementaryChain (ι : Type*) [Preorder ι] where
  /-- The structure at stage `i`. -/
  obj : ι → Bundled.{w} L.Structure
  /-- The elementary embedding from stage `i` to stage $j \ge i$. -/
  map : ∀ i j, i ≤ j → obj i ↪ₑ[L] obj j
  /-- The map from a stage to itself is the identity. -/
  map_self : ∀ i x, map i i le_rfl x = x
  /-- The maps compose. -/
  map_map : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x,
    map j k hjk (map i j hij x) = map i k (hij.trans hjk) x

namespace ElementaryChain

section Basic

variable {ι : Type*} [Preorder ι] (C : ElementaryChain.{u, v, w} L ι)

/-- The maps of an elementary chain as first-order embeddings. -/
def emb (i j : ι) (h : i ≤ j) : C.obj i ↪[L] C.obj j := (C.map i j h).toEmbedding

@[simp]
theorem emb_apply (i j : ι) (h : i ≤ j) (x : C.obj i) : C.emb i j h x = C.map i j h x := rfl

instance directedSystem : DirectedSystem (fun i => C.obj i) fun i j h => C.emb i j h where
  map_self i x := C.map_self i x
  map_map _ _ _ hij hjk x := C.map_map _ _ _ hij hjk x

theorem map_injective (i j : ι) (h : i ≤ j) : Function.Injective (C.map i j h) :=
  (C.map i j h).injective

/-- A structure `P` with compatible embeddings `g i : C.obj i ↪[L] P` whose ranges cover `P`:
for a directed index, `P` is isomorphic to the direct limit (`IsUnion.equivLimit`). -/
structure IsUnion {P : Type*} [L.Structure P] (g : ∀ i, C.obj i ↪[L] P) : Prop where
  /-- The maps into `P` are compatible with the chain. -/
  compat : ∀ i j (h : i ≤ j) x, g j (C.map i j h x) = g i x
  /-- The ranges of the maps cover `P`. -/
  cover : ∀ x : P, ∃ i y, g i y = x

variable {C}
variable {P : Type*} [L.Structure P] {g : ∀ i, C.obj i ↪[L] P}

/-- **Tarski–Vaught elementary chain theorem** (Chang–Keisler, Thm. 3.1.9; Marker,
Prop. 2.3.11): the union of an elementary chain indexed by a directed order is an elementary
extension of every stage. This is `elementaryEmbeddingOfCover` for the maps of the chain. -/
def IsUnion.toElementaryEmbedding [IsDirectedOrder ι] (hg : C.IsUnion g) (i : ι) :
    C.obj i ↪ₑ[L] P :=
  elementaryEmbeddingOfCover C.emb g (fun i j h _ φ x => (C.map i j h).map_formula φ x)
    hg.compat hg.cover i

@[simp]
theorem IsUnion.toElementaryEmbedding_apply [IsDirectedOrder ι] (hg : C.IsUnion g) (i : ι)
    (x : C.obj i) : hg.toElementaryEmbedding i x = g i x := rfl

/-- If the chain is indexed by a nonempty directed order, every finite tuple of the union comes
from a single stage. -/
theorem IsUnion.exists_comp_eq [IsDirectedOrder ι] [Nonempty ι] (hg : C.IsUnion g) {α : Type*}
    [Finite α] (x : α → P) : ∃ i, ∃ y : α → C.obj i, g i ∘ y = x := by
  choose j y hy using fun a => hg.cover (x a)
  obtain ⟨i, hi⟩ := Finite.bddAbove_range j
  refine ⟨i, fun a => C.map (j a) i (hi ⟨a, rfl⟩) (y a), funext fun a => ?_⟩
  simp only [Function.comp_apply, hg.compat, hy]

end Basic

section Limit

variable {ι : Type*} [Preorder ι] (C : ElementaryChain.{u, v, w} L ι) [IsDirectedOrder ι]
  [Nonempty ι]

/-- The direct limit of an elementary chain: its union. -/
abbrev Limit : Type _ := DirectLimit (fun i => C.obj i) C.emb

/-- The canonical maps into the direct limit form a union in the sense of `IsUnion`. -/
theorem isUnion_limit : C.IsUnion (DirectLimit.of L ι (fun i => C.obj i) C.emb) where
  compat _ _ _ _ := DirectLimit.of_f
  cover := DirectLimit.exists_of

/-- The elementary embedding of a stage into the direct limit of an elementary chain. -/
noncomputable def toLimit (i : ι) : C.obj i ↪ₑ[L] C.Limit :=
  C.isUnion_limit.toElementaryEmbedding i

@[simp]
theorem toLimit_apply (i : ι) (x : C.obj i) :
    C.toLimit i x = DirectLimit.of L ι (fun i => C.obj i) C.emb i x := rfl

theorem toLimit_map (i j : ι) (h : i ≤ j) (x : C.obj i) :
    C.toLimit j (C.map i j h x) = C.toLimit i x := DirectLimit.of_f

variable {C}
variable {P : Type*} [L.Structure P] {g : ∀ i, C.obj i ↪[L] P}

/-- For a directed index, a union in the sense of `IsUnion` is isomorphic to the direct limit,
compatibly with the maps from the stages. This is `DirectLimit.equivOfCover` for the maps of the
chain. -/
noncomputable def IsUnion.equivLimit (hg : C.IsUnion g) : C.Limit ≃[L] P :=
  DirectLimit.equivOfCover C.emb g hg.compat hg.cover

theorem IsUnion.equivLimit_toLimit (hg : C.IsUnion g) (i : ι) (x : C.obj i) :
    hg.equivLimit (C.toLimit i x) = g i x :=
  DirectLimit.equivOfCover_of C.emb g hg.compat hg.cover i x

/-- Two unions of the same elementary chain indexed by a directed order are isomorphic,
compatibly with the maps from the stages. -/
noncomputable def IsUnion.equiv {Q : Type*} [L.Structure Q] {g' : ∀ i, C.obj i ↪[L] Q}
    (hg : C.IsUnion g) (hg' : C.IsUnion g') : P ≃[L] Q :=
  hg'.equivLimit.comp hg.equivLimit.symm

theorem IsUnion.equiv_apply {Q : Type*} [L.Structure Q] {g' : ∀ i, C.obj i ↪[L] Q}
    (hg : C.IsUnion g) (hg' : C.IsUnion g') (i : ι) (x : C.obj i) :
    hg.equiv hg' (g i x) = g' i x := by
  rw [IsUnion.equiv, Equiv.comp_apply, ← hg.equivLimit_toLimit, Equiv.symm_apply_apply,
    hg'.equivLimit_toLimit]

end Limit

section Restrict

variable {ι : Type*} [Preorder ι] {κ : Type*} [Preorder κ]

/-- The restriction of an elementary chain along a monotone map of index types. -/
def comp (C : ElementaryChain.{u, v, w} L ι) (f : κ →o ι) : ElementaryChain.{u, v, w} L κ where
  obj i := C.obj (f i)
  map i j h := C.map (f i) (f j) (f.monotone h)
  map_self i x := C.map_self (f i) x
  map_map _ _ _ _ _ x := C.map_map _ _ _ _ _ x

/-- An elementary chain is *continuous* if at every successor-limit index `i`, the stage `i` is
the union of the earlier stages. -/
def IsContinuous (C : ElementaryChain.{u, v, w} L ι) : Prop :=
  ∀ i, Order.IsSuccLimit i → ∀ x : C.obj i, ∃ j, ∃ h : j < i, ∃ y, C.map j i h.le y = x

/-- At a successor-limit index of a continuous chain, the stage is the union of the chain of
earlier stages. -/
theorem IsContinuous.isUnion {C : ElementaryChain.{u, v, w} L ι} (hC : C.IsContinuous) {i : ι}
    (hi : Order.IsSuccLimit i) :
    (C.comp (OrderHom.Subtype.val (· < i))).IsUnion fun j => C.emb j.1 i (le_of_lt j.2) where
  compat _ _ _ x := C.map_map _ _ _ _ _ x
  cover x := by
    obtain ⟨j, hj, y, rfl⟩ := hC i hi x
    exact ⟨⟨j, hj⟩, y, rfl⟩

end Restrict


section Nat

variable (M : ℕ → Bundled.{w} L.Structure) (e : ∀ n, M n ↪ₑ[L] M (n + 1))

theorem natLERec_succ (m n : ℕ) (h : m ≤ n) (x : M m) :
    DirectedSystem.natLERec (fun n => (e n).toEmbedding) m (n + 1) (h.trans n.le_succ) x =
      e n (DirectedSystem.natLERec (fun n => (e n).toEmbedding) m n h x) := by
  simp only [DirectedSystem.coe_natLERec]
  rw [Nat.leRecOn_succ h]
  rfl

theorem realize_natLERec (m n : ℕ) (h : m ≤ n) {k : ℕ} (φ : L.Formula (Fin k))
    (x : Fin k → M m) :
    φ.Realize (DirectedSystem.natLERec (fun n => (e n).toEmbedding) m n h ∘ x) ↔ φ.Realize x := by
  induction n, h using Nat.le_induction with
  | base =>
    have : (DirectedSystem.natLERec (fun n => (e n).toEmbedding) m m le_rfl : M m → M m) = id :=
      funext fun y =>
        (DirectedSystem.natLERec.directedSystem (fun n => (e n).toEmbedding)).map_self y
    rw [this, Function.id_comp]
  | succ n hmn ih =>
    have : (DirectedSystem.natLERec (fun n => (e n).toEmbedding) m (n + 1) (hmn.trans n.le_succ) :
        M m → M (n + 1)) = e n ∘ DirectedSystem.natLERec (fun n => (e n).toEmbedding) m n hmn :=
      funext fun y => natLERec_succ M e m n hmn y
    rw [this, Function.comp_assoc, (e n).map_formula, ih]

/-- The elementary chain indexed by $\mathbb{N}$ whose maps are the composites of the elementary
embeddings `e n : M n ↪ₑ[L] M (n + 1)`. -/
noncomputable def ofNat (M : ℕ → Bundled.{w} L.Structure) (e : ∀ n, M n ↪ₑ[L] M (n + 1)) :
    ElementaryChain L ℕ where
  obj := M
  map m n h := ⟨DirectedSystem.natLERec (fun n => (e n).toEmbedding) m n h,
    fun _ φ x => realize_natLERec M e m n h φ x⟩
  map_self _ x := (DirectedSystem.natLERec.directedSystem (fun n => (e n).toEmbedding)).map_self x
  map_map _ _ _ hij hjk x :=
    (DirectedSystem.natLERec.directedSystem (fun n => (e n).toEmbedding)).map_map hij hjk x

@[simp]
theorem ofNat_obj (n : ℕ) : (ofNat M e).obj n = M n := rfl

theorem ofNat_map_succ (n : ℕ) (x : M n) : (ofNat M e).map n (n + 1) n.le_succ x = e n x := by
  change DirectedSystem.natLERec (fun n => (e n).toEmbedding) n (n + 1) (le_rfl.trans n.le_succ) x
    = _
  rw [natLERec_succ M e n n le_rfl x]
  congr 1
  exact (DirectedSystem.natLERec.directedSystem (fun n => (e n).toEmbedding)).map_self x

/-- The chain `ofNat M e` indexed by $\mathbb{N}$ has no limit stages, so it is continuous. -/
theorem ofNat_isContinuous : (ofNat M e).IsContinuous := fun _ hi =>
  (Order.not_isSuccLimit_of_isSuccArchimedean hi).elim

end Nat

section Card

variable {ι : Type w} [Preorder ι] {C : ElementaryChain.{u, v, w} L ι}
variable {P : Type w'} [L.Structure P] {g : ∀ i, C.obj i ↪[L] P}

/-- The union of a chain over `ι` of structures of cardinality $\le \kappa$ has cardinality
$\le |\iota| \cdot \kappa$. -/
theorem IsUnion.lift_card_le (hg : C.IsUnion g) {κ : Cardinal.{w}} (hκ : ∀ i, #(C.obj i) ≤ κ) :
    lift.{w} #P ≤ lift.{w'} (#ι * κ) := by
  have hsurj : Function.Surjective fun x : Σ i, C.obj i => g x.1 x.2 := fun x => by
    obtain ⟨i, y, rfl⟩ := hg.cover x
    exact ⟨⟨i, y⟩, rfl⟩
  refine (lift_mk_le_lift_mk_of_surjective hsurj).trans (lift_le.2 ?_)
  rw [mk_sigma]
  exact (sum_le_sum _ _ hκ).trans (sum_const' ι κ).le

/-- The union of a chain over `ι` of structures of cardinality $\le \kappa$, with `κ` infinite and
$|\iota| \le \kappa$, has cardinality $\le \kappa$. -/
theorem IsUnion.lift_card_le_of_le (hg : C.IsUnion g) {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hι : #ι ≤ κ) (hC : ∀ i, #(C.obj i) ≤ κ) : lift.{w} #P ≤ lift.{w'} κ :=
  (hg.lift_card_le hC).trans (lift_le.2 (mul_le_of_le hκ hι le_rfl))

/-- If every successor step $i \to \operatorname{succ} i$ of a chain over a linear order is
proper (so the order has no maximum: at a maximum $\operatorname{succ} i = i$ and the step is the
identity), its union has cardinality at least $|\iota|$. -/
theorem IsUnion.lift_card_index_le {ι : Type w} [LinearOrder ι] [SuccOrder ι]
    {C : ElementaryChain.{u, v, w} L ι} {g : ∀ i, C.obj i ↪[L] P} (hg : C.IsUnion g)
    (hproper : ∀ i, ¬ Function.Surjective (C.map i (Order.succ i) (Order.le_succ i))) :
    lift.{w'} #ι ≤ lift.{w} #P := by
  choose y hy using fun i => not_forall.1 (hproper i)
  refine lift_mk_le_lift_mk_of_injective (f := fun i => g (Order.succ i) (y i)) ?_
  have key : ∀ i j, i < j → g (Order.succ i) (y i) ≠ g (Order.succ j) (y j) := by
    intro i j hij h
    have hsj : Order.succ i ≤ j := Order.succ_le_of_lt hij
    apply hy j ⟨C.map (Order.succ i) j hsj (y i), (g (Order.succ j)).injective ?_⟩
    rw [hg.compat, hg.compat]
    exact h
  intro i j h
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (key i j hij h).elim
  · rfl
  · exact (key j i hij h.symm).elim

end Card

section Countable

variable {ι : Type*} [LinearOrder ι] {C : ElementaryChain.{u, v, w} L ι}
variable {P : Type*} [L.Structure P] {g : ∀ i, C.obj i ↪[L] P}

/-- For a chain indexed by a linear order of uncountable cofinality (such as $\omega_1$, see
`Ordinal.aleph0_lt_cof_omega_one_toType`), every countable subset of the union lies in the image of
a single stage. -/
theorem IsUnion.exists_subset_range_of_countable (hι : ℵ₀ < Order.cof ι) (hg : C.IsUnion g)
    {t : Set P} (ht : t.Countable) : ∃ i, t ⊆ range (g i) := by
  choose j y hy using hg.cover
  obtain ⟨i, hi⟩ := Order.bddAbove_of_countable_of_aleph0_lt_cof hι (ht.image fun x : P => j x)
  refine ⟨i, fun x hx => ⟨C.map (j x) i (hi ⟨x, hx, rfl⟩) (y x), ?_⟩⟩
  rw [hg.compat, hy]

end Countable


section Preservation

variable {ι : Type*} [Preorder ι] {C : ElementaryChain.{u, v, w} L ι}

theorem realize_sumElim_map {β : Type*} (φ : L.Formula (Unit ⊕ β)) {j k : ι} (h : j ≤ k)
    (y : C.obj j) (b : β → C.obj j) :
    φ.Realize (Sum.elim (fun _ => C.map j k h y) (C.map j k h ∘ b)) ↔
      φ.Realize (Sum.elim (fun _ => y) b) := by
  have : Sum.elim (fun _ => C.map j k h y) (C.map j k h ∘ b) =
      C.map j k h ∘ Sum.elim (fun _ : Unit => y) b := by
    rw [Sum.comp_elim]; rfl
  rw [this, ElementaryEmbedding.map_formula]

variable {P : Type*} [L.Structure P] {g : ∀ i, C.obj i ↪[L] P}

/-- For a chain indexed by a directed order: if a formula $\varphi(x, a)$ with parameters from
stage `i₀` gets no new solutions in any later stage, it gets no new solutions in the union. -/
theorem IsUnion.mem_range_of_realize [IsDirectedOrder ι] (hg : C.IsUnion g) {β : Type*}
    (φ : L.Formula (Unit ⊕ β)) (i₀ : ι) (a : β → C.obj i₀)
    (h : ∀ j (hj : i₀ ≤ j) (z : C.obj j),
      φ.Realize (Sum.elim (fun _ => z) (C.map i₀ j hj ∘ a)) → z ∈ range (C.map i₀ j hj))
    (z : P) (hz : φ.Realize (Sum.elim (fun _ => z) (g i₀ ∘ a))) : z ∈ range (g i₀) := by
  obtain ⟨j, y, rfl⟩ := hg.cover z
  obtain ⟨k, hi₀k, hjk⟩ := directed_of (· ≤ ·) i₀ j
  have e : Sum.elim (fun _ => g j y) (g i₀ ∘ a) =
      hg.toElementaryEmbedding k ∘
        Sum.elim (fun _ : Unit => C.map j k hjk y) (C.map i₀ k hi₀k ∘ a) := by
    rw [Sum.comp_elim]
    congr 1
    · funext _; exact (hg.compat j k hjk y).symm
    · funext x; exact (hg.compat i₀ k hi₀k (a x)).symm
  rw [e, ElementaryEmbedding.map_formula] at hz
  obtain ⟨w, hw⟩ := h k hi₀k _ hz
  exact ⟨w, by rw [← hg.compat i₀ k hi₀k, hw, hg.compat]⟩

/-- In a continuous chain over a well-order, if a formula $\varphi(x, a)$ with parameters from
stage `i₀` gets no new solutions at any successor step $p \lessdot j$ after `i₀` (where the
step may use that stage `p` has no new solutions), it gets no new solutions at any stage after
`i₀`. -/
theorem IsContinuous.mem_range_of_realize {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    {C : ElementaryChain.{u, v, w} L ι} (hC : C.IsContinuous) {β : Type*}
    (φ : L.Formula (Unit ⊕ β)) (i₀ : ι) (a : β → C.obj i₀)
    (hstep : ∀ p j (hpj : p ⋖ j) (hp : i₀ ≤ p),
      (∀ z : C.obj p, φ.Realize (Sum.elim (fun _ => z) (C.map i₀ p hp ∘ a)) →
        z ∈ range (C.map i₀ p hp)) →
      ∀ z : C.obj j, φ.Realize (Sum.elim (fun _ => z) (C.map i₀ j (hp.trans hpj.le) ∘ a)) →
        z ∈ range (C.map p j hpj.le))
    (j : ι) (hj : i₀ ≤ j) (z : C.obj j)
    (hz : φ.Realize (Sum.elim (fun _ => z) (C.map i₀ j hj ∘ a))) :
    z ∈ range (C.map i₀ j hj) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
  rcases hj.lt_or_eq with hlt | rfl
  swap
  · exact ⟨z, C.map_self _ z⟩
  rcases Order.isMin_or_exists_covBy_or_isSuccLimit j with hmin | ⟨p, hp⟩ | hlim
  · exact (hmin.not_lt hlt).elim
  · have hi₀p : i₀ ≤ p := hp.le_of_lt hlt
    obtain ⟨w, rfl⟩ := hstep p j hp hi₀p (ih p hp.lt hi₀p) z hz
    have hw : φ.Realize (Sum.elim (fun _ => w) (C.map i₀ p hi₀p ∘ a)) := by
      rw [← realize_sumElim_map φ hp.le]
      convert hz using 3
      funext x
      exact C.map_map _ _ _ _ _ _
    obtain ⟨v, rfl⟩ := ih p hp.lt hi₀p w hw
    exact ⟨v, (C.map_map _ _ _ _ _ _).symm⟩
  · obtain ⟨j', hj', y, rfl⟩ := hC j hlim z
    have hm : max j' i₀ < j := max_lt hj' hlt
    have hy : φ.Realize (Sum.elim (fun _ => C.map j' (max j' i₀) (le_max_left _ _) y)
        (C.map i₀ (max j' i₀) (le_max_right _ _) ∘ a)) := by
      rw [← realize_sumElim_map φ hm.le]
      convert hz using 3
      · exact C.map_map _ _ _ _ _ _
      · funext x
        exact C.map_map _ _ _ _ _ _
    obtain ⟨v, hv⟩ := ih _ hm (le_max_right _ _) _ hy
    refine ⟨v, ?_⟩
    rw [← C.map_map j' (max j' i₀) j (le_max_left _ _) hm.le, ← hv, C.map_map]

end Preservation

section Transfinite

variable (L) in
/-- The input of a transfinite elementary chain construction over a well-ordered index type `ι`:
a starting structure, a successor step producing an elementary extension of the current stage
(which may depend on the current index), and a cardinal `κ` bounding all stages. -/
structure TransfiniteSpec (ι : Type w) where
  /-- The cardinal bounding every stage. -/
  κ : Cardinal.{w}
  /-- The structure at the minimal stage. -/
  start : Bundled.{w} L.Structure
  /-- The successor step: at index `i`, an elementary extension of the current stage. -/
  step : ι → ∀ N : Bundled.{w} L.Structure, Σ N' : Bundled.{w} L.Structure, N ↪ₑ[L] N'
  /-- The bound is infinite. -/
  aleph0_le : ℵ₀ ≤ κ
  /-- The index type has cardinality at most `κ`. -/
  card_index_le : #ι ≤ κ
  /-- The starting structure has cardinality at most `κ`. -/
  card_start_le : #start ≤ κ
  /-- The step preserves the bound `κ`. -/
  card_step_le : ∀ i (N : Bundled.{w} L.Structure), #N ≤ κ → #(step i N).1 ≤ κ

variable (L) in
/-- The input of a transfinite elementary chain construction with an invariant `Inv`: as
`TransfiniteSpec`, but the successor step need only be given on structures satisfying `Inv`, and
must produce structures satisfying `Inv`. -/
structure InvariantSpec (ι : Type w) where
  /-- The invariant: it holds at the start and is preserved by the step. -/
  Inv : Bundled.{w} L.Structure → Prop
  /-- The cardinal bounding every stage. -/
  κ : Cardinal.{w}
  /-- The structure at the minimal stage. -/
  start : Bundled.{w} L.Structure
  /-- The starting structure satisfies the invariant. -/
  start_inv : Inv start
  /-- The successor step, on structures satisfying the invariant. -/
  step : ι → ∀ N : Bundled.{w} L.Structure, Inv N → Σ N' : Bundled.{w} L.Structure, N ↪ₑ[L] N'
  /-- The step keeps the invariant. -/
  step_inv : ∀ i (N : Bundled.{w} L.Structure) h, Inv (step i N h).1
  /-- The bound is infinite. -/
  aleph0_le : ℵ₀ ≤ κ
  /-- The index type has cardinality at most `κ`. -/
  card_index_le : #ι ≤ κ
  /-- The starting structure has cardinality at most `κ`. -/
  card_start_le : #start ≤ κ
  /-- The step preserves the bound `κ`. -/
  card_step_le : ∀ i (N : Bundled.{w} L.Structure) h, #N ≤ κ → #(step i N h).1 ≤ κ

namespace InvariantSpec

variable {ι : Type w} (I : InvariantSpec L ι)

open scoped Classical in
/-- The specification of the chain of an `InvariantSpec`: the step is the identity on
structures that fail the invariant (by `InvariantSpec.build_inv`, no stage fails it when the
invariant is transported by isomorphisms and survives the unions at limit stages). -/
noncomputable def toTransfiniteSpec : TransfiniteSpec L ι where
  κ := I.κ
  start := I.start
  step i N := if h : I.Inv N then I.step i N h else ⟨N, ElementaryEmbedding.refl L N⟩
  aleph0_le := I.aleph0_le
  card_index_le := I.card_index_le
  card_start_le := I.card_start_le
  card_step_le i N hN := by
    by_cases h : I.Inv N
    · rw [dite_eq_left h]
      exact I.card_step_le i N h hN
    · rw [dite_eq_right h]
      exact hN

theorem toTransfiniteSpec_step (i : ι) (N : Bundled.{w} L.Structure) (h : I.Inv N) :
    I.toTransfiniteSpec.step i N = I.step i N h :=
  dite_eq_left h

end InvariantSpec

end Transfinite


end ElementaryChain

end FirstOrder.Language

end

/-! The construction below is private; its public interface is `TransfiniteSpec.build` and the
lemmas about it. -/

public section

open Set Cardinal

namespace FirstOrder.Language

open Structure CategoryTheory

variable {L : Language.{u, v}}

/-! ### The construction

All stages live inside one ambient type `ι × κ.out`: stage `i` is a subset carrying a structure,
and the maps of the chain are inclusions, so that limit stages are literally unions. -/

variable {A : Type w}

variable (L) in
/-- A stage of the construction: a subset of the ambient type `A` carrying an `L`-structure. -/
private structure Stage (A : Type w) where
  /-- The underlying set of the stage. -/
  carrier : Set A
  /-- The structure on the stage. -/
  str : L.Structure carrier

attribute [instance] Stage.str

/-- A stage as a bundled structure. -/
private abbrev Stage.toBundled (s : Stage L A) : Bundled.{w} L.Structure := ⟨s.carrier, s.str⟩

/-- The structure on the range of a map `φ : N → A` transported from `N`. -/
@[instance_reducible]
private noncomputable def rangeStructure {N : Type w'} [L.Structure N] (φ : N → A) :
    L.Structure (range φ) where
  funMap F xs := rangeFactorization φ
    (funMap F (Function.surjInv rangeFactorization_surjective ∘ xs))
  RelMap R xs := RelMap R (Function.surjInv rangeFactorization_surjective ∘ xs)

/-- For injective `φ`, `rangeFactorization φ` is an isomorphism onto `range φ` with
`rangeStructure φ`. -/
private noncomputable def rangeEquiv {N : Type w'} [L.Structure N] (φ : N → A)
    (hφ : Function.Injective φ) :
    @Language.Equiv L N (range φ) _ (rangeStructure φ) :=
  letI := rangeStructure (L := L) φ
  have hinv : Function.surjInv rangeFactorization_surjective ∘ rangeFactorization φ = id :=
    funext (Function.leftInverse_surjInv
      ⟨fun a b h => hφ (congrArg Subtype.val h), rangeFactorization_surjective⟩)
  { toEquiv := Equiv.ofBijective (rangeFactorization φ)
      ⟨fun a b h => hφ (congrArg Subtype.val h), rangeFactorization_surjective⟩
    map_fun' := fun F x => by
      change _ = rangeFactorization φ (funMap F (_ ∘ rangeFactorization φ ∘ x))
      rw [← Function.comp_assoc, hinv, Function.id_comp]; rfl
    map_rel' := fun R x => by
      change RelMap R (_ ∘ rangeFactorization φ ∘ x) ↔ _
      rw [← Function.comp_assoc, hinv, Function.id_comp] }

private theorem rangeEquiv_apply {N : Type w'} [L.Structure N] (φ : N → A)
    (hφ : Function.Injective φ) (x : N) :
    ((rangeEquiv (L := L) φ hφ x : range φ) : A) = φ x := rfl

open scoped Classical in
/-- The function symbols of the union structure. -/
private noncomputable def unionFunMap {J : Type*} [Nonempty J] (T : J → Stage L A)
    {n : ℕ} (F : L.Functions n) (xs : Fin n → ⋃ j, (T j).carrier) : ⋃ j, (T j).carrier :=
  if h : ∃ j, ∀ a, (xs a : A) ∈ (T j).carrier then
    ⟨(@funMap L (T h.choose).carrier (T h.choose).str n F (fun a => ⟨xs a, h.choose_spec a⟩) : A),
      mem_iUnion.2 ⟨_, Subtype.prop _⟩⟩
  else
    match n, xs, h with
    | 0, _, h => (h ⟨Classical.arbitrary J, fun a => a.elim0⟩).elim
    | _ + 1, xs, _ => xs 0

/-- The structure on the union of a family of stages: a function symbol is evaluated in some stage
containing its arguments, and a relation holds if it holds in some stage containing its arguments.
This is the union structure whenever the family is a chain of substructures. -/
@[instance_reducible]
private noncomputable def unionStructure {J : Type*} [Nonempty J] (T : J → Stage L A) :
    L.Structure (⋃ j, (T j).carrier) where
  funMap F xs := unionFunMap T F xs
  RelMap {n} R xs := ∃ j, ∃ h : ∀ a, (xs a : A) ∈ (T j).carrier,
    @RelMap L _ (T j).str n R (fun a => ⟨xs a, h a⟩)

private theorem unionFunMap_eq {J : Type*} [Nonempty J] (T : J → Stage L A)
    {n : ℕ} (F : L.Functions n) (xs : Fin n → ⋃ j, (T j).carrier)
    (h : ∃ j, ∀ a, (xs a : A) ∈ (T j).carrier) :
    (unionFunMap T F xs : A) =
      (@funMap L (T h.choose).carrier (T h.choose).str n F
        (fun a => ⟨xs a, h.choose_spec a⟩) : A) := by
  unfold unionFunMap
  rw [dite_eq_left h]

/-- `s.ElemSub t`: the stage `s` is contained in `t` and the inclusion is elementary. -/
private def Stage.ElemSub (s t : Stage L A) : Prop :=
  ∃ h : s.carrier ⊆ t.carrier, ∀ ⦃n⦄ (φ : L.Formula (Fin n)) (x : Fin n → s.carrier),
    φ.Realize (inclusion h ∘ x) ↔ φ.Realize x

/-- The elementary inclusion of stages. -/
private def Stage.ElemSub.incl {s t : Stage L A} (h : s.ElemSub t) :
    s.carrier ↪ₑ[L] t.carrier :=
  ⟨inclusion h.1, h.2⟩

private theorem Stage.ElemSub.incl_apply {s t : Stage L A} (h : s.ElemSub t) (x : s.carrier) :
    (h.incl x : A) = x := rfl

private theorem Stage.ElemSub.refl (s : Stage L A) : s.ElemSub s :=
  ⟨subset_rfl, fun _ _ _ => Iff.rfl⟩

private theorem Stage.ElemSub.trans {s t r : Stage L A} (h₁ : s.ElemSub t) (h₂ : t.ElemSub r) :
    s.ElemSub r :=
  ⟨h₁.1.trans h₂.1, fun _ φ x => (h₂.incl.comp h₁.incl).map_formula φ x⟩

/-- The union of a family of stages, with `unionStructure`. -/
private noncomputable def unionStage {J : Type*} [Nonempty J] (T : J → Stage L A) : Stage L A :=
  ⟨⋃ j, (T j).carrier, unionStructure T⟩

private theorem unionStage_funMap {J : Type*} [Nonempty J] (T : J → Stage L A) {n : ℕ}
    (F : L.Functions n) (xs : Fin n → (unionStage T).carrier)
    (h : ∃ j, ∀ a, (xs a : A) ∈ (T j).carrier) :
    ((funMap F xs : (unionStage T).carrier) : A) =
      (funMap (L := L) (M := (T h.choose).carrier) F (fun a => ⟨xs a, h.choose_spec a⟩) : A) :=
  unionFunMap_eq T F xs h

private theorem unionStage_relMap {J : Type*} [Nonempty J] (T : J → Stage L A) {n : ℕ}
    (R : L.Relations n) (xs : Fin n → (unionStage T).carrier) :
    RelMap R xs ↔ ∃ j, ∃ h : ∀ a, (xs a : A) ∈ (T j).carrier,
      RelMap (L := L) (M := (T j).carrier) R (fun a => ⟨xs a, h a⟩) := Iff.rfl

private theorem mem_unionStage {J : Type*} [Nonempty J] (T : J → Stage L A) (a : A) :
    a ∈ (unionStage T).carrier ↔ ∃ j, a ∈ (T j).carrier := mem_iUnion

/-- Union of an elementary chain of stages: every stage is an elementary substructure of the
union. -/
private theorem elemSub_unionStage {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (T : J → Stage L A) (hT : ∀ j k, j ≤ k → (T j).ElemSub (T k)) (j : J) :
    (T j).ElemSub (unionStage T) := by
  classical
  have hsub : ∀ j, (T j).carrier ⊆ (unionStage T).carrier := fun j a ha =>
    (mem_unionStage T a).2 ⟨j, ha⟩
  -- The inclusions into the union form an embedding.
  have hfun : ∀ j {n} (F : L.Functions n) (x : Fin n → (T j).carrier),
      ((funMap F (inclusion (hsub j) ∘ x) : (unionStage T).carrier) : A) =
        (funMap F x : (T j).carrier) := by
    intro j n F x
    have hex : ∃ j', ∀ a, ((inclusion (hsub j) ∘ x) a : A) ∈ (T j').carrier :=
      ⟨j, fun a => (x a).2⟩
    rw [unionStage_funMap T F _ hex]
    obtain ⟨k, hjk, hj'k⟩ := directed_of (· ≤ ·) j hex.choose
    have e1 := congrArg Subtype.val ((hT _ _ hjk).incl.toEmbedding.map_fun F x)
    have e2 := congrArg Subtype.val ((hT _ _ hj'k).incl.toEmbedding.map_fun F
      (fun a => (⟨x a, hex.choose_spec a⟩ : (T hex.choose).carrier)))
    simp only [ElementaryEmbedding.coe_toEmbedding, Stage.ElemSub.incl_apply] at e1 e2
    exact e2.trans e1.symm
  have hrel : ∀ j {n} (R : L.Relations n) (x : Fin n → (T j).carrier),
      RelMap R (inclusion (hsub j) ∘ x) ↔ RelMap R x := by
    intro j n R x
    rw [unionStage_relMap]
    constructor
    · rintro ⟨j', hj', h⟩
      obtain ⟨k, hjk, hj'k⟩ := directed_of (· ≤ ·) j j'
      rw [← (hT _ _ hjk).incl.toEmbedding.map_rel R x]
      rw [← (hT _ _ hj'k).incl.toEmbedding.map_rel R (fun a => ⟨_, hj' a⟩)] at h
      exact h
    · intro h
      exact ⟨j, fun a => (x a).2, h⟩
  let g : ∀ j, (T j).carrier ↪[L] (unionStage T).carrier := fun j =>
    { toFun := inclusion (hsub j)
      inj' := inclusion_injective _
      map_fun' := fun F x => Subtype.ext (hfun j F x).symm
      map_rel' := fun R x => hrel j R x }
  refine ⟨hsub j, fun n φ x => ?_⟩
  exact realize_formula_comp_of_cover (fun j k h => (hT j k h).incl.toEmbedding) g
    (fun j k h _ φ x => (hT j k h).incl.map_formula φ x) (fun _ _ _ _ => rfl)
    (fun x => by
      obtain ⟨j, hj⟩ := (mem_unionStage T _).1 x.2
      exact ⟨j, ⟨x, hj⟩, rfl⟩) φ j x

/-- Equal stages are isomorphic. -/
private def Stage.equivOfEq {s t : Stage L A} (h : s = t) : s.carrier ≃[L] t.carrier :=
  h ▸ Language.Equiv.refl L s.carrier

private theorem Stage.equivOfEq_apply {s t : Stage L A} (h : s = t) (x : s.carrier) :
    (Stage.equivOfEq h x : A) = x := by
  subst h; rfl

namespace ElementaryChain.TransfiniteSpec

variable {ι : Type w} [LinearOrder ι] [WellFoundedLT ι] (S : TransfiniteSpec L ι)

/-- The ambient type in which all stages live: one copy of `κ` per index. -/
private abbrev Ambient : Type w := ι × S.κ.out

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem card_ambient : #(Ambient S) ≤ S.κ := by
  rw [mk_prod, lift_id, lift_id, mk_out]
  exact mul_le_of_le S.aleph0_le S.card_index_le le_rfl

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem card_stage (s : Stage L (Ambient S)) : #s.toBundled ≤ S.κ :=
  (mk_set_le _).trans (card_ambient S)

/-- An injection of the starting structure into `κ`. -/
private noncomputable def startInj : S.start ↪ S.κ.out :=
  ((le_def _ _).1 (S.card_start_le.trans (mk_out S.κ).symm.le)).some

/-- An injection of the result of a step into `κ`. -/
private noncomputable def stepInj (p : ι) (s : Stage L (Ambient S)) :
    (S.step p s.toBundled).1 ↪ S.κ.out :=
  ((le_def _ _).1 ((S.card_step_le p _ (card_stage S s)).trans (mk_out S.κ).symm.le)).some

/-- The minimal stage: a copy of the starting structure in the `i`-th slot. -/
private noncomputable def startStage (i : ι) : Stage L (Ambient S) :=
  ⟨range fun x : S.start => (i, startInj S x), rangeStructure _⟩

/-- The map realizing the step at `p` inside the ambient type: points of the old stage stay
where they are, new points go to the `i`-th slot. -/
private noncomputable def succMap (i p : ι) (s : Stage L (Ambient S)) :
    (S.step p s.toBundled).1 → Ambient S :=
  open scoped Classical in
  fun n => if h : ∃ x, (S.step p s.toBundled).2 x = n then (h.choose : Ambient S)
    else (i, stepInj S p s n)

/-- The successor stage: the step at `p` applied to `s`, placed in the ambient type. -/
private noncomputable def succStage (i p : ι) (s : Stage L (Ambient S)) : Stage L (Ambient S) :=
  ⟨range (succMap S i p s), rangeStructure _⟩

open scoped Classical in
/-- One step of the recursion defining the stages. -/
private noncomputable def stageStep (i : ι) (IH : ∀ j, j < i → Stage L (Ambient S)) :
    Stage L (Ambient S) :=
  if h : ∃ p, p ⋖ i then succStage S i h.choose (IH _ h.choose_spec.lt)
  else if h' : ∃ j, j < i then
    haveI : Nonempty (Iio i) := ⟨⟨h'.choose, h'.choose_spec⟩⟩
    unionStage fun j : Iio i => IH j j.2
  else startStage S i

/-- The stages of the transfinite construction. -/
private noncomputable def stage : ι → Stage L (Ambient S) :=
  wellFounded_lt.fix (stageStep S)

private theorem stage_eq (i : ι) : stage S i = stageStep S i fun j _ => stage S j :=
  wellFounded_lt.fix_eq _ i

private theorem stage_of_covBy {p i : ι} (h : p ⋖ i) :
    stage S i = succStage S i p (stage S p) := by
  rw [stage_eq, stageStep, dite_eq_left ⟨p, h⟩]
  have hex : ∃ p, p ⋖ i := ⟨p, h⟩
  rw [CovBy.unique_left hex.choose_spec h]

private theorem stage_of_isSuccLimit {i : ι} (hi : Order.IsSuccLimit i) [Nonempty (Iio i)] :
    stage S i = unionStage fun j : Iio i => stage S j := by
  rw [stage_eq, stageStep, dite_eq_right (fun ⟨p, hp⟩ => hi.2 p hp),
    dite_eq_left (show ∃ j, j < i from nonempty_subtype.1 ‹Nonempty (Iio i)›)]

private theorem stage_of_isMin {i : ι} (hi : IsMin i) : stage S i = startStage S i := by
  rw [stage_eq, stageStep, dite_eq_right (fun ⟨p, hp⟩ => hi.not_lt hp.lt),
    dite_eq_right (fun ⟨j, hj⟩ => hi.not_lt hj)]

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem succMap_step (i p : ι) (s : Stage L (Ambient S)) (x : s.carrier) :
    succMap S i p s ((S.step p s.toBundled).2 x) = x := by
  have h : ∃ y, (S.step p s.toBundled).2 y = (S.step p s.toBundled).2 x := ⟨x, rfl⟩
  rw [succMap, dite_eq_left h, (S.step p s.toBundled).2.injective h.choose_spec]

omit [WellFoundedLT ι] in
private theorem succMap_injective {i p : ι} (hpi : p < i) (s : Stage L (Ambient S))
    (hs : ∀ a ∈ s.carrier, a.1 ≤ p) : Function.Injective (succMap S i p s) := by
  classical
  have key : ∀ n m, (∃ x, (S.step p s.toBundled).2 x = n) →
      ¬ (∃ x, (S.step p s.toBundled).2 x = m) → succMap S i p s n ≠ succMap S i p s m := by
    rintro n m hn hm h
    rw [succMap, succMap, dite_eq_left hn, dite_eq_right hm] at h
    have := hs _ hn.choose.2
    rw [h] at this
    exact hpi.not_ge this
  intro n m h
  by_cases hn : ∃ x, (S.step p s.toBundled).2 x = n <;>
    by_cases hm : ∃ x, (S.step p s.toBundled).2 x = m
  · obtain ⟨x, rfl⟩ := hn
    obtain ⟨y, rfl⟩ := hm
    rw [succMap_step, succMap_step] at h
    rw [Subtype.ext h]
  · exact (key n m hn hm h).elim
  · exact (key m n hm hn h.symm).elim
  · rw [succMap, succMap, dite_eq_right hn, dite_eq_right hm] at h
    exact (stepInj S p s).injective (Prod.ext_iff.1 h).2

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem succMap_mem (i p : ι) (s : Stage L (Ambient S))
    (n : (S.step p s.toBundled).1) :
    succMap S i p s n ∈ s.carrier ∨ (succMap S i p s n).1 = i := by
  classical
  by_cases hn : ∃ x, (S.step p s.toBundled).2 x = n
  · left; rw [succMap, dite_eq_left hn]; exact hn.choose.2
  · right; rw [succMap, dite_eq_right hn]

omit [WellFoundedLT ι] in
private theorem elemSub_succStage {i p : ι} (hpi : p < i) (s : Stage L (Ambient S))
    (hs : ∀ a ∈ s.carrier, a.1 ≤ p) : s.ElemSub (succStage S i p s) := by
  have hsub : s.carrier ⊆ (succStage S i p s).carrier := fun a ha =>
    ⟨(S.step p s.toBundled).2 ⟨a, ha⟩, succMap_step S i p s ⟨a, ha⟩⟩
  refine ⟨hsub, fun n φ x => ?_⟩
  let := rangeStructure (L := L) (succMap S i p s)
  let E : s.carrier ↪ₑ[L] (succStage S i p s).carrier :=
    (rangeEquiv (L := L) _ (succMap_injective S hpi s hs)).toElementaryEmbedding.comp
      (S.step p s.toBundled).2
  have : (inclusion hsub ∘ x) = E ∘ x := funext fun a => Subtype.ext (by
    simp only [Function.comp_apply, coe_inclusion, E]
    exact (succMap_step S i p s (x a)).symm)
  rw [this]
  exact E.map_formula φ x

/-- The main invariant of the construction: the stages form an elementary chain of subsets of
the ambient type, and stage `k` only uses the slots of indices `≤ k`. -/
private theorem stage_coherent (k : ι) :
    (∀ j ≤ k, (stage S j).ElemSub (stage S k)) ∧ ∀ a ∈ (stage S k).carrier, a.1 ≤ k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
  rcases Order.isMin_or_exists_covBy_or_isSuccLimit k with hk | ⟨p, hp⟩ | hk
  · rw [stage_of_isMin S hk]
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl : j = k := le_antisymm hj (hk hj)
      rw [stage_of_isMin S hk]
      exact Stage.ElemSub.refl _
    · rintro a ⟨x, rfl⟩
      exact le_rfl
  · have hslot := (ih p hp.lt).2
    have hle := elemSub_succStage S hp.lt (stage S p) hslot
    rw [← stage_of_covBy S hp] at hle
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hj.lt_or_eq with hj | rfl
      · exact ((ih p hp.lt).1 j (hp.le_of_lt hj)).trans hle
      · exact Stage.ElemSub.refl _
    · rw [stage_of_covBy S hp]
      rintro a ⟨n, rfl⟩
      rcases succMap_mem S k p (stage S p) n with h | h
      · exact (hslot _ h).trans hp.lt.le
      · exact h.le
  · obtain ⟨j₀, hj₀⟩ := not_isMin_iff.1 hk.1
    have : Nonempty (Iio k) := ⟨⟨j₀, hj₀⟩⟩
    have hU := stage_of_isSuccLimit S hk
    have hle := elemSub_unionStage (fun j : Iio k => stage S j)
      (fun j k' h => (ih k' k'.2).1 j h)
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases hj.lt_or_eq with hj | rfl
      · rw [hU]; exact hle ⟨j, hj⟩
      · exact Stage.ElemSub.refl _
    · rw [hU]
      intro a ha
      obtain ⟨j, hj⟩ := (mem_unionStage _ a).1 ha
      exact ((ih j j.2).2 a hj).trans j.2.le


/-! ### The chain built from a specification -/

/-- The elementary chain built by transfinite recursion from `S`: the starting structure at
minimal indices, the step at successor indices and unions at limit indices. -/
noncomputable def build : ElementaryChain.{u, v, w} L ι where
  obj i := (stage S i).toBundled
  map i j h := ((stage_coherent S j).1 i h).incl
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

theorem card_build_obj_le (i : ι) : #(S.build.obj i) ≤ S.κ := card_stage S _

/-- Limit stages of the built chain are unions of the earlier stages. -/
theorem build_isContinuous : S.build.IsContinuous := by
  intro i hi x
  obtain ⟨j₀, hj₀⟩ := not_isMin_iff.1 hi.1
  have : Nonempty (Iio i) := ⟨⟨j₀, hj₀⟩⟩
  have key : ∀ a ∈ (stage S i).carrier, ∃ j < i, a ∈ (stage S j).carrier := by
    intro a ha
    rw [stage_of_isSuccLimit S hi] at ha
    obtain ⟨⟨j, hj⟩, h⟩ := (mem_unionStage _ _).1 ha
    exact ⟨j, hj, h⟩
  obtain ⟨j, hj, hxj⟩ := key x.1 x.2
  exact ⟨j, hj, ⟨x.1, hxj⟩, rfl⟩

/-- At a successor index `i` of `p`, the stage is isomorphic to the result of the step at `p`
applied to stage `p`. -/
noncomputable def buildSuccEquiv {p i : ι} (h : p ⋖ i) :
    (S.step p (S.build.obj p)).1 ≃[L] S.build.obj i :=
  let := rangeStructure (L := L) (succMap S i p (stage S p))
  (Stage.equivOfEq (stage_of_covBy S h).symm).comp
    (rangeEquiv (L := L) _ (succMap_injective S h.lt _ (stage_coherent S p).2))

theorem buildSuccEquiv_step {p i : ι} (h : p ⋖ i) (x : S.build.obj p) :
    S.buildSuccEquiv h ((S.step p (S.build.obj p)).2 x) = S.build.map p i h.le x := by
  apply Subtype.ext
  change (Stage.equivOfEq _ _).1 = x.1
  rw [Stage.equivOfEq_apply]
  exact succMap_step S i p (stage S p) x

theorem build_map_surjective_iff {p i : ι} (h : p ⋖ i) :
    Function.Surjective (S.build.map p i h.le) ↔
      Function.Surjective (S.step p (S.build.obj p)).2 := by
  have : ⇑(S.build.map p i h.le) =
      (S.buildSuccEquiv h).toEquiv ∘ (S.step p (S.build.obj p)).2 :=
    funext fun x => (S.buildSuccEquiv_step h x).symm
  rw [this, Equiv.comp_surjective]

/-- At a minimal index, the stage is a copy of the starting structure. -/
noncomputable def buildStartEquiv {i : ι} (h : IsMin i) : S.start ≃[L] S.build.obj i :=
  let := rangeStructure (L := L) fun x : S.start => (i, startInj S x)
  (Stage.equivOfEq (stage_of_isMin S h).symm).comp
    (rangeEquiv (L := L) _ fun _ _ hxy => (startInj S).injective (Prod.ext_iff.1 hxy).2)

section Limit

variable [Nonempty ι]

/-- The union of the whole chain built from `S`. -/
noncomputable def limit : Bundled.{w} L.Structure :=
  (unionStage fun i => stage S i).toBundled

private theorem elemSub_limit (i : ι) : (stage S i).ElemSub (unionStage fun i => stage S i) :=
  elemSub_unionStage _ (fun j k h => (stage_coherent S k).1 j h) i

/-- The elementary embedding of a stage into the union of the built chain. -/
noncomputable def toLimit (i : ι) : S.build.obj i ↪ₑ[L] S.limit := (S.elemSub_limit i).incl

/-- `S.limit` is the union of the chain built from `S`. -/
theorem isUnion_limit : S.build.IsUnion fun i => (S.toLimit i).toEmbedding where
  compat _ _ _ _ := rfl
  cover x := by
    obtain ⟨i, hi⟩ := (mem_unionStage _ _).1 x.2
    exact ⟨i, ⟨x.1, hi⟩, rfl⟩

theorem card_limit_le : #S.limit ≤ S.κ := card_stage S _

end Limit

end ElementaryChain.TransfiniteSpec

/-- Isomorphic results of steps: equal sigma terms have isomorphic first components,
compatibly with the second components. -/
private def sigmaEquivOfEq {N : Bundled.{w} L.Structure}
    {E E' : Σ N' : Bundled.{w} L.Structure, N ↪ₑ[L] N'} (h : E = E') : E.1 ≃[L] E'.1 :=
  h ▸ Language.Equiv.refl L E.1

private theorem sigmaEquivOfEq_apply {N : Bundled.{w} L.Structure}
    {E E' : Σ N' : Bundled.{w} L.Structure, N ↪ₑ[L] N'} (h : E = E') (x : N) :
    sigmaEquivOfEq h (E.2 x) = E'.2 x := by
  subst h; rfl

namespace ElementaryChain.InvariantSpec

variable {ι : Type w} [LinearOrder ι] [WellFoundedLT ι] (I : InvariantSpec L ι)

/-- **Induction along the built chain**: an invariant that is transported by isomorphisms and
survives the unions at limit stages holds at every stage of the chain built from an
`InvariantSpec`. -/
theorem build_inv (hiso : ∀ {N N' : Bundled.{w} L.Structure}, (N ≃[L] N') → I.Inv N → I.Inv N')
    (hlim : ∀ i, Order.IsSuccLimit i → (∀ j < i, I.Inv (I.toTransfiniteSpec.build.obj j)) →
      I.Inv (I.toTransfiniteSpec.build.obj i)) (i : ι) :
    I.Inv (I.toTransfiniteSpec.build.obj i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
  rcases Order.isMin_or_exists_covBy_or_isSuccLimit i with hi | ⟨p, hp⟩ | hi
  · exact hiso (I.toTransfiniteSpec.buildStartEquiv hi) I.start_inv
  · refine hiso (I.toTransfiniteSpec.buildSuccEquiv hp) ?_
    rw [I.toTransfiniteSpec_step p _ (ih p hp.lt)]
    exact I.step_inv _ _ _
  · exact hlim i hi fun j hj => ih j hj

/-- At a successor index `i` of `p` whose stage satisfies the invariant, the stage is isomorphic
to the result of the step at `p` applied to stage `p`. -/
noncomputable def buildSuccEquiv {p i : ι} (h : p ⋖ i)
    (hp : I.Inv (I.toTransfiniteSpec.build.obj p)) :
    (I.step p _ hp).1 ≃[L] I.toTransfiniteSpec.build.obj i :=
  (I.toTransfiniteSpec.buildSuccEquiv h).comp
    (sigmaEquivOfEq (I.toTransfiniteSpec_step p _ hp).symm)

theorem buildSuccEquiv_step {p i : ι} (h : p ⋖ i) (hp : I.Inv (I.toTransfiniteSpec.build.obj p))
    (x : I.toTransfiniteSpec.build.obj p) :
    I.buildSuccEquiv h hp ((I.step p _ hp).2 x) = I.toTransfiniteSpec.build.map p i h.le x := by
  rw [buildSuccEquiv, Equiv.comp_apply, sigmaEquivOfEq_apply,
    TransfiniteSpec.buildSuccEquiv_step]

theorem build_map_surjective_iff {p i : ι} (h : p ⋖ i)
    (hp : I.Inv (I.toTransfiniteSpec.build.obj p)) :
    Function.Surjective (I.toTransfiniteSpec.build.map p i h.le) ↔
      Function.Surjective (I.step p _ hp).2 := by
  have : ⇑(I.toTransfiniteSpec.build.map p i h.le) =
      (I.buildSuccEquiv h hp).toEquiv ∘ (I.step p _ hp).2 :=
    funext fun x => (I.buildSuccEquiv_step h hp x).symm
  rw [this, Equiv.comp_surjective]

end ElementaryChain.InvariantSpec


end FirstOrder.Language

end
