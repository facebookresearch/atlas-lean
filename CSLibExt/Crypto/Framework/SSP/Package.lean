/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
public import Cslib.Foundations.Data.PFunctor.Basic

/-!
# Packages and composition in state-separating proofs

Draft.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.SSP

open PFunctor

universe u

variable {Smp : SampleFam.{u}}

/-! ### Packages -/

/-- **Package of a state-separating proof.** -/
structure Package (Smp : SampleFam.{u}) (E I : PFunctor.{u, u}) where
  /-- The state of the package. -/
  State : Type u
  /-- The initial distribution of the state. -/
  init : PMF State
  /-- The code of the exported oracles: from state `s`, the query `a` runs `code a s`, which may
  sample and call the imports, and returns the answer and the new state. -/
  code : (a : E.A) → State → (WithSample Smp I).FreeM (E.B a × State)

namespace Package

variable {E I J K : PFunctor.{u, u}}

/-! ### Inlining -/

-- Run `c` with each import query `q` answered by the code `h q t` from the current state `t` of
-- the package that exports `I`, keeping the sampling steps: Brzuska et al.'s inlining of function
-- calls (Definition 3).
def inlineCalls {τ : Type u} {α : Type*} (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)) :
    (WithSample Smp I).FreeM α → τ → (WithSample Smp J).FreeM (α × τ)
  | .pure x, t => .pure (x, t)
  | .liftBind (.inl i) k, t => .liftBind (.inl i) fun b => inlineCalls h (k b) t
  | .liftBind (.inr q) k, t => (h q t).bind fun p => inlineCalls h (k p.1) p.2

section Inline

variable {τ : Type u} {α β : Type*} (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))

theorem inlineCalls_pure (x : α) (t : τ) :
    inlineCalls h (.pure x : (WithSample Smp I).FreeM α) t = .pure (x, t) := rfl

theorem inlineCalls_bind (g : α → (WithSample Smp I).FreeM β) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls h (c.bind g) t = (inlineCalls h c t).bind fun p => inlineCalls h (g p.1) p.2
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change FreeM.liftBind (Sum.inl i) (fun b => inlineCalls h ((k b).bind g) t) =
      FreeM.liftBind (Sum.inl i) (fun b => (inlineCalls h (k b) t).bind _)
    congr 1
    funext b
    exact inlineCalls_bind g (k b) t
  | .liftBind (.inr q) k, t => by
    change ((h q t).bind fun p => inlineCalls h ((k p.1).bind g) p.2) =
      ((h q t).bind fun p => inlineCalls h (k p.1) p.2).bind _
    rw [FreeM.bind_assoc]
    congr 1
    funext p
    exact inlineCalls_bind g (k p.1) p.2

theorem inlineCalls_map (f : α → β) (c : (WithSample Smp I).FreeM α) (t : τ) :
    inlineCalls h (c.map f) t = (inlineCalls h c t).map (Prod.map f id) := by
  rw [← FreeM.bind_pure_comp, inlineCalls_bind, ← FreeM.bind_pure_comp]
  rfl

end Inline

-- `FreeM.bind` after `FreeM.map`.
private theorem freeM_map_bind' {P : PFunctor.{u, u}} {α β γ : Type*} (x : P.FreeM α) (g : α → β)
    (f : β → P.FreeM γ) : (x.map g).bind f = x.bind (f ∘ g) := by
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  rfl

/-- Inlining twice is inlining once with the composite handler. -/
theorem inlineCalls_inlineCalls {τ ρ : Type u} {α : Type*}
    (h₁ : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (h₂ : (q : J.A) → ρ → (WithSample Smp K).FreeM (J.B q × ρ)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ) (r : ρ),
      inlineCalls h₂ (inlineCalls h₁ c t) r =
        (inlineCalls (fun q tr => (inlineCalls h₂ (h₁ q tr.1) tr.2).map
          fun p => (p.1.1, p.1.2, p.2)) c (t, r)).map fun p => ((p.1, p.2.1), p.2.2)
  | .pure _, _, _ => rfl
  | .liftBind (.inl i) k, t, r => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => inlineCalls h₂ (inlineCalls h₁ (k b) t) r) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => (inlineCalls _ (k b) (t, r)).map _
    congr 1
    funext b
    exact inlineCalls_inlineCalls h₁ h₂ (k b) t r
  | .liftBind (.inr q) k, t, r => by
    change inlineCalls h₂ ((h₁ q t).bind fun p => inlineCalls h₁ (k p.1) p.2) r =
      ((((inlineCalls h₂ (h₁ q t) r).map fun p => (p.1.1, p.1.2, p.2)).bind
        fun p => inlineCalls _ (k p.1) p.2)).map _
    rw [inlineCalls_bind, FreeM.map_bind, freeM_map_bind']
    congr 1
    funext p
    exact inlineCalls_inlineCalls h₁ h₂ (k p.1.1) p.1.2 p.2

/-! ### Sequential composition -/

/-- **Sequential composition of packages.** -/
@[implicit_reducible] noncomputable def comp (P : Package Smp E I) (Q : Package Smp I J) : Package Smp E J where
  State := P.State × Q.State
  init := P.init.bind fun s => Q.init.map fun t => (s, t)
  code a st := (inlineCalls Q.code (P.code a st.1) st.2).map fun p => (p.1.1, p.1.2, p.2)

/-! ### Code equivalence -/

/-- **Code equivalence of packages.** -/
def CodeEquiv (P Q : Package Smp E I) : Prop :=
  ∃ e : P.State ≃ Q.State, P.init.map e = Q.init ∧
    ∀ a s, (P.code a s).map (fun p => (p.1, e p.2)) = Q.code a (e s)

namespace CodeEquiv

theorem refl (P : Package Smp E I) : CodeEquiv P P :=
  ⟨Equiv.refl _, PMF.map_id _, fun _ _ => FreeM.id_map _⟩

theorem symm {P Q : Package Smp E I} (h : CodeEquiv P Q) : CodeEquiv Q P := by
  obtain ⟨e, hi, hc⟩ := h
  refine ⟨e.symm, ?_, fun a t => ?_⟩
  · rw [← hi, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  · rw [← e.apply_symm_apply t, ← hc, ← FreeM.comp_map, e.apply_symm_apply]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact FreeM.id_map _

theorem trans {P Q R : Package Smp E I} (h₁ : CodeEquiv P Q) (h₂ : CodeEquiv Q R) :
    CodeEquiv P R := by
  obtain ⟨e₁, hi₁, hc₁⟩ := h₁
  obtain ⟨e₂, hi₂, hc₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_, fun a s => ?_⟩
  · rw [← hi₂, ← hi₁, PMF.map_comp]
    rfl
  · rw [Equiv.trans_apply, ← hc₂, ← hc₁, ← FreeM.comp_map]
    rfl

end CodeEquiv

/-! ### Relabelling the imports -/

section Simulate

variable {α β : Type*}

theorem simulate_bind (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q))
    (g : α → (WithSample Smp I).FreeM β) :
    ∀ c : (WithSample Smp I).FreeM α,
      simulate f (c.bind g) = (simulate f c).bind fun x => simulate f (g x)
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => simulate f ((k b).bind g)) =
      FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => (simulate f (k b)).bind fun x => simulate f (g x)
    congr 1
    funext b
    exact simulate_bind f g (k b)
  | .liftBind (.inr q) k => by
    change ((f q).bind fun b => simulate f ((k b).bind g)) =
      ((f q).bind fun b => simulate f (k b)).bind fun x => simulate f (g x)
    rw [FreeM.bind_assoc]
    congr 1
    funext b
    exact simulate_bind f g (k b)

theorem simulate_map (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) (g : α → β)
    (c : (WithSample Smp I).FreeM α) : simulate f (c.map g) = (simulate f c).map g := by
  rw [← FreeM.bind_pure_comp, simulate_bind, ← FreeM.bind_pure_comp]
  rfl

/-- Relabelling every import query by itself changes nothing. -/
theorem simulate_queryThen_pure :
    ∀ c : (WithSample Smp I).FreeM α, simulate (fun q => queryThen q pure) c = c
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (FreeM.liftBind (P := WithSample Smp I) (Sum.inl i)
        fun b => simulate (fun q => queryThen q pure) (k b)) = _
    congr 1
    funext b
    exact simulate_queryThen_pure (k b)
  | .liftBind (.inr q) k => by
    change (FreeM.liftBind (P := WithSample Smp I) (Sum.inr q)
        fun b => simulate (fun q => queryThen q pure) (k b)) = _
    congr 1
    funext b
    exact simulate_queryThen_pure (k b)

theorem simulate_simulate (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q))
    (g : (q : J.A) → (WithSample Smp K).FreeM (J.B q)) :
    ∀ c : (WithSample Smp I).FreeM α,
      simulate g (simulate f c) = simulate (fun q => simulate g (f q)) c
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => simulate g (simulate f (k b))) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i) fun b => simulate _ (k b)
    congr 1
    funext b
    exact simulate_simulate f g (k b)
  | .liftBind (.inr q) k => by
    change simulate g ((f q).bind fun b => simulate f (k b)) =
      (simulate g (f q)).bind fun b => simulate _ (k b)
    rw [simulate_bind]
    congr 1
    funext b
    exact simulate_simulate f g (k b)

theorem inlineCalls_simulate {τ : Type u} (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q))
    (h : (q : J.A) → τ → (WithSample Smp K).FreeM (J.B q × τ)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls h (simulate f c) t = inlineCalls (fun q t => inlineCalls h (f q) t) c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => inlineCalls h (simulate f (k b)) t) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i) fun b => inlineCalls _ (k b) t
    congr 1
    funext b
    exact inlineCalls_simulate f h (k b) t
  | .liftBind (.inr q) k, t => by
    change inlineCalls h ((f q).bind fun b => simulate f (k b)) t =
      (inlineCalls h (f q) t).bind fun p => inlineCalls _ (k p.1) p.2
    rw [inlineCalls_bind]
    congr 1
    funext p
    exact inlineCalls_simulate f h (k p.1) p.2

theorem simulate_inlineCalls {τ : Type u} (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (f : (q : J.A) → (WithSample Smp K).FreeM (J.B q)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      simulate f (inlineCalls h c t) = inlineCalls (fun q t => simulate f (h q t)) c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => simulate f (inlineCalls h (k b) t)) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i) fun b => inlineCalls _ (k b) t
    congr 1
    funext b
    exact simulate_inlineCalls h f (k b) t
  | .liftBind (.inr q) k, t => by
    change simulate f ((h q t).bind fun p => inlineCalls h (k p.1) p.2) =
      (simulate f (h q t)).bind fun p => inlineCalls _ (k p.1) p.2
    rw [simulate_bind]
    congr 1
    funext p
    exact simulate_inlineCalls h f (k p.1) p.2

/-- Inlining a stateless handler is relabelling the imports. -/
theorem inlineCalls_stateless {τ : Type u} (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls (fun q t => (f q).map fun b => (b, t)) c t = (simulate f c).map fun x => (x, t)
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => inlineCalls _ (k b) t) =
      FreeM.liftBind (P := WithSample Smp J) (Sum.inl i) fun b => (simulate f (k b)).map _
    congr 1
    funext b
    exact inlineCalls_stateless f (k b) t
  | .liftBind (.inr q) k, t => by
    change (((f q).map fun b => (b, t)).bind fun p => inlineCalls _ (k p.1) p.2) =
      ((f q).bind fun b => simulate f (k b)).map _
    rw [freeM_map_bind', FreeM.map_bind]
    congr 1
    funext b
    exact inlineCalls_stateless f (k b) t

/-- A single forwarded query is answered by the handler. -/
theorem inlineCalls_queryThen_pure {τ : Type u}
    (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)) (q : I.A) (t : τ) :
    inlineCalls h (queryThen q pure) t = h q t := by
  change ((h q t).bind fun p => FreeM.pure (p.1, p.2)) = h q t
  exact FreeM.bind_pure _

/-- Inlining a handler that acts on one component of a larger state. -/
theorem inlineCalls_lens {τ τ' : Type u} (get : τ' → τ) (set : τ' → τ → τ')
    (get_set : ∀ s x, get (set s x) = x) (set_get : ∀ s, set s (get s) = s)
    (set_set : ∀ s x y, set (set s x) y = set s y)
    (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (h' : (q : I.A) → τ' → (WithSample Smp J).FreeM (I.B q × τ'))
    (hh : ∀ q s, h' q s = (h q (get s)).map fun p => (p.1, set s p.2)) :
    ∀ (c : (WithSample Smp I).FreeM α) (s : τ'),
      inlineCalls h' c s = (inlineCalls h c (get s)).map fun p => (p.1, set s p.2)
  | .pure x, s => by
    change FreeM.pure (x, s) = FreeM.pure (x, set s (get s))
    rw [set_get]
  | .liftBind (.inl i) k, s => by
    change (FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => inlineCalls h' (k b) s) =
      FreeM.liftBind (P := WithSample Smp J) (Sum.inl i) fun b => (inlineCalls h (k b) _).map _
    congr 1
    funext b
    exact inlineCalls_lens get set get_set set_get set_set h h' hh (k b) s
  | .liftBind (.inr q) k, s => by
    change ((h' q s).bind fun p => inlineCalls h' (k p.1) p.2) =
      ((h q (get s)).bind fun p => inlineCalls h (k p.1) p.2).map _
    rw [hh, freeM_map_bind', FreeM.map_bind]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [inlineCalls_lens get set get_set set_get set_set h h' hh (k p.1), get_set]
    simp only [set_set]

end Simulate

/-- `P` with each import query `q` replaced by the stateless code `f q`. -/
@[implicit_reducible] def mapImports (P : Package Smp E I) (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    Package Smp E J where
  State := P.State
  init := P.init
  code a s := simulate f (P.code a s)

/-! ### Stateless packages and identity packages -/

/-- A stateless package whose oracle `a` runs the code `f a`. -/
@[implicit_reducible] noncomputable def stateless (f : (a : E.A) → (WithSample Smp I).FreeM (E.B a)) :
    Package Smp E I where
  State := PUnit
  init := PMF.pure PUnit.unit
  code a s := (f a).map fun b => (b, s)

/-- **Identity package.** -/
@[implicit_reducible] noncomputable def identity (E : PFunctor.{u, u}) : Package Smp E E :=
  stateless fun a => queryThen a pure

theorem comp_stateless (P : Package Smp E I) (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    CodeEquiv (P.comp (stateless f)) (P.mapImports f) := by
  refine ⟨Equiv.prodPUnit _, ?_, ?_⟩
  · simp only [comp, stateless, mapImports, PMF.pure_map, PMF.map_bind]
    change (P.init.bind fun s => PMF.pure s) = P.init
    exact PMF.bind_pure _
  · rintro a ⟨s, ⟨⟩⟩
    simp only [comp, stateless, mapImports]
    rw [inlineCalls_stateless, ← FreeM.comp_map, ← FreeM.comp_map]
    exact FreeM.id_map _

/-- **Identity rule** on the left. -/
theorem identity_comp (P : Package Smp E I) : CodeEquiv ((identity E).comp P) P := by
  refine ⟨Equiv.punitProd _, ?_, ?_⟩
  · simp only [comp, identity, stateless, PMF.pure_bind, PMF.map_comp]
    exact PMF.map_id _
  · rintro a ⟨⟨⟩, s⟩
    simp only [comp, identity, stateless]
    rw [inlineCalls_map, inlineCalls_queryThen_pure, ← FreeM.comp_map, ← FreeM.comp_map]
    exact FreeM.id_map _

/-- **Identity rule** on the right. -/
theorem comp_identity (P : Package Smp E I) : CodeEquiv (P.comp (identity I)) P := by
  refine (comp_stateless P _).trans ⟨Equiv.refl _, PMF.map_id _, fun a s => ?_⟩
  simp only [mapImports, simulate_queryThen_pure]
  exact FreeM.id_map _

/-! ### Parallel composition -/

section Parallel

variable {E₁ E₂ E₃ I₁ I₂ : PFunctor.{u, u}}

-- Two independent draws commute.
private theorem pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm p q _

/-- **Parallel composition of packages.** -/
@[implicit_reducible] noncomputable def par (P : Package Smp E₁ I) (Q : Package Smp E₂ I) : Package Smp (E₁ + E₂) I where
  State := P.State × Q.State
  init := P.init.bind fun s => Q.init.map fun t => (s, t)
  code
    | .inl a, st => (P.code a st.1).map fun p => (p.1, p.2, st.2)
    | .inr a, st => (Q.code a st.2).map fun p => (p.1, st.1, p.2)

-- The identity package that renames the oracles of `E₁ + E₂` into those of `E₂ + E₁`.
@[implicit_reducible] noncomputable def swapWire : Package Smp (E₁ + E₂) (E₂ + E₁) :=
  stateless fun
    | .inl a => queryThen (.inr a) pure
    | .inr a => queryThen (.inl a) pure

-- The identity package that renames the oracles of `(E₁ + E₂) + E₃` into those of
-- `E₁ + (E₂ + E₃)`.
@[implicit_reducible] noncomputable def assocWire : Package Smp ((E₁ + E₂) + E₃) (E₁ + (E₂ + E₃)) :=
  stateless fun
    | .inl (.inl a) => queryThen (.inl a) pure
    | .inl (.inr a) => queryThen (.inr (.inl a)) pure
    | .inr a => queryThen (.inr (.inr a)) pure

/-- **Commutativity of parallel composition.** -/
theorem par_comm (P : Package Smp E₁ I) (Q : Package Smp E₂ I) :
    CodeEquiv (P.par Q) (swapWire.comp (Q.par P)) := by
  refine ⟨Equiv.mk (fun st => (PUnit.unit, st.2, st.1)) (fun x => (x.2.2, x.2.1))
    (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · simp only [par, comp, swapWire, stateless, PMF.pure_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    exact pmf_bind_map_comm _ _ _
  · rintro (a | a) ⟨s, t⟩ <;>
    · simp only [par, comp, swapWire, stateless]
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      simp only [← FreeM.comp_map]
      rfl

/-- **Associativity of parallel composition.** -/
theorem par_assoc (P : Package Smp E₁ I) (Q : Package Smp E₂ I) (R : Package Smp E₃ I) :
    CodeEquiv ((P.par Q).par R) (assocWire.comp (P.par (Q.par R))) := by
  refine ⟨Equiv.mk (fun x => (PUnit.unit, x.1.1, x.1.2, x.2))
    (fun y => ((y.2.1, y.2.2.1), y.2.2.2)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · simp only [par, comp, assocWire, stateless, PMF.pure_bind, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro ((a | a) | a) ⟨⟨s, t⟩, r⟩ <;>
    · simp only [par, comp, assocWire, stateless]
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      simp only [← FreeM.comp_map]
      rfl

/-- **Parallel composition with disjoint imports.** -/
noncomputable abbrev tensor (P : Package Smp E₁ I₁) (R : Package Smp E₂ I₂) :
    Package Smp (E₁ + E₂) (I₁ + I₂) :=
  (P.mapImports (J := I₁ + I₂) fun q => queryThen (Sum.inl q) pure).par
    (R.mapImports (J := I₁ + I₂) fun q => queryThen (Sum.inr q) pure)

/-- **Interchange law.** -/
theorem interchange (P : Package Smp E₁ I₁) (Q : Package Smp I₁ J) (R : Package Smp E₂ I₂)
    (S : Package Smp I₂ J) :
    CodeEquiv ((P.comp Q).par (R.comp S)) ((P.tensor R).comp (Q.par S)) := by
  refine ⟨Equiv.prodProdProdComm P.State Q.State R.State S.State, ?_, ?_⟩
  · simp only [par, comp, mapImports, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    congr 1
    funext sP
    exact PMF.bind_comm _ _ _
  · rintro (a | a) ⟨⟨sP, sQ⟩, sR, sS⟩
    · simp only [par, comp, mapImports]
      rw [inlineCalls_map, inlineCalls_simulate]
      simp only [inlineCalls_queryThen_pure]
      rw [inlineCalls_lens Prod.fst (fun st x => (x, st.2)) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl) Q.code _ (fun _ _ => rfl)]
      simp only [← FreeM.comp_map]
      rfl
    · simp only [par, comp, mapImports]
      rw [inlineCalls_map, inlineCalls_simulate]
      simp only [inlineCalls_queryThen_pure]
      rw [inlineCalls_lens Prod.snd (fun st x => (st.1, x)) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl) S.code _ (fun _ _ => rfl)]
      simp only [← FreeM.comp_map]
      rfl

end Parallel

/-! ### Multi-instance packages -/

section Sessions

variable {m : ℕ} {E₁ E₂ : PFunctor.{u, u}}

/-- The interface of `m` sessions of `E`: a query is a session index `i : Fin m` and a query of
`E`, answered as in `E`. -/
abbrev Sessions (m : ℕ) (E : PFunctor.{u, u}) : PFunctor.{u, u} := ⟨Fin m × E.A, fun p => E.B p.2⟩

-- The law of `m` independent draws from `p`, as a tuple.
noncomputable def iidInit {α : Type*} (p : PMF α) : (m : ℕ) → PMF (Fin m → α)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => p.bind fun a => (iidInit p m).map (Fin.cons a)

theorem iidInit_pure {α : Type*} (a : α) : ∀ m, iidInit (PMF.pure a) m = PMF.pure fun _ => a
  | 0 => by
    change PMF.pure _ = PMF.pure _
    congr 1
    funext i
    exact i.elim0
  | m + 1 => by
    rw [iidInit, PMF.pure_bind, iidInit_pure a m, PMF.pure_map]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem iidInit_map {α β : Type*} (p : PMF α) (f : α → β) :
    ∀ m, iidInit (p.map f) m = (iidInit p m).map fun xs i => f (xs i)
  | 0 => by
    change PMF.pure _ = (PMF.pure _).map _
    rw [PMF.pure_map]
    congr 1
    funext i
    exact i.elim0
  | m + 1 => by
    rw [iidInit, iidInit, iidInit_map p f m, PMF.bind_map, PMF.map_bind]
    congr 1
    funext a
    rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
    congr 1
    funext xs
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem iidInit_prod {α β : Type*} (p : PMF α) (q : PMF β) :
    ∀ m, iidInit (p.bind fun a => q.map fun b => (a, b)) m =
      (iidInit p m).bind fun xs => (iidInit q m).map fun ys i => (xs i, ys i)
  | 0 => by
    change PMF.pure _ = (PMF.pure _).bind fun xs => (PMF.pure _).map _
    rw [PMF.pure_bind, PMF.pure_map]
    congr 1
    funext i
    exact i.elim0
  | m + 1 => by
    rw [iidInit, iidInit_prod p q m, iidInit, iidInit, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext a
    rw [PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm q]
    congr 1
    funext xs
    congr 1
    funext b
    congr 1
    funext ys
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

-- The projections of an updated tuple of pairs.
private theorem update_fst {α β : Type*} (s : Fin m → α × β) (i : Fin m) (v : α × β) :
    (fun j => (Function.update s i v j).1) = Function.update (fun j => (s j).1) i v.1 := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

private theorem update_snd {α β : Type*} (s : Fin m → α × β) (i : Fin m) (v : α × β) :
    (fun j => (Function.update s i v j).2) = Function.update (fun j => (s j).2) i v.2 := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- **Multi-instance package.** -/
@[implicit_reducible] noncomputable def sessions (m : ℕ) (P : Package Smp E I) :
    Package Smp (Sessions m E) I where
  State := Fin m → P.State
  init := iidInit P.init m
  code p s := (P.code p.2 (s p.1)).map fun r => (r.1, Function.update s p.1 r.2)

/-- **Multi-instance package with indexed imports.** -/
@[implicit_reducible] noncomputable def sessionsIndexed (m : ℕ) (P : Package Smp E I) :
    Package Smp (Sessions m E) (Sessions m I) where
  State := Fin m → P.State
  init := iidInit P.init m
  code p s := (simulate (fun q => queryThen (p.1, q) pure) (P.code p.2 (s p.1))).map
    fun r => (r.1, Function.update s p.1 r.2)

-- Inlining the calls of session `i` to a multi-instance package acts on its `i`-th state only.
private theorem inlineCalls_sessions {α : Type*} (N : Package Smp I J) (i : Fin m)
    (c : (WithSample Smp I).FreeM α) (s : Fin m → N.State) :
    inlineCalls (fun q t => (sessions m N).code (i, q) t) c s =
      (inlineCalls N.code c (s i)).map fun p => (p.1, Function.update s i p.2) :=
  inlineCalls_lens (τ' := Fin m → N.State) (fun t => t i) (fun t x => Function.update t i x)
    (fun _ _ => Function.update_self ..) (fun _ => Function.update_eq_self ..)
    (fun _ _ _ => Function.update_idem ..) N.code (fun q t => (sessions m N).code (i, q) t)
    (fun _ _ => rfl) c s

private theorem inlineCalls_sessionsIndexed {α : Type*} (N : Package Smp I J) (i : Fin m)
    (c : (WithSample Smp I).FreeM α) (s : Fin m → N.State) :
    inlineCalls (fun q t => (sessionsIndexed m N).code (i, q) t) c s =
      (inlineCalls (fun q x => simulate (fun q' => queryThen (i, q') pure) (N.code q x)) c
        (s i)).map fun p => (p.1, Function.update s i p.2) := by
  refine inlineCalls_lens (τ' := Fin m → N.State) (fun t => t i)
    (fun t x => Function.update t i x) (fun _ _ => Function.update_self ..)
    (fun _ => Function.update_eq_self ..) (fun _ _ _ => Function.update_idem ..) _ _ ?_ c s
  intro q t
  rfl

-- The state bijection `Fin m → σ × τ ≃ (Fin m → σ) × (Fin m → τ)`.
private def unzipEquiv (σ τ : Type u) : (Fin m → σ × τ) ≃ (Fin m → σ) × (Fin m → τ) :=
  Equiv.mk (fun s => (fun i => (s i).1, fun i => (s i).2)) (fun st i => (st.1 i, st.2 i))
    (fun _ => rfl) (fun _ => rfl)

/-- **Multi-instance interchange for sequential composition.** -/
theorem sessionsIndexed_comp (M : Package Smp E I) (N : Package Smp I J) :
    CodeEquiv (sessionsIndexed m (M.comp N)) ((sessionsIndexed m M).comp (sessionsIndexed m N)) := by
  refine ⟨unzipEquiv M.State N.State, ?_, ?_⟩
  · change (iidInit (M.init.bind fun s => N.init.map fun t => (s, t)) m).map _ =
      (iidInit M.init m).bind fun xs => (iidInit N.init m).map fun ys => (xs, ys)
    rw [iidInit_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((simulate _ ((inlineCalls N.code (M.code a (s i).1) (s i).2).map _)).map
      _) = (inlineCalls (sessionsIndexed m N).code ((simulate _ (M.code a (s i).1)).map _)
        (fun j => (s j).2)).map _
    rw [simulate_map, simulate_inlineCalls, inlineCalls_map, inlineCalls_simulate]
    simp only [inlineCalls_queryThen_pure]
    rw [inlineCalls_sessionsIndexed]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, unzipEquiv, Equiv.coe_fn_mk,
      update_fst, update_snd, id_eq]

/-- **Multi-instance interchange for sequential composition, shared imports.** -/
theorem sessions_comp (M : Package Smp E I) (N : Package Smp I J) :
    CodeEquiv (sessions m (M.comp N)) ((sessionsIndexed m M).comp (sessions m N)) := by
  refine ⟨unzipEquiv M.State N.State, ?_, ?_⟩
  · change (iidInit (M.init.bind fun s => N.init.map fun t => (s, t)) m).map _ =
      (iidInit M.init m).bind fun xs => (iidInit N.init m).map fun ys => (xs, ys)
    rw [iidInit_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ (((inlineCalls N.code (M.code a (s i).1) (s i).2).map _).map _) =
      (inlineCalls (sessions m N).code ((simulate _ (M.code a (s i).1)).map _)
        (fun j => (s j).2)).map _
    rw [inlineCalls_map, inlineCalls_simulate]
    simp only [inlineCalls_queryThen_pure]
    rw [inlineCalls_sessions]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, unzipEquiv, Equiv.coe_fn_mk,
      update_fst, update_snd, id_eq]

/-- **Multi-instance identity.** -/
theorem identity_sessions : CodeEquiv (identity (Smp := Smp) (Sessions m E))
    (sessionsIndexed m (identity E)) := by
  refine ⟨Equiv.mk (fun _ _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl),
    ?_, ?_⟩
  · change (PMF.pure PUnit.unit).map _ = iidInit (PMF.pure PUnit.unit) m
    rw [PMF.pure_map, iidInit_pure]
    rfl
  · rintro ⟨i, a⟩ ⟨⟩
    rfl

-- The identity package that splits the oracles of `m` sessions of `E₁ + E₂` into those of `m`
-- sessions of `E₁` and `m` sessions of `E₂`.
@[implicit_reducible] noncomputable def splitWire : Package Smp (Sessions m (E₁ + E₂)) (Sessions m E₁ + Sessions m E₂) :=
  stateless fun
    | (i, .inl a) => queryThen (.inl (i, a)) pure
    | (i, .inr a) => queryThen (.inr (i, a)) pure

/-- **Multi-instance interchange for parallel composition.** -/
theorem sessionsIndexed_par (M : Package Smp E₁ I) (P : Package Smp E₂ I) :
    CodeEquiv (sessionsIndexed m (M.par P))
      (splitWire.comp ((sessionsIndexed m M).par (sessionsIndexed m P))) := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, fun i => (s i).1, fun i => (s i).2))
    (fun x i => (x.2.1 i, x.2.2 i)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · change (iidInit (M.init.bind fun s => P.init.map fun t => (s, t)) m).map _ =
      (PMF.pure PUnit.unit).bind fun u =>
        ((iidInit M.init m).bind fun xs => (iidInit P.init m).map fun ys => (xs, ys)).map
          fun st => (u, st)
    rw [iidInit_prod, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a | a⟩ s
    · change FreeM.map _ ((simulate _ ((M.code a (s i).1).map _)).map _) =
        (inlineCalls ((sessionsIndexed m M).par (sessionsIndexed m P)).code
          ((queryThen (Sum.inl (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure, simulate_map]
      change FreeM.map _ ((FreeM.map _ (simulate _ (M.code a (s i).1))).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (simulate _ (M.code a (s i).1))).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, update_fst,
        update_snd, id_eq, Function.update_eq_self]
    · change FreeM.map _ ((simulate _ ((P.code a (s i).2).map _)).map _) =
        (inlineCalls ((sessionsIndexed m M).par (sessionsIndexed m P)).code
          ((queryThen (Sum.inr (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure, simulate_map]
      change FreeM.map _ ((FreeM.map _ (simulate _ (P.code a (s i).2))).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (simulate _ (P.code a (s i).2))).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, update_fst,
        update_snd, id_eq, Function.update_eq_self]

/-- **Multi-instance interchange for parallel composition, shared imports.** -/
theorem sessions_par (M : Package Smp E₁ I) (P : Package Smp E₂ I) :
    CodeEquiv (sessions m (M.par P)) (splitWire.comp ((sessions m M).par (sessions m P))) := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, fun i => (s i).1, fun i => (s i).2))
    (fun x i => (x.2.1 i, x.2.2 i)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · change (iidInit (M.init.bind fun s => P.init.map fun t => (s, t)) m).map _ =
      (PMF.pure PUnit.unit).bind fun u =>
        ((iidInit M.init m).bind fun xs => (iidInit P.init m).map fun ys => (xs, ys)).map
          fun st => (u, st)
    rw [iidInit_prod, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a | a⟩ s
    · change FreeM.map _ (((M.code a (s i).1).map _).map _) =
        (inlineCalls ((sessions m M).par (sessions m P)).code
          ((queryThen (Sum.inl (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      change FreeM.map _ ((FreeM.map _ (M.code a (s i).1)).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (M.code a (s i).1)).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, update_fst,
        update_snd, id_eq, Function.update_eq_self]
    · change FreeM.map _ (((P.code a (s i).2).map _).map _) =
        (inlineCalls ((sessions m M).par (sessions m P)).code
          ((queryThen (Sum.inr (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      change FreeM.map _ ((FreeM.map _ (P.code a (s i).2)).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (P.code a (s i).2)).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd, update_fst,
        update_snd, id_eq, Function.update_eq_self]

-- The identity package that forgets the session index of `m` sessions of `E`.
@[implicit_reducible] noncomputable def forgetWire : Package Smp (Sessions m E) E :=
  stateless fun p => queryThen p.2 pure

/-- **One session.** -/
theorem sessions_one (P : Package Smp E I) :
    CodeEquiv (sessions 1 P) ((forgetWire (m := 1)).comp P) := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, s 0)) (fun x _ => x.2) (fun s => ?_) (fun _ => rfl),
    ?_, ?_⟩
  · funext i
    rw [Subsingleton.elim i 0]
  · change (iidInit P.init 1).map _ = (PMF.pure PUnit.unit).bind fun u => P.init.map fun t => (u, t)
    rw [PMF.pure_bind]
    change (P.init.bind fun a => (PMF.pure Fin.elim0).map
      (Fin.cons (n := 0) (α := fun _ => P.State) a)).map _ = _
    simp only [PMF.pure_map, PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    rfl
  · rintro ⟨i, a⟩ s
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change FreeM.map _ ((P.code a (s 0)).map _) =
      (inlineCalls P.code ((queryThen a pure).map _) (s 0)).map _
    rw [inlineCalls_map, inlineCalls_queryThen_pure]
    simp only [← FreeM.comp_map]
    congr 1

/-- **Shared imports from indexed imports.** -/
theorem sessions_codeEquiv_sessionsIndexed_comp (P : Package Smp E I) :
    CodeEquiv (sessions m P) ((sessionsIndexed m P).comp forgetWire) := by
  refine CodeEquiv.symm ((comp_stateless _ _).trans ⟨Equiv.refl _, PMF.map_id _, ?_⟩)
  rintro ⟨i, a⟩ s
  change FreeM.map _ (simulate _ ((simulate _ (P.code a (s i))).map _)) =
    (P.code a (s i)).map _
  rw [simulate_map, simulate_simulate]
  have : (fun q => simulate (fun p : (Sessions m I).A => queryThen (P := I) (Smp := Smp) p.2 pure)
      (queryThen (P := Sessions m I) (Smp := Smp) (i, q) pure)) = fun q => queryThen q pure := by
    funext q
    exact FreeM.bind_pure _
  rw [this, simulate_queryThen_pure, ← FreeM.comp_map]
  rfl

end Sessions

/-! ### Congruence -/

namespace CodeEquiv

/-- Inlining a code-equivalent handler. -/
theorem inlineCalls_congr {τ τ' : Type u} {α : Type*}
    {h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)}
    {h' : (q : I.A) → τ' → (WithSample Smp J).FreeM (I.B q × τ')} (e : τ ≃ τ')
    (he : ∀ q t, (h q t).map (fun p => (p.1, e p.2)) = h' q (e t))
    (c : (WithSample Smp I).FreeM α) (t : τ) :
    inlineCalls h' c (e t) = (inlineCalls h c t).map fun p => (p.1, e p.2) := by
  have := inlineCalls_lens e.symm (fun _ x => e x) (fun _ x => e.symm_apply_apply x)
    (fun s => e.apply_symm_apply s) (fun _ _ _ => rfl) h h'
    (fun q s => by rw [← e.apply_symm_apply s, ← he, e.symm_apply_apply]) c (e t)
  rw [this, e.symm_apply_apply]

theorem comp_left {P P' : Package Smp E I} (hP : CodeEquiv P P') (Q : Package Smp I J) :
    CodeEquiv (P.comp Q) (P'.comp Q) := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨e.prodCongr (Equiv.refl _), ?_, ?_⟩
  · simp only [comp, ← hi, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨s, t⟩
    change FreeM.map _ ((inlineCalls Q.code (P.code a s) t).map _) =
      (inlineCalls Q.code (P'.code a (e s)) t).map _
    rw [← hc, inlineCalls_map]
    simp only [← FreeM.comp_map]
    rfl

theorem comp_right (P : Package Smp E I) {Q Q' : Package Smp I J} (hQ : CodeEquiv Q Q') :
    CodeEquiv (P.comp Q) (P.comp Q') := by
  obtain ⟨e, hi, hc⟩ := hQ
  refine ⟨(Equiv.refl _).prodCongr e, ?_, ?_⟩
  · simp only [comp, ← hi, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨s, t⟩
    change FreeM.map _ ((inlineCalls Q.code (P.code a s) t).map _) =
      (inlineCalls Q'.code (P.code a s) (e t)).map _
    rw [inlineCalls_congr e hc]
    simp only [← FreeM.comp_map]
    rfl

theorem comp {P P' : Package Smp E I} {Q Q' : Package Smp I J} (hP : CodeEquiv P P')
    (hQ : CodeEquiv Q Q') : CodeEquiv (P.comp Q) (P'.comp Q') :=
  (hP.comp_left Q).trans (comp_right P' hQ)

theorem par {E₁ E₂ : PFunctor.{u, u}} {P P' : Package Smp E₁ I} {Q Q' : Package Smp E₂ I}
    (hP : CodeEquiv P P') (hQ : CodeEquiv Q Q') : CodeEquiv (P.par Q) (P'.par Q') := by
  obtain ⟨e, hi, hc⟩ := hP
  obtain ⟨e', hi', hc'⟩ := hQ
  refine ⟨e.prodCongr e', ?_, ?_⟩
  · simp only [Package.par, ← hi, ← hi', PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    rfl
  · rintro (a | a) ⟨s, t⟩
    · change FreeM.map _ ((P.code a s).map _) = (P'.code a (e s)).map _
      rw [← hc]
      simp only [← FreeM.comp_map]
      rfl
    · change FreeM.map _ ((Q.code a t).map _) = (Q'.code a (e' t)).map _
      rw [← hc']
      simp only [← FreeM.comp_map]
      rfl

theorem sessions {P P' : Package Smp E I} (hP : CodeEquiv P P') (m : ℕ) :
    CodeEquiv (Package.sessions m P) (Package.sessions m P') := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨Equiv.mk (fun s i => e (s i)) (fun s i => e.symm (s i))
    (fun s => funext fun i => e.symm_apply_apply (s i))
    (fun s => funext fun i => e.apply_symm_apply (s i)), ?_, ?_⟩
  · change (iidInit P.init m).map _ = iidInit P'.init m
    rw [← hi, iidInit_map]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((P.code a (s i)).map _) = (P'.code a (e (s i))).map _
    rw [← hc]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem sessionsIndexed {P P' : Package Smp E I} (hP : CodeEquiv P P') (m : ℕ) :
    CodeEquiv (Package.sessionsIndexed m P) (Package.sessionsIndexed m P') := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨Equiv.mk (fun s i => e (s i)) (fun s i => e.symm (s i))
    (fun s => funext fun i => e.symm_apply_apply (s i))
    (fun s => funext fun i => e.apply_symm_apply (s i)), ?_, ?_⟩
  · change (iidInit P.init m).map _ = iidInit P'.init m
    rw [← hi, iidInit_map]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((simulate _ (P.code a (s i))).map _) =
      (simulate _ (P'.code a (e (s i)))).map _
    rw [← hc, simulate_map]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem mapImports {P P' : Package Smp E I} (hP : CodeEquiv P P')
    (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    CodeEquiv (P.mapImports f) (P'.mapImports f) := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨e, hi, fun a s => ?_⟩
  change FreeM.map _ (simulate f (P.code a s)) = simulate f (P'.code a (e s))
  rw [← hc, simulate_map]
  rfl

theorem tensor {E₁ E₂ I₁ I₂ : PFunctor.{u, u}} {P P' : Package Smp E₁ I₁}
    {R R' : Package Smp E₂ I₂} (hP : CodeEquiv P P') (hR : CodeEquiv R R') :
    CodeEquiv (P.tensor R) (P'.tensor R') :=
  (hP.mapImports _).par (hR.mapImports _)

end CodeEquiv

/-! ### Games, adversaries and advantages -/

/-- **Game of a state-separating proof.** -/
abbrev Game (Smp : SampleFam.{u}) (E : PFunctor.{u, u}) : Type (u + 1) := Package Smp E 0

-- `FreeM.evalPMF` commutes with `FreeM.map` (universe-polymorphic form of `FreeM.evalPMF_map`).
private theorem evalPMF_freeMMap {P : PFunctor.{u, u}} {α β : Type*} (O : (a : P.A) → PMF (P.B a))
    (f : α → β) (c : P.FreeM α) : FreeM.evalPMF O (c.map f) = (FreeM.evalPMF O c).map f := by
  rw [← PFunctor.FreeM.bind_pure_comp, FreeM.evalPMF_freeMBind]
  rfl

/-- **Oracle of a game.** -/
noncomputable def oracle (G : Game Smp E) (s : G.State) (a : E.A) : PMF (E.B a × G.State) :=
  FreeM.evalPMF (withSampleOracle Smp fun q => PEmpty.elim q) (G.code a s)

theorem evalPMF_inlineCalls {α : Type*} (G : Game Smp I) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : G.State),
      FreeM.evalPMF (withSampleOracle Smp fun q => PEmpty.elim q) (inlineCalls G.code c t) =
        runProbabilisticOracle G.oracle c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change ((Smp.dist i).bind fun b => FreeM.evalPMF _ (inlineCalls G.code (k b) t)) =
      (Smp.dist i).bind fun b => runProbabilisticOracle G.oracle (k b) t
    congr 1
    funext b
    exact evalPMF_inlineCalls G (k b) t
  | .liftBind (.inr q) k, t => by
    change FreeM.evalPMF _ ((G.code q t).bind fun p => inlineCalls G.code (k p.1) p.2) =
      (G.oracle t q).bind fun p => runProbabilisticOracle G.oracle (k p.1) p.2
    rw [FreeM.evalPMF_freeMBind]
    congr 1
    funext p
    exact evalPMF_inlineCalls G (k p.1) p.2

/-- **Oracle of a composed game.** -/
theorem oracle_comp (P : Package Smp E I) (G : Game Smp I) (s : P.State) (t : G.State)
    (a : E.A) : (P.comp G).oracle (s, t) a =
      (runProbabilisticOracle G.oracle (P.code a s) t).map fun p => (p.1.1, p.1.2, p.2) := by
  simp only [oracle, comp]
  rw [evalPMF_freeMMap, evalPMF_inlineCalls]

/-- The interface of an adversary: one oracle `run`, which returns a bit. -/
abbrev RunSig : PFunctor.{u, u} := ⟨PUnit, fun _ => ULift Bool⟩

/-- **Outcome of a run game.** -/
noncomputable def outcome (R : Game Smp RunSig) : PMF Bool :=
  R.init.bind fun s => (R.oracle s PUnit.unit).map fun p => p.1.down

end Package

open Package

/-- **Adversary of a state-separating proof.** -/
abbrev Adversary (Smp : SampleFam.{u}) (E : PFunctor.{u, u}) : Type (u + 1) :=
  Package Smp RunSig E

/-- **Advantage of an adversary against two games.** -/
noncomputable def advantage {E : PFunctor.{u, u}} (A : Adversary Smp E) (G₀ G₁ : Game Smp E) : ℝ :=
  Cslib.Crypto.Framework.advantage (A.comp G₀).outcome (A.comp G₁).outcome

namespace Package

variable {E I J K : PFunctor.{u, u}}

theorem outcome_comp (A : Adversary Smp E) (G : Game Smp E) :
    (A.comp G).outcome = A.init.bind fun s => G.init.bind fun t =>
      (runProbabilisticOracle G.oracle (A.code PUnit.unit s) t).map fun p => p.1.1.down := by
  rw [outcome, show (A.comp G).init = A.init.bind fun s => G.init.map fun t => (s, t) from rfl,
    PMF.bind_bind]
  congr 1
  funext s
  rw [PMF.bind_map]
  congr 1
  funext t
  rw [Function.comp_apply, oracle_comp, PMF.map_comp]
  rfl

namespace CodeEquiv

theorem oracle_eq {G G' : Game Smp E} (h : CodeEquiv G G') :
    ∃ e : G.State ≃ G'.State, G.init.map e = G'.init ∧
      ∀ s a, (G.oracle s a).map (fun p => (p.1, e p.2)) = G'.oracle (e s) a := by
  obtain ⟨e, hi, hc⟩ := h
  exact ⟨e, hi, fun s a => by rw [oracle, oracle, ← hc, evalPMF_freeMMap]⟩

/-- **Code-equivalent games are perfectly indistinguishable.** -/
theorem outcome_eq {R R' : Game Smp RunSig} (h : CodeEquiv R R') : R.outcome = R'.outcome := by
  obtain ⟨e, hi, ho⟩ := h.oracle_eq
  simp only [outcome, ← hi, PMF.bind_map, Function.comp_def, ← ho, PMF.map_comp]

theorem advantage_eq {A A' : Adversary Smp E} {G₀ G₀' G₁ G₁' : Game Smp E} (hA : CodeEquiv A A')
    (h₀ : CodeEquiv G₀ G₀') (h₁ : CodeEquiv G₁ G₁') :
    advantage A G₀ G₁ = advantage A' G₀' G₁' := by
  rw [advantage, advantage, (hA.comp h₀).outcome_eq, (hA.comp h₁).outcome_eq]

end CodeEquiv

/-! ### Adversaries given by programs -/

theorem runProbabilisticOracle_freeMMap {σ : Type*} {α β : Type*}
    (h : (s : σ) → (q : E.A) → PMF (E.B q × σ)) (f : α → β) (c : (WithSample Smp E).FreeM α)
    (s : σ) : runProbabilisticOracle h (c.map f) s = (runProbabilisticOracle h c s).map
      (Prod.map f _root_.id) := by
  rw [← PFunctor.FreeM.bind_pure_comp, runProbabilisticOracle_bind, ← PMF.bind_pure_comp]
  rfl

/-- **Adversary given by a program.** -/
noncomputable def _root_.Cslib.Crypto.Framework.SSP.Adversary.ofProgram
    (c : (WithSample Smp E).FreeM Bool) : Adversary Smp E :=
  stateless fun _ => c.map ULift.up

/-- **Outcome of an adversary given by a program.** -/
theorem outcome_ofProgram (c : (WithSample Smp E).FreeM Bool) (G : Game Smp E) :
    ((Adversary.ofProgram c).comp G).outcome =
      G.init.bind fun t => (runProbabilisticOracle G.oracle c t).map Prod.fst := by
  rw [outcome_comp]
  change ((PMF.pure PUnit.unit).bind fun s => G.init.bind fun t =>
    (runProbabilisticOracle G.oracle ((c.map ULift.up).map fun b => (b, s)) t).map
      fun p => p.1.1.down) = _
  rw [PMF.pure_bind]
  congr 1
  funext t
  rw [runProbabilisticOracle_freeMMap, runProbabilisticOracle_freeMMap, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- **Adversary given by an adaptive oracle algorithm.** -/
noncomputable def _root_.Cslib.Crypto.Framework.SSP.Adversary.ofOracleComp {X Y : Type u}
    (c : OracleComp X Y Bool) : Adversary Smp (OracleSig X Y) :=
  Adversary.ofProgram (embed c)

/-- **Outcome of an adversary given by an adaptive oracle algorithm.** -/
theorem outcome_ofOracleComp {X Y : Type u} (c : OracleComp X Y Bool)
    (G : Game Smp (OracleSig X Y)) :
    ((Adversary.ofOracleComp c).comp G).outcome =
      G.init.bind fun t => (LazySampling.runState G.oracle c t).map Prod.fst := by
  rw [Adversary.ofOracleComp, outcome_ofProgram]
  simp only [runProbabilisticOracle_embed]

/-- **Associativity of sequential composition.** -/
theorem comp_assoc (P : Package Smp E I) (Q : Package Smp I J) (R : Package Smp J K) :
    CodeEquiv ((P.comp Q).comp R) (P.comp (Q.comp R)) := by
  refine ⟨Equiv.prodAssoc _ _ _, ?_, ?_⟩
  · simp only [comp, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨⟨s, t⟩, r⟩
    simp only [comp]
    rw [inlineCalls_map, inlineCalls_inlineCalls]
    simp only [← FreeM.comp_map]
    rfl

end Package

end Cslib.Crypto.Framework.SSP
