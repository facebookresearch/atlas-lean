/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.SLDResolution

/-!
# Independence of the selection rule in SLD resolution

Every successful SLD derivation of a definite logic program `P` and a query `Q₀` can be replaced,
for every history-dependent selection rule `R`, by a successful SLD derivation via `R` of the same
length and with exactly the same computed answer substitution.

## Main results

- `exists_successful_via_selectionRule`: independence of the selection rule.

## Implementation notes

A derivation is read as a *schedule*, the list of its selected positions and input clauses. The
schedule alone determines the pending *original* atoms (atoms of `Q₀` and of input clause bodies,
before any substitution), and the composed substitution of a derivation is a most general unifier
of the equations between each selected original atom and the head of its input clause. Two
adjacent steps that resolve different original atoms can be swapped in a schedule without
changing these equations, so a schedule can be reordered to resolve any pending atom first.

Following `R`, the new derivation resolves the chosen atom with the input clause that the
reordered schedule assigns to it, using the idempotent most general unifier returned by
`Cslib.Unification.unify` on the encoded atoms. Its values are encodings of first-order terms,
because the old composed substitution factors through it, and it involves only variables of the
selected atom and the head; so the input clauses of the given derivation stay standardized apart
and can be reused. The new composed substitution is then a most general unifier of the same
equations, so the old and the new one are instances of each other, and on the variables of `Q₀`
the old one is the new one followed by a renaming; composing the unifier of the last step with
this renaming makes the computed answers equal.

## References

- [H. Strass, *SLD Resolution* (Lecture 3, Lemma 3.32 and Theorem 3.33,
  slides 32–34)][strass2026sldresolution]
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v

open FirstOrder.Language

/-! ### First-order terms and atoms -/

private theorem term_subst_subst {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ)
    (γ θ : Substitution L) : (t.subst γ).subst θ = t.subst fun x ↦ (γ x).subst θ := by
  induction t with
  | var x => rfl
  | func f ts ih => simp [ih]

private theorem term_subst_var {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ) :
    t.subst Term.var = t := by
  induction t with
  | var x => rfl
  | func f ts ih => simp [ih]

private theorem term_subst_congr {L : FirstOrder.Language.{u, v}} {t : L.Term ℕ}
    {γ θ : Substitution L} (h : ∀ x ∈ t.varFinset, γ x = θ x) : t.subst γ = t.subst θ := by
  induction t with
  | var x => simpa using h
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i
    exact ih i fun x hx ↦ h x (by simpa using ⟨i, hx⟩)

private theorem atom_subst_subst {L : FirstOrder.Language.{u, v}} (a : Atom L)
    (γ θ : Substitution L) : (a.subst γ).subst θ = a.subst fun x ↦ (γ x).subst θ := by
  simp only [Atom.subst, term_subst_subst]

private theorem atom_subst_var {L : FirstOrder.Language.{u, v}} (a : Atom L) :
    a.subst Term.var = a := by
  simp only [Atom.subst, term_subst_var]

private theorem mem_atom_vars {L : FirstOrder.Language.{u, v}} {a : Atom L} {x : ℕ} :
    x ∈ a.vars ↔ ∃ i, x ∈ (a.args i).varFinset := by
  simp [Atom.vars]

private theorem atom_subst_congr {L : FirstOrder.Language.{u, v}} {a : Atom L}
    {γ θ : Substitution L} (h : ∀ x ∈ a.vars, γ x = θ x) : a.subst γ = a.subst θ := by
  simp only [Atom.subst, Atom.mk.injEq, heq_eq_eq, true_and]
  funext i
  exact term_subst_congr fun x hx ↦ h x (mem_atom_vars.mpr ⟨i, hx⟩)

private theorem atom_subst_eq_self {L : FirstOrder.Language.{u, v}} {a : Atom L}
    {θ : Substitution L} (h : ∀ x ∈ a.vars, θ x = .var x) : a.subst θ = a :=
  (atom_subst_congr h).trans (atom_subst_var a)

private theorem queryVars_cons {L : FirstOrder.Language.{u, v}} (a : Atom L) (q : Query L) :
    queryVars (a :: q) = a.vars ∪ queryVars q := rfl

private theorem mem_queryVars {L : FirstOrder.Language.{u, v}} {q : Query L} {x : ℕ} :
    x ∈ queryVars q ↔ ∃ a ∈ q, x ∈ a.vars := by
  induction q with
  | nil => simp [queryVars]
  | cons a q ih => simp [queryVars_cons, ih]

private theorem query_subst_eq_self {L : FirstOrder.Language.{u, v}} {q : Query L}
    {θ : Substitution L} (h : ∀ x ∈ queryVars q, θ x = .var x) :
    q.map (·.subst θ) = q := by
  conv_rhs => rw [← List.map_id q]
  refine List.map_congr_left fun a ha ↦ atom_subst_eq_self fun x hx ↦ ?_
  exact h x (mem_queryVars.mpr ⟨a, ha, hx⟩)

/-! ### Encoded terms -/

private theorem foldl_node_subst {C : Type*} (s : Unification.Subst C)
    (l : List (Unification.Term C)) (h : Unification.Term C) :
    (l.foldl Unification.Term.node h).subst s =
      (l.map (·.subst s)).foldl Unification.Term.node (h.subst s) := by
  induction l generalizing h with
  | nil => rfl
  | cons t l ih => simp [ih]

private def spineHead {C : Type*} : Unification.Term C → Unification.Term C
  | .node l _ => spineHead l
  | t => t

private def spineArgs {C : Type*} : Unification.Term C → List (Unification.Term C)
  | .node l r => spineArgs l ++ [r]
  | _ => []

private theorem spine_foldl {C : Type*} (l : List (Unification.Term C)) (h : Unification.Term C) :
    spineHead (l.foldl Unification.Term.node h) = spineHead h ∧
      spineArgs (l.foldl Unification.Term.node h) = spineArgs h ++ l := by
  induction l generalizing h with
  | nil => simp
  | cons t l ih =>
    obtain ⟨h₁, h₂⟩ := ih (.node h t)
    simp only [List.foldl_cons, h₁, h₂]
    simp [spineHead, spineArgs]

private theorem foldl_node_const_inj {C : Type*} {c c' : C} {l l' : List (Unification.Term C)}
    (h : l.foldl Unification.Term.node (Unification.Term.const c) =
      l'.foldl Unification.Term.node (Unification.Term.const c')) : c = c' ∧ l = l' := by
  have h₁ := (spine_foldl l (.const c)).1
  have h₂ := (spine_foldl l (.const c)).2
  rw [h, (spine_foldl l' (.const c')).1] at h₁
  rw [h, (spine_foldl l' (.const c')).2] at h₂
  simp only [spineHead, Unification.Term.const.injEq] at h₁
  simp only [spineArgs, List.nil_append] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

private theorem foldl_node_const_ne_var {C : Type*} {c : C} {l : List (Unification.Term C)}
    {x : ℕ} : l.foldl Unification.Term.node (Unification.Term.const c) ≠ .var x := by
  intro h
  have := (spine_foldl l (.const c)).1
  rw [h] at this
  simp [spineHead] at this

private theorem mem_vars_foldl_node {C : Type*} (l : List (Unification.Term C))
    (h : Unification.Term C) (z : ℕ) :
    z ∈ (l.foldl Unification.Term.node h).vars ↔ z ∈ h.vars ∨ ∃ t ∈ l, z ∈ t.vars := by
  induction l generalizing h with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons, ih, Unification.Term.vars, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨t', ht', h⟩)
      · exact .inl h
      · exact .inr ⟨t, .inl rfl, h⟩
      · exact .inr ⟨t', .inr ht', h⟩
    · rintro (h | ⟨t', rfl | ht', h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr ⟨t', ht', h⟩

private theorem encodeTerm_var {L : FirstOrder.Language.{u, v}} (x : ℕ) :
    encodeTerm (L := L) (.var x) = .var x := by
  rw [encodeTerm]

private theorem encodeTerm_func {L : FirstOrder.Language.{u, v}} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term ℕ) :
    encodeTerm (.func f ts) =
      (List.ofFn fun i ↦ encodeTerm (ts i)).foldl Unification.Term.node
        (Unification.Term.const (.inl ⟨n, f⟩)) := by
  rw [encodeTerm]

/-- The encoding of a substitution of first-order terms. -/
private abbrev encS {L : FirstOrder.Language.{u, v}} (θ : Substitution L) :
    Unification.Subst (Symbol L) :=
  fun x ↦ encodeTerm (θ x)

private theorem encS_var {L : FirstOrder.Language.{u, v}} :
    encS (L := L) Term.var = Unification.Term.var := by
  funext x
  exact encodeTerm_var x

private theorem encodeTerm_subst {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ)
    (θ : Substitution L) : encodeTerm (t.subst θ) = (encodeTerm t).subst (encS θ) := by
  induction t with
  | var x => simp [encodeTerm_var]
  | func f ts ih =>
    simp only [Term.subst, encodeTerm_func, foldl_node_subst, List.map_ofFn,
      Unification.Term.subst_const]
    congr 2
    funext i
    exact ih i

private theorem encodeAtom_subst {L : FirstOrder.Language.{u, v}} (a : Atom L)
    (θ : Substitution L) : encodeAtom (a.subst θ) = (encodeAtom a).subst (encS θ) := by
  simp only [encodeAtom, Atom.subst, foldl_node_subst, List.map_ofFn,
    Unification.Term.subst_const]
  congr 2
  funext i
  exact encodeTerm_subst _ θ

private theorem encS_comp {L : FirstOrder.Language.{u, v}} (γ θ : Substitution L) :
    encS (fun x ↦ (γ x).subst θ) = Unification.Subst.comp (encS γ) (encS θ) := by
  funext x
  exact encodeTerm_subst (γ x) θ

private theorem mem_vars_encodeTerm {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ) (z : ℕ) :
    z ∈ (encodeTerm t).vars ↔ z ∈ t.varFinset := by
  induction t with
  | var x => simp [encodeTerm_var, Unification.Term.vars]
  | func f ts ih =>
    simp only [encodeTerm_func, mem_vars_foldl_node, Unification.Term.vars, Finset.notMem_empty,
      false_or, List.mem_ofFn, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨i, (ih i).mp h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨i, rfl⟩, (ih i).mpr h⟩

private theorem mem_vars_encodeAtom {L : FirstOrder.Language.{u, v}} (a : Atom L) (z : ℕ) :
    z ∈ (encodeAtom a).vars ↔ z ∈ a.vars := by
  simp only [encodeAtom, mem_vars_foldl_node, Unification.Term.vars, Finset.notMem_empty,
    false_or, List.mem_ofFn, mem_atom_vars]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, (mem_vars_encodeTerm _ z).mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨_, ⟨i, rfl⟩, (mem_vars_encodeTerm _ z).mpr h⟩

private theorem encodeTerm_injective {L : FirstOrder.Language.{u, v}} :
    Function.Injective (encodeTerm (L := L)) := by
  intro t
  induction t with
  | var x =>
    intro t' h
    cases t' with
    | var y =>
      rw [encodeTerm_var, encodeTerm_var, Unification.Term.var.injEq] at h
      rw [h]
    | func g us =>
      rw [encodeTerm_var, encodeTerm_func] at h
      exact absurd h.symm foldl_node_const_ne_var
  | func f ts ih =>
    intro t' h
    cases t' with
    | var y =>
      rw [encodeTerm_var, encodeTerm_func] at h
      exact absurd h foldl_node_const_ne_var
    | func g us =>
      rw [encodeTerm_func, encodeTerm_func] at h
      obtain ⟨hc, hl⟩ := foldl_node_const_inj h
      rw [Sum.inl.injEq, Sigma.mk.inj_iff] at hc
      obtain ⟨rfl, hfg⟩ := hc
      cases hfg
      have := List.ofFn_inj.mp hl
      congr
      funext i
      exact ih i (congrFun this i)

private theorem eq_var_of_encodeTerm_eq_var {L : FirstOrder.Language.{u, v}} {t : L.Term ℕ}
    {x : ℕ} (h : encodeTerm t = .var x) : t = .var x :=
  encodeTerm_injective (h.trans (encodeTerm_var x).symm)

/-! ### Well-formed encodings -/

/-- Encodings of first-order terms (deficit `0`) and of function symbols applied to too few
encoded arguments (the deficit counts the missing arguments). -/
private inductive WF {L : FirstOrder.Language.{u, v}} : Unification.Term (Symbol L) → ℕ → Prop
  | var (x : ℕ) : WF (.var x) 0
  | func {n : ℕ} (f : L.Functions n) : WF (.const (.inl ⟨n, f⟩)) n
  | node {l r : Unification.Term (Symbol L)} {k : ℕ} : WF l (k + 1) → WF r 0 → WF (.node l r) k

private theorem wf_foldl {L : FirstOrder.Language.{u, v}} :
    ∀ (l : List (Unification.Term (Symbol L))) (h : Unification.Term (Symbol L)) (k : ℕ),
      (∀ t ∈ l, WF t 0) → WF h (k + l.length) → WF (l.foldl Unification.Term.node h) k
  | [], _, _, _, hh => hh
  | t :: l, h, k, hl, hh => by
    rw [List.foldl_cons]
    refine wf_foldl l _ k (fun t' ht' ↦ hl t' (List.mem_cons_of_mem _ ht')) ?_
    refine WF.node ?_ (hl t List.mem_cons_self)
    rw [List.length_cons, ← Nat.add_assoc] at hh
    exact hh

private theorem wf_encodeTerm {L : FirstOrder.Language.{u, v}} (t : L.Term ℕ) :
    WF (encodeTerm t) 0 := by
  induction t with
  | var x =>
    rw [encodeTerm_var]
    exact .var x
  | func f ts ih =>
    rw [encodeTerm_func]
    refine wf_foldl _ _ 0 ?_ ?_
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact ih i
    · rw [List.length_ofFn, Nat.zero_add]
      exact .func f

private theorem wf_unique {L : FirstOrder.Language.{u, v}} {t : Unification.Term (Symbol L)}
    {k k' : ℕ} (h : WF t k) (h' : WF t k') : k = k' := by
  induction h generalizing k' with
  | var x => cases h'; rfl
  | func f => cases h'; rfl
  | node _ _ ihl _ =>
    cases h' with
    | node hl' _ =>
      have := ihl hl'
      omega

private theorem wf_of_wf_subst {L : FirstOrder.Language.{u, v}}
    {η : Unification.Subst (Symbol L)} (hη : ∀ x, WF (η x) 0) :
    ∀ {t : Unification.Term (Symbol L)} {k : ℕ}, WF (t.subst η) k → WF t k
  | .var x, k, h => by
    rw [Unification.Term.subst_var] at h
    obtain rfl := wf_unique h (hη x)
    exact .var x
  | .const c, k, h => h
  | .node l r, k, h => by
    rw [Unification.Term.subst_node] at h
    cases h with
    | node hl hr => exact .node (wf_of_wf_subst hη hl) (wf_of_wf_subst hη hr)

private theorem encodeTerm_func_list {L : FirstOrder.Language.{u, v}} {n : ℕ}
    (f : L.Functions n) (us : List (L.Term ℕ)) (hn : us.length = n) :
    ∃ u, encodeTerm u = (us.map encodeTerm).foldl Unification.Term.node
      (Unification.Term.const (.inl ⟨n, f⟩)) := by
  subst hn
  refine ⟨.func f fun i ↦ us[i], ?_⟩
  rw [encodeTerm_func]
  congr 1
  apply List.ext_getElem <;> simp

private theorem wf_spine {L : FirstOrder.Language.{u, v}} {t : Unification.Term (Symbol L)}
    {k : ℕ} (h : WF t k) :
    (∃ x, t = .var x ∧ k = 0) ∨
      ∃ (n : ℕ) (f : L.Functions n) (us : List (L.Term ℕ)), us.length + k = n ∧
        t = (us.map encodeTerm).foldl Unification.Term.node
          (Unification.Term.const (.inl ⟨n, f⟩)) := by
  induction h with
  | var x => exact .inl ⟨x, rfl, rfl⟩
  | func f => exact .inr ⟨_, f, [], by simp, rfl⟩
  | @node l r k _ _ ihl ihr =>
    right
    rcases ihl with ⟨x, -, hk⟩ | ⟨n, f, us, hn, rfl⟩
    · omega
    · obtain ⟨u, rfl⟩ : ∃ u : L.Term ℕ, encodeTerm u = r := by
        rcases ihr with ⟨y, rfl, -⟩ | ⟨m, g, vs, hm, rfl⟩
        · exact ⟨.var y, encodeTerm_var y⟩
        · exact encodeTerm_func_list g vs (by omega)
      refine ⟨n, f, us ++ [u], by simp; omega, ?_⟩
      simp [List.foldl_append]

private theorem exists_encodeTerm_of_wf {L : FirstOrder.Language.{u, v}}
    {t : Unification.Term (Symbol L)} (h : WF t 0) : ∃ u, encodeTerm u = t := by
  rcases wf_spine h with ⟨x, rfl, -⟩ | ⟨n, f, us, hn, rfl⟩
  · exact ⟨.var x, encodeTerm_var x⟩
  · exact encodeTerm_func_list f us (by omega)

/-- A substitution `s` through which the encoding of a first-order substitution `η` factors, as
`encS η = s ≫ encS η`, consists of encodings of first-order terms. -/
private theorem exists_decode {L : FirstOrder.Language.{u, v}}
    {s : Unification.Subst (Symbol L)} {η : Substitution L}
    (h : encS η = Unification.Subst.comp s (encS η)) : ∃ θ : Substitution L, encS θ = s := by
  have hx : ∀ x, ∃ u, encodeTerm u = s x := fun x ↦ by
    apply exists_encodeTerm_of_wf
    apply wf_of_wf_subst (η := encS η) fun y ↦ wf_encodeTerm (η y)
    have hx := congrFun h x
    simp only [Unification.Subst.comp] at hx
    rw [← hx]
    exact wf_encodeTerm (η x)
  choose θ hθ using hx
  exact ⟨θ, funext hθ⟩

/-! ### Most general unifiers -/

private theorem mem_eqVars {C : Type*} {E : Unification.Equations C}
    {e : Unification.Term C × Unification.Term C} (he : e ∈ E) :
    e.1.vars ⊆ Unification.eqVars E ∧ e.2.vars ⊆ Unification.eqVars E := by
  induction E with
  | nil => simp at he
  | cons e' E ih =>
    simp only [Unification.eqVars]
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun z hz ↦ by simp [hz], fun z hz ↦ by simp [hz]⟩
    · obtain ⟨h₁, h₂⟩ := ih he
      exact ⟨fun z hz ↦ by simp [h₁ hz], fun z hz ↦ by simp [h₂ hz]⟩

private theorem exists_var_of_subst_eq_var {C : Type*} {t : Unification.Term C}
    {s : Unification.Subst C} {x : ℕ} (h : t.subst s = .var x) : ∃ z, t = .var z := by
  cases t with
  | var z => exact ⟨z, rfl⟩
  | const c => simp at h
  | node l r => simp at h

private theorem eq_var_of_subst_eq_self {C : Type*} {τ : Unification.Subst C} :
    ∀ {t : Unification.Term C}, t.subst τ = t → ∀ y ∈ t.vars, τ y = .var y
  | .var x, h, y, hy => by
    simp only [Unification.Term.vars, Finset.mem_singleton] at hy
    subst hy
    exact h
  | .const _, _, y, hy => by simp [Unification.Term.vars] at hy
  | .node l r, h, y, hy => by
    simp only [Unification.Term.subst_node, Unification.Term.node.injEq] at h
    simp only [Unification.Term.vars, Finset.mem_union] at hy
    rcases hy with hy | hy
    · exact eq_var_of_subst_eq_self h.1 y hy
    · exact eq_var_of_subst_eq_self h.2 y hy

/-- An idempotent, relevant, strongly most general unifier, from `unify`. -/
private theorem exists_strong_mgu {C : Type*} {E : Unification.Equations C}
    {τ₀ : Unification.Subst C} (h₀ : Unification.Unifies τ₀ E) :
    ∃ s : Unification.Subst C, Unification.Unifies s E ∧
      (∀ τ, Unification.Unifies τ E → τ = Unification.Subst.comp s τ) ∧
      (∀ x, (s x).vars ⊆ insert x (Unification.eqVars E)) ∧
      (∀ x, x ∉ Unification.eqVars E → s x = .var x) := by
  classical
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Unification.unify_isSome_iff.mpr ⟨τ₀, h₀⟩)
  have hstrong : ∀ τ, Unification.Unifies τ E → τ = Unification.Subst.comp s τ :=
    fun τ hτ ↦ Unification.unify_eq_some_comp hs hτ
  refine ⟨s, Unification.unifies_unify hs, hstrong, Unification.vars_unify_subset E s hs,
    fun x hx ↦ ?_⟩
  have hunif : Unification.Unifies (Function.update s x (.var x)) E := by
    intro e he
    have hagree : ∀ t : Unification.Term C, t.vars ⊆ Unification.eqVars E →
        t.subst (Function.update s x (.var x)) = t.subst s := fun t ht ↦
      Unification.Term.subst_congr fun y hy ↦
        Function.update_of_ne (fun hyx ↦ hx (by rw [← hyx]; exact ht hy)) _ _
    rw [hagree _ (mem_eqVars he).1, hagree _ (mem_eqVars he).2]
    exact Unification.unifies_unify hs e he
  have key := congrFun (hstrong _ hunif) x
  simp only [Function.update_self, Unification.Subst.comp] at key
  obtain ⟨z, hz⟩ := exists_var_of_subst_eq_var key.symm
  rw [hz, Unification.Term.subst_var] at key
  by_cases hzx : z = x
  · rw [hz, hzx]
  · rw [Function.update_of_ne hzx] at key
    have hidem := congrFun (Unification.unify_comp_self hs) x
    simp only [Unification.Subst.comp, hz, Unification.Term.subst_var] at hidem
    rw [hidem, Unification.Term.var.injEq] at key
    exact absurd key.symm hzx

private theorem isMGU_comp_perm {C : Type*} {s : Unification.Subst C}
    {E : Unification.Equations C} (h : Unification.IsMGU s E) (ρ : Equiv.Perm ℕ) :
    Unification.IsMGU (Unification.Subst.comp s fun x ↦ .var (ρ x)) E := by
  refine ⟨fun e he ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [Unification.Subst.subst_comp, Unification.Subst.subst_comp, h.1 e he]
  · obtain ⟨r, rfl⟩ := h.2 τ hτ
    refine ⟨fun x ↦ r (ρ.symm x), ?_⟩
    rw [Unification.Subst.comp_assoc]
    congr 1
    funext x
    simp [Unification.Subst.comp]

/-! ### Schedules: positions and clauses, without unifiers -/

/-- Replace the entry at position `p` of `O` by the list `B`. -/
private def splice {α : Type*} (O : List α) (p : ℕ) (B : List α) : List α :=
  O.take p ++ B ++ O.drop (p + 1)

private theorem splice_append_cons {α : Type*} (X W B : List α) (a : α) :
    splice (X ++ a :: W) X.length B = X ++ B ++ W := by
  simp [splice]

private theorem exists_decomp {α : Type*} {O : List α} {p : ℕ} (hp : p < O.length) :
    ∃ X a W, O = X ++ a :: W ∧ X.length = p := by
  refine ⟨O.take p, O[p], O.drop (p + 1), ?_, by simp; omega⟩
  rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]

/-- The pending original atoms after resolving according to a schedule. -/
private def run {L : FirstOrder.Language.{u, v}} :
    List (Atom L) → List (ℕ × Clause L) → List (Atom L)
  | O, [] => O
  | O, e :: S => run (splice O e.1 e.2.2) S

/-- Every step of the schedule selects a pending atom, and `τ` unifies that atom with the head
of the step's clause. -/
private def Unif {L : FirstOrder.Language.{u, v}} (τ : Unification.Subst (Symbol L)) :
    List (Atom L) → List (ℕ × Clause L) → Prop
  | _, [] => True
  | O, e :: S => (∃ a, O[e.1]? = some a ∧
      (encodeAtom a).subst τ = (encodeAtom e.2.1).subst τ) ∧ Unif τ (splice O e.1 e.2.2) S

private theorem run_append {L : FirstOrder.Language.{u, v}} (D S : List (ℕ × Clause L)) :
    ∀ O : List (Atom L), run O (D ++ S) = run (run O D) S := by
  induction D with
  | nil => intro O; rfl
  | cons e D ih => intro O; exact ih _

private theorem unif_append {L : FirstOrder.Language.{u, v}} (τ : Unification.Subst (Symbol L))
    (D S : List (ℕ × Clause L)) :
    ∀ O : List (Atom L), Unif τ O (D ++ S) ↔ Unif τ O D ∧ Unif τ (run O D) S := by
  induction D with
  | nil => intro O; simp [Unif, run]
  | cons e D ih =>
    intro O
    simp only [List.cons_append, Unif, run, ih, and_assoc]

private theorem unif_cons {L : FirstOrder.Language.{u, v}} {τ : Unification.Subst (Symbol L)}
    {O : List (Atom L)} {p : ℕ} {a : Atom L} (h : O[p]? = some a) (c : Clause L)
    (S : List (ℕ × Clause L)) :
    Unif τ O ((p, c) :: S) ↔
      (encodeAtom a).subst τ = (encodeAtom c.1).subst τ ∧ Unif τ (splice O p c.2) S := by
  simp [Unif, h]

private theorem unif_comp {L : FirstOrder.Language.{u, v}} {τ : Unification.Subst (Symbol L)}
    (r : Unification.Subst (Symbol L)) :
    ∀ {S : List (ℕ × Clause L)} {O : List (Atom L)}, Unif τ O S →
      Unif (Unification.Subst.comp τ r) O S
  | [], _, _ => trivial
  | _ :: _, _, ⟨⟨a, ha, he⟩, hS⟩ =>
    ⟨⟨a, ha, by rw [Unification.Subst.subst_comp, Unification.Subst.subst_comp, he]⟩,
      unif_comp r hS⟩

/-- **Switching to the front.** A schedule that resolves every pending atom can be reordered to
start by resolving any prescribed pending atom, keeping the final atoms, the unifiers, the length
and the multiset of clauses. -/
private theorem exists_front {L : FirstOrder.Language.{u, v}} :
    ∀ (S : List (ℕ × Clause L)) (O : List (Atom L)) (p : ℕ) (τ₀ : Unification.Subst (Symbol L)),
      p < O.length → Unif τ₀ O S → run O S = [] →
      ∃ (c : Clause L) (S' : List (ℕ × Clause L)),
        run O ((p, c) :: S') = run O S ∧ (∀ τ, Unif τ O ((p, c) :: S') ↔ Unif τ O S) ∧
        S'.length + 1 = S.length ∧ (c :: S'.map Prod.snd).Perm (S.map Prod.snd)
  | [], O, p, _, hp, _, hrun => by
    simp only [run] at hrun
    simp [hrun] at hp
  | (q, c) :: S, O, p, τ₀, hp, hU, hrun => by
    by_cases hqp : q = p
    · subst hqp
      exact ⟨c, S, rfl, fun _ ↦ Iff.rfl, rfl, .refl _⟩
    obtain ⟨⟨b, hb, -⟩, hU'⟩ := hU
    simp only [run] at hrun
    have hq : q < O.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hb
      cases hb
    rcases Nat.lt_or_gt_of_ne hqp with hlt | hgt
    · obtain ⟨X, b', W, rfl, rfl⟩ := exists_decomp hq
      have hW : p - X.length - 1 < W.length := by simp at hp; omega
      obtain ⟨Y, a, Z, rfl, hY⟩ := exists_decomp hW
      have hb' : (X ++ b' :: (Y ++ a :: Z))[X.length]? = some b' := by simp
      have hO₁ : splice (X ++ b' :: (Y ++ a :: Z)) X.length c.2 = (X ++ c.2 ++ Y) ++ a :: Z := by
        rw [splice_append_cons]; simp
      have hp₁ : (X ++ c.2 ++ Y).length < ((X ++ c.2 ++ Y) ++ a :: Z).length := by simp
      simp only at hU' hrun
      rw [hO₁] at hU' hrun
      obtain ⟨c', S', h₁, h₂, h₃, h₄⟩ := exists_front S _ _ τ₀ hp₁ hU' hrun
      have hre : X ++ b' :: (Y ++ a :: Z) = (X ++ b' :: Y) ++ a :: Z := by simp
      have hpX : p = (X ++ b' :: Y).length := by simp; omega
      have e1 : (X ++ b' :: (Y ++ a :: Z))[p]? = some a := by rw [hre, hpX]; simp
      have e2 : splice (X ++ b' :: (Y ++ a :: Z)) p c'.2 = X ++ b' :: (Y ++ c'.2 ++ Z) := by
        rw [hre, hpX, splice_append_cons]; simp
      have e3 : (X ++ b' :: (Y ++ c'.2 ++ Z))[X.length]? = some b' := by simp
      have e4 : splice (X ++ b' :: (Y ++ c'.2 ++ Z)) X.length c.2 =
          X ++ c.2 ++ (Y ++ c'.2 ++ Z) := splice_append_cons _ _ _ _
      have e5 : ((X ++ c.2 ++ Y) ++ a :: Z)[(X ++ c.2 ++ Y).length]? = some a := by simp
      have e6 : splice ((X ++ c.2 ++ Y) ++ a :: Z) (X ++ c.2 ++ Y).length c'.2 =
          X ++ c.2 ++ (Y ++ c'.2 ++ Z) := by
        rw [splice_append_cons]; simp
      refine ⟨c', (X.length, c) :: S', ?_, fun τ ↦ ?_, by simp [← h₃], ?_⟩
      · simp only [run] at h₁ ⊢
        rw [e6] at h₁
        rw [e2, e4, hO₁, ← h₁]
      · rw [unif_cons e1, e2, unif_cons e3, e4, unif_cons hb', hO₁, ← h₂ τ, unif_cons e5, e6]
        tauto
      · simp only [List.map_cons]
        exact (List.Perm.swap c c' _).trans (h₄.cons c)
    · obtain ⟨X, a, W, rfl, rfl⟩ := exists_decomp hp
      have hW : q - X.length - 1 < W.length := by simp at hq; omega
      obtain ⟨Y, b', Z, rfl, hY⟩ := exists_decomp hW
      have hre : X ++ a :: (Y ++ b' :: Z) = (X ++ a :: Y) ++ b' :: Z := by simp
      have hqX : q = (X ++ a :: Y).length := by simp; omega
      have hb' : (X ++ a :: (Y ++ b' :: Z))[q]? = some b' := by rw [hre, hqX]; simp
      have hO₁ : splice (X ++ a :: (Y ++ b' :: Z)) q c.2 = X ++ a :: (Y ++ c.2 ++ Z) := by
        rw [hre, hqX, splice_append_cons]; simp
      have hp₁ : X.length < (X ++ a :: (Y ++ c.2 ++ Z)).length := by simp
      simp only at hU' hrun
      rw [hO₁] at hU' hrun
      obtain ⟨c', S', h₁, h₂, h₃, h₄⟩ := exists_front S _ _ τ₀ hp₁ hU' hrun
      have e1 : (X ++ a :: (Y ++ b' :: Z))[X.length]? = some a := by simp
      have e2 : splice (X ++ a :: (Y ++ b' :: Z)) X.length c'.2 = (X ++ c'.2 ++ Y) ++ b' :: Z := by
        rw [splice_append_cons]; simp
      have e3 : ((X ++ c'.2 ++ Y) ++ b' :: Z)[(X ++ c'.2 ++ Y).length]? = some b' := by simp
      have e4 : splice ((X ++ c'.2 ++ Y) ++ b' :: Z) (X ++ c'.2 ++ Y).length c.2 =
          X ++ c'.2 ++ (Y ++ c.2 ++ Z) := by
        rw [splice_append_cons]; simp
      have e5 : (X ++ a :: (Y ++ c.2 ++ Z))[X.length]? = some a := by simp
      have e6 : splice (X ++ a :: (Y ++ c.2 ++ Z)) X.length c'.2 =
          X ++ c'.2 ++ (Y ++ c.2 ++ Z) := splice_append_cons _ _ _ _
      refine ⟨c', ((X ++ c'.2 ++ Y).length, c) :: S', ?_, fun τ ↦ ?_, by simp [← h₃], ?_⟩
      · simp only [run] at h₁ ⊢
        rw [e6] at h₁
        rw [e2, e4, hO₁, ← h₁]
      · rw [unif_cons e1, e2, unif_cons e3, e4, unif_cons hb', hO₁, ← h₂ τ, unif_cons e5, e6]
        tauto
      · simp only [List.map_cons]
        exact (List.Perm.swap c c' _).trans (h₄.cons c)

/-! ### Derivations as schedules -/

/-- The schedule of a derivation: its selected positions and input clauses. -/
private def sched {L : FirstOrder.Language.{u, v}} (d : List (Step L)) : List (ℕ × Clause L) :=
  d.map fun s ↦ (s.selected.val, s.input)

private theorem sched_snoc {L : FirstOrder.Language.{u, v}} (d : List (Step L)) (s : Step L) :
    sched (d ++ [s]) = sched d ++ [(s.selected.val, s.input)] := by
  simp [sched]

private theorem map_snd_sched {L : FirstOrder.Language.{u, v}} (d : List (Step L)) :
    (sched d).map Prod.snd = d.map Step.input := by
  simp [sched]

private theorem terminal_snoc {L : FirstOrder.Language.{u, v}} (Q₀ : Query L)
    (d : List (Step L)) (s : Step L) : terminal Q₀ (d ++ [s]) = s.after := by
  simp [terminal]

private theorem composedSubstitution_nil {L : FirstOrder.Language.{u, v}} :
    composedSubstitution (L := L) [] = Term.var := rfl

private theorem composedSubstitution_snoc {L : FirstOrder.Language.{u, v}} (d : List (Step L))
    (s : Step L) :
    composedSubstitution (d ++ [s]) = fun x ↦ (composedSubstitution d x).subst s.substitution := by
  simp [composedSubstitution, List.foldl_append]

private theorem composedSubstitution_eq_var {L : FirstOrder.Language.{u, v}} {x : ℕ}
    {d : List (Step L)} (h : ∀ t ∈ d, t.substitution x = .var x) :
    composedSubstitution d x = .var x := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton d s ih =>
    rw [composedSubstitution_snoc]
    simp only
    rw [ih fun t ht ↦ h t (List.mem_append_left _ ht)]
    exact h s (by simp)

private theorem eq_var_of_notMem_substitutionVars {L : FirstOrder.Language.{u, v}}
    {θ : Substitution L} {x : ℕ} (h : x ∉ substitutionVars θ) : θ x = .var x := by
  by_contra hx
  exact h (Or.inl hx)

private theorem getElem_eq_of_eq_map {L : FirstOrder.Language.{u, v}} {l O : List (Atom L)}
    {γ : Substitution L} (h : l = O.map (·.subst γ)) (i : ℕ) (hi : i < l.length)
    (hi' : i < O.length) : l[i] = O[i].subst γ := by
  subst h
  simp

private theorem resolvent_eq {L : FirstOrder.Language.{u, v}} (s : Step L) (O : List (Atom L))
    (γ : Substitution L) (hbefore : s.before = O.map (·.subst γ))
    (hB : ∀ x ∈ queryVars s.input.2, γ x = .var x) :
    s.resolvent = (splice O s.selected.val s.input.2).map
      (·.subst fun x ↦ (γ x).subst s.substitution) := by
  simp only [Step.resolvent]
  generalize s.selected.val = p
  rw [hbefore, ← List.map_take, ← List.map_drop]
  conv_lhs => rw [← query_subst_eq_self hB]
  simp only [splice, List.map_append, List.map_map, Function.comp_def, atom_subst_subst]

private theorem mem_vars_atom_subst {L : FirstOrder.Language.{u, v}} {b : Atom L}
    {θ : Substitution L} {x : ℕ} (hx : x ∈ (b.subst θ).vars) :
    ∃ y ∈ b.vars, x ∈ (θ y).varFinset := by
  rw [← mem_vars_encodeAtom, encodeAtom_subst] at hx
  obtain ⟨y, hy, hxy⟩ := Unification.Term.exists_of_mem_vars_subst hx
  exact ⟨y, (mem_vars_encodeAtom b y).mp hy, (mem_vars_encodeTerm (θ y) x).mp hxy⟩

/-- A derivation, read as a schedule: its last query is the list of pending original atoms
under the composed substitution, which is a most general unifier of the equations between
selected original atoms and heads; its input clauses are pairwise variable disjoint, and each is a
variant of a program clause, variable disjoint from `Q₀`. -/
private theorem derivation_facts {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}
    {Q₀ : Query L} {d : List (Step L)} (h : Derivation P Q₀ d) :
    terminal Q₀ d = (run Q₀ (sched d)).map (·.subst (composedSubstitution d)) ∧
      Unif (encS (composedSubstitution d)) Q₀ (sched d) ∧
      (∀ τ, Unif τ Q₀ (sched d) →
        ∃ r, τ = Unification.Subst.comp (encS (composedSubstitution d)) r) ∧
      (d.map Step.input).Pairwise (fun c c' ↦ Disjoint (clauseVars c) (clauseVars c')) ∧
      ∀ c ∈ d.map Step.input, IsVariant P c ∧ Disjoint (clauseVars c) (queryVars Q₀) := by
  induction h with
  | nil =>
    refine ⟨?_, trivial, fun τ _ ↦ ⟨τ, ?_⟩, List.Pairwise.nil, by simp⟩
    · simp [terminal, run, sched, composedSubstitution_nil, atom_subst_var]
    · rw [composedSubstitution_nil, encS_var]
      rfl
  | @append d s hist linked step ifr efr ih =>
    obtain ⟨ihterm, ihunif, ihmgu, ihpw, ihcl⟩ := ih
    obtain ⟨hvar, -, -, hmgu, hafter⟩ := step
    have hfix : ∀ x ∈ clauseVars s.input, composedSubstitution d x = .var x := by
      intro x hx
      refine composedSubstitution_eq_var fun t ht ↦ eq_var_of_notMem_substitutionVars ?_
      exact fun hmem ↦ Set.disjoint_left.mp (efr t ht) (Finset.mem_coe.mpr hx) (Or.inr hmem)
    have hfixH : ∀ x ∈ s.input.1.vars, composedSubstitution d x = .var x :=
      fun x hx ↦ hfix x (Finset.mem_union_left _ hx)
    have hfixB : ∀ x ∈ queryVars s.input.2, composedSubstitution d x = .var x :=
      fun x hx ↦ hfix x (Finset.mem_union_right _ hx)
    have hbefore := linked.trans ihterm
    have hlen : s.selected.val < (run Q₀ (sched d)).length := by
      have h₁ := s.selected.isLt
      have h₂ : s.before.length = (run Q₀ (sched d)).length := by
        rw [hbefore, List.length_map]
      omega
    have ha : (run Q₀ (sched d))[s.selected.val]? = some (run Q₀ (sched d))[s.selected.val] :=
      List.getElem?_eq_getElem hlen
    have hsel : s.before[s.selected] =
        ((run Q₀ (sched d))[s.selected.val]).subst (composedSubstitution d) :=
      getElem_eq_of_eq_map hbefore _ _ hlen
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [terminal_snoc, hafter, resolvent_eq s _ _ hbefore hfixB, sched_snoc, run_append,
        composedSubstitution_snoc]
      rfl
    · rw [sched_snoc, unif_append, composedSubstitution_snoc, encS_comp]
      refine ⟨unif_comp _ ihunif, ⟨_, ha, ?_⟩, trivial⟩
      dsimp only
      rw [Unification.Subst.subst_comp, Unification.Subst.subst_comp,
        ← encodeAtom_subst (a := (run Q₀ (sched d))[s.selected.val]),
        ← encodeAtom_subst (a := s.input.1), atom_subst_eq_self hfixH, ← hsel]
      exact hmgu.1 _ (List.mem_singleton_self _)
    · intro τ hτ
      rw [sched_snoc, unif_append] at hτ
      obtain ⟨hτ₁, hτ₂⟩ := hτ
      obtain ⟨r₁, rfl⟩ := ihmgu τ hτ₁
      rw [unif_cons ha] at hτ₂
      have hr₁ : Unification.Unifies r₁
          [(encodeAtom s.before[s.selected], encodeAtom s.input.1)] := by
        intro e he
        rw [List.mem_singleton] at he
        subst he
        simp only
        rw [hsel, encodeAtom_subst, ← Unification.Subst.subst_comp, hτ₂.1,
          Unification.Subst.subst_comp, ← encodeAtom_subst, atom_subst_eq_self hfixH]
      obtain ⟨r₂, rfl⟩ := hmgu.2 r₁ hr₁
      refine ⟨r₂, ?_⟩
      rw [composedSubstitution_snoc, encS_comp, Unification.Subst.comp_assoc]
    · rw [List.map_append, List.pairwise_append]
      refine ⟨ihpw, List.pairwise_singleton _ _, fun c hc c' hc' ↦ ?_⟩
      rw [List.map_singleton, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact (Finset.disjoint_coe.mp (Set.disjoint_union_right.mp (efr t ht)).1).symm
    · intro c hc
      rw [List.map_append, List.mem_append] at hc
      rcases hc with hc | hc
      · exact ihcl c hc
      · rw [List.map_singleton, List.mem_singleton] at hc
        subst hc
        exact ⟨hvar, ifr⟩

private theorem derivation_snoc {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}
    {Q₀ : Query L} {d : List (Step L)} {s : Step L} (h : Derivation P Q₀ (d ++ [s])) :
    Derivation P Q₀ d ∧ s.before = terminal Q₀ d ∧ s.Valid P ∧
      Disjoint (clauseVars s.input) (queryVars Q₀) ∧
      ∀ t ∈ d, Disjoint (↑(clauseVars s.input) : Set ℕ)
        ((↑(clauseVars t.input) : Set ℕ) ∪ substitutionVars t.substitution) := by
  generalize he : d ++ [s] = e at h
  cases h with
  | nil => simp at he
  | @append d₁ s₁ hist linked step ifr efr =>
    have hl : d.length = d₁.length := by
      have := congrArg List.length he
      simp only [List.length_append, List.length_singleton] at this
      exact Nat.succ_injective this
    obtain ⟨rfl, h₂⟩ := List.append_inj he hl
    obtain rfl : s = s₁ := List.singleton_inj.mp h₂
    exact ⟨hist, linked, step, ifr, efr⟩

/-! ### Building a derivation via a selection rule -/

private theorem selectionRule_congr {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}
    {Q₀ : Query L} (R : SelectionRule P Q₀) {d₁ d₂ : List (Step L)} (h : d₁ = d₂)
    (h₁ : Derivation P Q₀ d₁) (h₁' : terminal Q₀ d₁ ≠ []) (h₂ : Derivation P Q₀ d₂)
    (h₂' : terminal Q₀ d₂ ≠ []) : (R d₁ h₁ h₁').val = (R d₂ h₂ h₂').val := by
  subst h
  rfl

private theorem via_snoc {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)} {Q₀ : Query L}
    {R : SelectionRule P Q₀} {d : List (Step L)} {s : Step L} (hv : Via P Q₀ R d)
    (hd : Derivation P Q₀ d) (hne : terminal Q₀ d ≠ [])
    (hs : s.selected.val = (R d hd hne).val) : Via P Q₀ R (d ++ [s]) := by
  intro i hp hne'
  have hi : i.val < d.length + 1 := by simpa using i.isLt
  rcases Nat.lt_or_ge i.val d.length with hlt | hge
  · have htake : (d ++ [s]).take i.val = d.take i.val := List.take_append_of_le_length hlt.le
    rw [selectionRule_congr R htake hp hne' (htake ▸ hp) (htake ▸ hne'), hv ⟨i.val, hlt⟩]
    have heq : (d ++ [s])[i] = d[i.val] := List.getElem_append_left hlt
    rw [heq]
    rfl
  · have hi' : i.val = d.length := by omega
    have htake : (d ++ [s]).take i.val = d := by rw [hi']; simp
    rw [selectionRule_congr R htake hp hne' hd hne, ← hs]
    have heq : (d ++ [s])[i] = s := by
      rw [Fin.getElem_fin, List.getElem_append_right hge]
      simp [hi']
    rw [heq]

/-- The step selecting position `p` of `before` with input clause `c` and unifier `θ`. -/
private def mkStep {L : FirstOrder.Language.{u, v}} (before : Query L) (p : Fin before.length)
    (c : Clause L) (θ : Substitution L) : Step L :=
  ⟨before, p, c, θ, (before.take p.val ++ c.2 ++ before.drop (p.val + 1)).map (·.subst θ)⟩

/-- The invariant of the construction: a derivation `d'` via `R`, whose composed substitution
is a strongly most general unifier of its equations, and a schedule `S` completing its schedule
to a reordering of the target schedule `S₀`, with the same unifiers and clauses. -/
private structure Inv {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) (Q₀ : Query L)
    (R : SelectionRule P Q₀) (S₀ : List (ℕ × Clause L)) (d' : List (Step L))
    (S : List (ℕ × Clause L)) : Prop where
  deriv : Derivation P Q₀ d'
  via : Via P Q₀ R d'
  term : terminal Q₀ d' = (run Q₀ (sched d')).map (·.subst (composedSubstitution d'))
  strong : ∀ τ, Unif τ Q₀ (sched d') →
    τ = Unification.Subst.comp (encS (composedSubstitution d')) τ
  unif : Unif (encS (composedSubstitution d')) Q₀ (sched d')
  run_eq : run Q₀ (sched d' ++ S) = []
  equiv : ∀ τ, Unif τ Q₀ (sched d' ++ S) ↔ Unif τ Q₀ S₀
  perm : ((sched d' ++ S).map Prod.snd).Perm (S₀.map Prod.snd)
  vars_term : ∀ x ∈ queryVars (terminal Q₀ d'),
    x ∈ queryVars Q₀ ∨ ∃ t ∈ d', x ∈ clauseVars t.input
  vars_subst : ∀ t ∈ d', ∀ x ∈ substitutionVars t.substitution,
    x ∈ queryVars Q₀ ∨ ∃ t' ∈ d', x ∈ clauseVars t'.input

private theorem inv_nil {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)} {Q₀ : Query L}
    (R : SelectionRule P Q₀) {S₀ : List (ℕ × Clause L)} (hrun : run Q₀ S₀ = []) :
    Inv P Q₀ R S₀ [] S₀ where
  deriv := .nil
  via := fun i ↦ i.elim0
  term := by simp [terminal, run, sched, composedSubstitution_nil, atom_subst_var]
  strong := fun τ _ ↦ by
    rw [composedSubstitution_nil, encS_var]
    rfl
  unif := trivial
  run_eq := by simpa [sched] using hrun
  equiv := fun τ ↦ by simp [sched]
  perm := by simp [sched]
  vars_term := fun x hx ↦ .inl hx
  vars_subst := fun t ht ↦ by simp at ht

private theorem sched_snoc_mkStep {L : FirstOrder.Language.{u, v}} (d : List (Step L))
    (b : Query L) (p : Fin b.length) (c : Clause L) (θ : Substitution L) :
    sched (d ++ [mkStep b p c θ]) = sched d ++ [(p.val, c)] :=
  sched_snoc _ _

private theorem composedSubstitution_snoc_mkStep {L : FirstOrder.Language.{u, v}}
    (d : List (Step L)) (b : Query L) (p : Fin b.length) (c : Clause L) (θ : Substitution L) :
    composedSubstitution (d ++ [mkStep b p c θ]) = fun x ↦ (composedSubstitution d x).subst θ :=
  composedSubstitution_snoc _ _

/-- **One step of the construction.** Resolve the atom chosen by `R` with the clause that the
reordered schedule assigns to it, using an idempotent, relevant, most general unifier. -/
private theorem inv_step {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)} {Q₀ : Query L}
    {R : SelectionRule P Q₀} {S₀ : List (ℕ × Clause L)} {σ : Substitution L}
    (hσ : Unif (encS σ) Q₀ S₀)
    (hpw : (S₀.map Prod.snd).Pairwise fun c c' ↦ Disjoint (clauseVars c) (clauseVars c'))
    (hcl : ∀ c ∈ S₀.map Prod.snd, IsVariant P c ∧ Disjoint (clauseVars c) (queryVars Q₀))
    {d' : List (Step L)} {e : ℕ × Clause L} {S : List (ℕ × Clause L)}
    (hinv : Inv P Q₀ R S₀ d' (e :: S)) :
    ∃ (st : Step L) (S' : List (ℕ × Clause L)), Inv P Q₀ R S₀ (d' ++ [st]) S' ∧
      S'.length = S.length := by
  have hU₀ := (hinv.equiv _).mpr hσ
  rw [unif_append] at hU₀
  obtain ⟨hUd, hUO⟩ := hU₀
  have hrunO : run (run Q₀ (sched d')) (e :: S) = [] := by
    rw [← run_append]
    exact hinv.run_eq
  have hsig : encS σ = Unification.Subst.comp (encS (composedSubstitution d')) (encS σ) :=
    hinv.strong _ hUd
  have hlenT : (terminal Q₀ d').length = (run Q₀ (sched d')).length := by
    rw [hinv.term, List.length_map]
  have hne : terminal Q₀ d' ≠ [] := by
    intro h
    obtain ⟨⟨b, hb, -⟩, -⟩ := hUO
    rw [h, List.length_nil, eq_comm, List.length_eq_zero_iff] at hlenT
    rw [hlenT] at hb
    simp at hb
  obtain ⟨p, hp⟩ : ∃ p, p = R d' hinv.deriv hne := ⟨_, rfl⟩
  have hpO : p.val < (run Q₀ (sched d')).length := by
    have := p.isLt
    omega
  obtain ⟨c, S', h₁, h₂, h₃, h₄⟩ := exists_front (e :: S) _ p.val (encS σ) hpO hUO hrunO
  obtain ⟨⟨a, ha, hac⟩, -⟩ := (h₂ _).mpr hUO
  simp only at ha hac
  have hOa : (run Q₀ (sched d'))[p.val] = a := by
    rw [List.getElem?_eq_getElem hpO] at ha
    exact Option.some.inj ha
  have hA : (terminal Q₀ d')[p] = a.subst (composedSubstitution d') := by
    rw [← hOa]
    exact getElem_eq_of_eq_map hinv.term _ _ hpO
  -- the clause `c` is fresh
  have hperm : ((sched d' ++ (p.val, c) :: S').map Prod.snd).Perm (S₀.map Prod.snd) := by
    refine List.Perm.trans ?_ hinv.perm
    simp only [List.map_append, List.map_cons]
    exact List.Perm.append_left _ h₄
  have hpw' : ((sched d' ++ (p.val, c) :: S').map Prod.snd).Pairwise
      fun c c' ↦ Disjoint (clauseVars c) (clauseVars c') :=
    (hperm.pairwise_iff fun h ↦ h.symm).mpr hpw
  obtain ⟨hcvar, hcQ₀⟩ := hcl c (hperm.subset (by simp))
  have hcd' : ∀ t ∈ d', Disjoint (clauseVars t.input) (clauseVars c) := by
    rw [List.map_append, List.pairwise_append, map_snd_sched] at hpw'
    intro t ht
    exact hpw'.2.2 t.input (List.mem_map_of_mem ht) c (by simp)
  have hnotV : ∀ x ∈ clauseVars c,
      ¬ (x ∈ queryVars Q₀ ∨ ∃ t ∈ d', x ∈ clauseVars t.input) := by
    rintro x hx (h | ⟨t, ht, hxt⟩)
    · exact Finset.disjoint_left.mp hcQ₀ hx h
    · exact Finset.disjoint_left.mp (hcd' t ht) hxt hx
  have hcfix : ∀ x ∈ clauseVars c, composedSubstitution d' x = .var x := fun x hx ↦
    composedSubstitution_eq_var fun t ht ↦ eq_var_of_notMem_substitutionVars fun hm ↦
      hnotV x hx (hinv.vars_subst t ht x hm)
  have hcterm : Disjoint (clauseVars c) (queryVars (terminal Q₀ d')) :=
    Finset.disjoint_left.mpr fun x hx hxt ↦ hnotV x hx (hinv.vars_term x hxt)
  -- a most general unifier of the selected atom and the head of `c`
  have hE : Unification.Unifies (encS σ)
      [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)] := by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    change (encodeAtom (terminal Q₀ d')[p]).subst (encS σ) = (encodeAtom c.1).subst (encS σ)
    rw [hA, encodeAtom_subst, ← Unification.Subst.subst_comp, ← hsig, hac]
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := exists_strong_mgu hE
  obtain ⟨θ, hθ⟩ := exists_decode (hs₂ _ hE)
  have hθsupp : ∀ y, θ y ≠ .var y →
      y ∈ Unification.eqVars [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)] := by
    intro y hy
    by_contra hn
    apply hy
    apply eq_var_of_encodeTerm_eq_var
    rw [← hs₄ y hn]
    exact congrFun hθ y
  have hθvars : ∀ y, ∀ x ∈ (θ y).varFinset, x = y ∨
      x ∈ Unification.eqVars [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)] := by
    intro y x hx
    have hx' : x ∈ (s y).vars := by
      rw [← congrFun hθ y]
      exact (mem_vars_encodeTerm _ _).mpr hx
    exact Finset.mem_insert.mp (hs₃ y hx')
  have hEv : ∀ x ∈ Unification.eqVars [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)],
      x ∈ queryVars (terminal Q₀ d') ∨ x ∈ clauseVars c := by
    intro x hx
    simp only [Unification.eqVars, Finset.union_empty, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact .inl (mem_queryVars.mpr ⟨_, List.getElem_mem _, (mem_vars_encodeAtom _ _).mp hx⟩)
    · exact .inr (Finset.mem_union_left _ ((mem_vars_encodeAtom _ _).mp hx))
  -- the new step
  have hvalid : (mkStep (terminal Q₀ d') p c θ).Valid P := by
    refine ⟨hcvar, hcterm, ?_, ?_, rfl⟩
    · exact (Finset.finite_toSet _).subset fun y hy ↦ hθsupp y hy
    · change Unification.IsMGU (encS θ) _
      rw [hθ]
      exact ⟨hs₁, fun τ hτ ↦ ⟨τ, hs₂ τ hτ⟩⟩
  have hefr : ∀ t ∈ d', Disjoint (↑(clauseVars c) : Set ℕ)
      ((↑(clauseVars t.input) : Set ℕ) ∪ substitutionVars t.substitution) := by
    intro t ht
    refine Set.disjoint_left.mpr fun x hx hm ↦ ?_
    rcases hm with hm | hm
    · exact hnotV x hx (.inr ⟨t, ht, hm⟩)
    · exact hnotV x hx (hinv.vars_subst t ht x hm)
  have hV : ∀ z, (z ∈ queryVars Q₀ ∨ ∃ t ∈ d', z ∈ clauseVars t.input) →
      z ∈ queryVars Q₀ ∨ ∃ t ∈ d' ++ [mkStep (terminal Q₀ d') p c θ], z ∈ clauseVars t.input := by
    rintro z (h | ⟨t, ht, hz⟩)
    · exact .inl h
    · exact .inr ⟨t, List.mem_append_left _ ht, hz⟩
  have hVc : ∀ z ∈ clauseVars c,
      z ∈ queryVars Q₀ ∨ ∃ t ∈ d' ++ [mkStep (terminal Q₀ d') p c θ], z ∈ clauseVars t.input :=
    fun z hz ↦ .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hz⟩
  have hVE : ∀ z ∈ Unification.eqVars [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)],
      z ∈ queryVars Q₀ ∨ ∃ t ∈ d' ++ [mkStep (terminal Q₀ d') p c θ], z ∈ clauseVars t.input :=
    fun z hz ↦ (hEv z hz).elim (fun h ↦ hV z (hinv.vars_term z h)) (hVc z)
  have hcfixH : ∀ x ∈ c.1.vars, composedSubstitution d' x = .var x :=
    fun x hx ↦ hcfix x (Finset.mem_union_left _ hx)
  refine ⟨mkStep (terminal Q₀ d') p c θ, S', ⟨.append _ hinv.deriv rfl hvalid hcQ₀ hefr,
    via_snoc hinv.via hinv.deriv hne (by rw [hp]; rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simpa using h₃⟩
  · rw [terminal_snoc, sched_snoc_mkStep, run_append, composedSubstitution_snoc_mkStep]
    exact resolvent_eq (mkStep (terminal Q₀ d') p c θ) _ _ hinv.term
      fun x hx ↦ hcfix x (Finset.mem_union_right _ hx)
  · intro τ hτ
    rw [sched_snoc_mkStep, unif_append, unif_cons ha] at hτ
    obtain ⟨hτ₁, hτa, -⟩ := hτ
    have hτΓ := hinv.strong τ hτ₁
    have hτE : Unification.Unifies τ [(encodeAtom (terminal Q₀ d')[p], encodeAtom c.1)] := by
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      change (encodeAtom (terminal Q₀ d')[p]).subst τ = (encodeAtom c.1).subst τ
      rw [hA, encodeAtom_subst, ← Unification.Subst.subst_comp, ← hτΓ, hτa]
    rw [composedSubstitution_snoc_mkStep, encS_comp, hθ, Unification.Subst.comp_assoc,
      ← hs₂ τ hτE]
    exact hτΓ
  · rw [sched_snoc_mkStep, unif_append, composedSubstitution_snoc_mkStep, encS_comp, hθ,
      unif_cons ha]
    refine ⟨unif_comp _ hinv.unif, ?_, trivial⟩
    rw [Unification.Subst.subst_comp, Unification.Subst.subst_comp,
      ← encodeAtom_subst (a := a), ← encodeAtom_subst (a := c.1), atom_subst_eq_self hcfixH,
      ← hA]
    exact hs₁ _ (List.mem_singleton_self _)
  · rw [sched_snoc_mkStep, List.append_assoc, List.singleton_append, run_append, h₁, hrunO]
  · intro τ
    rw [sched_snoc_mkStep, List.append_assoc, List.singleton_append, unif_append, h₂,
      ← unif_append]
    exact hinv.equiv τ
  · rw [sched_snoc_mkStep, List.append_assoc, List.singleton_append]
    exact hperm
  · intro x hx
    rw [terminal_snoc] at hx
    obtain ⟨b', hb', hxb'⟩ := mem_queryVars.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨y, hy, hxy⟩ := mem_vars_atom_subst hxb'
    rcases hθvars y x hxy with h | hxE
    · subst h
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact hV x (hinv.vars_term x (mem_queryVars.mpr ⟨b, List.mem_of_mem_take hb, hy⟩))
      · exact hVc x (Finset.mem_union_right _ (mem_queryVars.mpr ⟨b, hb, hy⟩))
      · exact hV x (hinv.vars_term x (mem_queryVars.mpr ⟨b, List.mem_of_mem_drop hb, hy⟩))
    · exact hVE x hxE
  · intro t ht x hx
    rcases List.mem_append.mp ht with ht | ht
    · exact hV x (hinv.vars_subst t ht x hx)
    · rw [List.mem_singleton] at ht
      subst ht
      rcases hx with hx | ⟨y, hy, hxy⟩
      · exact hVE x (hθsupp x hx)
      · rcases hθvars y x hxy with h | h
        · subst h
          exact hVE x (hθsupp x hy)
        · exact hVE x h

private theorem exists_inv_complete {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}
    {Q₀ : Query L} {R : SelectionRule P Q₀} {S₀ : List (ℕ × Clause L)} {σ : Substitution L}
    (hσ : Unif (encS σ) Q₀ S₀)
    (hpw : (S₀.map Prod.snd).Pairwise fun c c' ↦ Disjoint (clauseVars c) (clauseVars c'))
    (hcl : ∀ c ∈ S₀.map Prod.snd, IsVariant P c ∧ Disjoint (clauseVars c) (queryVars Q₀)) :
    ∀ (m : ℕ) (S : List (ℕ × Clause L)) (d' : List (Step L)), S.length = m →
      Inv P Q₀ R S₀ d' S → ∃ d'', Inv P Q₀ R S₀ d'' [] ∧ d''.length = d'.length + m
  | 0, S, d', hm, hinv => ⟨d', by rwa [List.length_eq_zero_iff.mp hm] at hinv, rfl⟩
  | _ + 1, [], _, hm, _ => absurd hm (by simp)
  | m + 1, _ :: _, d', hm, hinv => by
    obtain ⟨st, S', hinv', hlen'⟩ := inv_step hσ hpw hcl hinv
    obtain ⟨d'', h₁, h₂⟩ :=
      exists_inv_complete hσ hpw hcl m S' (d' ++ [st]) (by simp at hm; omega) hinv'
    exact ⟨d'', h₁, by rw [h₂, List.length_append, List.length_singleton]; omega⟩

/-! ### Renaming the computed answer -/

/-- An injection on a finite set of variables extends to a permutation of finite support. -/
private theorem exists_perm_extend (W : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f W) :
    ∃ ρ : Equiv.Perm ℕ, (∀ y ∈ W, ρ y = f y) ∧ {x | ρ x ≠ x}.Finite := by
  induction W using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert a W ha ih =>
    obtain ⟨ρ, hρ, hfin⟩ := ih (hf.mono (by simp))
    refine ⟨Equiv.swap (ρ a) (f a) * ρ, fun y hy ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · have h₁ : f y ≠ ρ a := by
          rw [← hρ y hy]
          exact fun h ↦ ha (ρ.injective h ▸ hy)
        have h₂ : f y ≠ f a := fun h ↦ ha (hf (by simp [hy]) (by simp) h ▸ hy)
        rw [Equiv.Perm.mul_apply, hρ y hy, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · refine (hfin.union (Set.toFinite {ρ a, f a})).subset fun x hx ↦ ?_
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or, not_not] at hcon
      apply hx
      rw [Equiv.Perm.mul_apply, hcon.1, Equiv.swap_apply_of_ne_of_ne hcon.2.1 hcon.2.2]

/-- Composing the unifier of the last step of a successful derivation with a renaming of finite
support gives a successful derivation with the renamed composed substitution. -/
private theorem rename_last {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}
    {Q₀ : Query L} {R : SelectionRule P Q₀} {d₀ : List (Step L)} {s : Step L}
    (hs : Successful P Q₀ (d₀ ++ [s])) (hv : Via P Q₀ R (d₀ ++ [s])) (ρ : Equiv.Perm ℕ)
    (hρ : {x | ρ x ≠ x}.Finite) :
    ∃ d' : List (Step L), Successful P Q₀ d' ∧ Via P Q₀ R d' ∧
      d'.length = (d₀ ++ [s]).length ∧ ∀ x, composedSubstitution d' x =
        (composedSubstitution (d₀ ++ [s]) x).subst fun y ↦ .var (ρ y) := by
  obtain ⟨hd, hterm⟩ := hs
  obtain ⟨hd₀, hlinked, ⟨hvar, hdisj, hfin, hmgu, hafter⟩, hifr, hefr⟩ := derivation_snoc hd
  have hafter₀ : s.after = [] := by
    rw [← terminal_snoc Q₀ d₀ s]
    exact hterm
  let s' : Step L :=
    { s with substitution := fun x ↦ (s.substitution x).subst fun y ↦ .var (ρ y) }
  have hres : s'.resolvent = [] := by
    have h₀ : s.resolvent = [] := hafter ▸ hafter₀
    simp only [Step.resolvent, List.map_eq_nil_iff] at h₀ ⊢
    exact h₀
  have hvalid : s'.Valid P := by
    refine ⟨hvar, hdisj, ?_, ?_, hafter₀.trans hres.symm⟩
    · refine (hfin.union hρ).subset fun x hx ↦ ?_
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      apply hx
      change (s.substitution x).subst _ = _
      rw [hcon.1]
      simp [hcon.2]
    · have hs' : (fun x ↦ encodeTerm (s'.substitution x)) = Unification.Subst.comp
          (fun x ↦ encodeTerm (s.substitution x)) fun x ↦ .var (ρ x) := by
        funext x
        change encodeTerm ((s.substitution x).subst _) = _
        rw [encodeTerm_subst]
        exact Unification.Term.subst_congr fun y _ ↦ encodeTerm_var _
      rw [hs']
      exact isMGU_comp_perm hmgu ρ
  refine ⟨d₀ ++ [s'], ⟨.append s' hd₀ hlinked hvalid hifr hefr, ?_⟩, ?_, by simp, fun x ↦ ?_⟩
  · rw [terminal_snoc]
    exact hafter₀
  · intro i hp hne
    have hi : i.val < d₀.length + 1 := by simpa using i.isLt
    have htake : (d₀ ++ [s']).take i.val = (d₀ ++ [s]).take i.val := by
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    have hi₂ : i.val < (d₀ ++ [s]).length := by simpa using hi
    rw [selectionRule_congr R htake hp hne (htake ▸ hp) (htake ▸ hne), hv ⟨i.val, hi₂⟩]
    rcases Nat.lt_or_ge i.val d₀.length with hlt | hge
    · have h₁ : (d₀ ++ [s'])[i] = d₀[i.val] := List.getElem_append_left hlt
      have h₂ : (d₀ ++ [s])[(⟨i.val, hi₂⟩ : Fin (d₀ ++ [s]).length)] = d₀[i.val] :=
        List.getElem_append_left hlt
      rw [h₁, h₂]
    · have hi' : i.val = d₀.length := by omega
      have h₁ : (d₀ ++ [s'])[i] = s' := by
        rw [Fin.getElem_fin, List.getElem_append_right hge]
        simp [hi']
      have h₂ : (d₀ ++ [s])[(⟨i.val, hi₂⟩ : Fin (d₀ ++ [s]).length)] = s := by
        rw [Fin.getElem_fin, List.getElem_append_right hge]
        simp [hi']
      rw [h₁, h₂]
  · simp only [composedSubstitution_snoc]
    exact (term_subst_subst _ _ _).symm

/-- **Independence of the selection rule.** For a definite logic program `P` and finite
ordered query `Q₀`, every successful SLD derivation can be replaced, for any history-dependent
selection rule `R`, by a successful derivation via `R` of the same length and with exactly the
same computed answer substitution restricted to `Var(Q₀)`.

Substitutions use the standard finite-support convention; terms are ordinary first-order
terms with a countably infinite supply of variables. Input clauses are consistently renamed
and standardized apart from the initial query and all earlier input clauses and substitutions.

Source: H. Strass (based on M. Thielscher's slides), *SLD Resolution*, Lecture 3 of
*Foundations of Logic Programming*, TU Dresden, 2026, definitions of SLD derivations and
Theorem 3.33, https://iccl.inf.tu-dresden.de/w/images/b/b2/FLP2026-03.pdf;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987. -/
theorem exists_successful_via_selectionRule (L : FirstOrder.Language.{u, v})
    (P : Set (Clause L)) (Q₀ : Query L) (d : List (Step L)) (h : Successful P Q₀ d) :
    ∀ R : SelectionRule P Q₀, ∃ d' : List (Step L),
      Successful P Q₀ d' ∧ Via P Q₀ R d' ∧ d'.length = d.length ∧
        computedAnswer Q₀ d' = computedAnswer Q₀ d := by
  intro R
  obtain ⟨hterm, hunif, hmgu, hpw, hcl⟩ := derivation_facts h.1
  have hrun : run Q₀ (sched d) = [] := by
    have h₂ := h.2
    rw [hterm, List.map_eq_nil_iff] at h₂
    exact h₂
  rw [← map_snd_sched] at hpw hcl
  obtain ⟨d', hinv, hlen⟩ :=
    exists_inv_complete hunif hpw hcl _ (sched d) [] rfl (inv_nil R hrun)
  have hlen' : d'.length = d.length := by simpa [sched] using hlen
  have hrun' : run Q₀ (sched d') = [] := by simpa using hinv.run_eq
  have hsucc : Successful P Q₀ d' := ⟨hinv.deriv, by rw [hinv.term, hrun']; rfl⟩
  -- the old and the new composed substitutions are instances of each other
  have hsig : encS (composedSubstitution d) = Unification.Subst.comp
      (encS (composedSubstitution d')) (encS (composedSubstitution d)) :=
    hinv.strong _ (by simpa using (hinv.equiv _).mpr hunif)
  obtain ⟨r, hr⟩ := hmgu _ ((hinv.equiv _).mp (by rw [List.append_nil]; exact hinv.unif))
  have hfixed : ∀ x, ∀ y ∈ (composedSubstitution d' x).varFinset,
      (encodeTerm (composedSubstitution d y)).subst r = .var y := by
    intro x y hy
    have h₁ : encodeTerm (composedSubstitution d x) =
        (encodeTerm (composedSubstitution d' x)).subst (encS (composedSubstitution d)) :=
      congrFun hsig x
    have h₂ : encodeTerm (composedSubstitution d' x) =
        (encodeTerm (composedSubstitution d x)).subst r :=
      congrFun hr x
    have hx : (encodeTerm (composedSubstitution d' x)).subst
        (Unification.Subst.comp (encS (composedSubstitution d)) r) =
          encodeTerm (composedSubstitution d' x) := by
      rw [Unification.Subst.subst_comp, ← h₁, ← h₂]
    exact eq_var_of_subst_eq_self hx y ((mem_vars_encodeTerm _ _).mpr hy)
  -- so the old one renames the variables of the new answer
  let f : ℕ → ℕ := fun y ↦ match composedSubstitution d y with
    | .var z => z
    | _ => y
  have hW : ∀ y ∈ (queryVars Q₀).biUnion fun x ↦ (composedSubstitution d' x).varFinset,
      composedSubstitution d y = .var (f y) ∧ r (f y) = .var y := by
    intro y hy
    obtain ⟨x, -, hxy⟩ := Finset.mem_biUnion.mp hy
    have h₁ := hfixed x y hxy
    obtain ⟨z, hz⟩ := exists_var_of_subst_eq_var h₁
    have hσy : composedSubstitution d y = .var z := eq_var_of_encodeTerm_eq_var hz
    have hfy : f y = z := by simp only [f, hσy]
    rw [hz, Unification.Term.subst_var] at h₁
    exact ⟨by rw [hσy, hfy], by rw [hfy]; exact h₁⟩
  have hinj : Set.InjOn f
      ↑((queryVars Q₀).biUnion fun x ↦ (composedSubstitution d' x).varFinset) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := (hW y₁ hy₁).2
    rw [heq, (hW y₂ hy₂).2, Unification.Term.var.injEq] at h₁
    exact h₁.symm
  obtain ⟨ρ, hρ, hρfin⟩ := exists_perm_extend _ f hinj
  rcases List.eq_nil_or_concat' d' with hnil | ⟨d₀, s, rfl⟩
  · subst hnil
    obtain rfl : d = [] := List.length_eq_zero_iff.mp hlen'.symm
    exact ⟨[], hsucc, hinv.via, rfl, rfl⟩
  · obtain ⟨d'', hsucc'', hvia'', hlen'', hans⟩ := rename_last hsucc hinv.via ρ hρfin
    refine ⟨d'', hsucc'', hvia'', hlen''.trans hlen', ?_⟩
    funext x
    obtain ⟨x, hx⟩ := x
    simp only [computedAnswer]
    rw [hans x]
    apply encodeTerm_injective
    have h₁ : encodeTerm (composedSubstitution d x) =
        (encodeTerm (composedSubstitution (d₀ ++ [s]) x)).subst (encS (composedSubstitution d)) :=
      congrFun hsig x
    rw [encodeTerm_subst, h₁]
    refine Unification.Term.subst_congr fun y hy ↦ ?_
    have hyW : y ∈ (queryVars Q₀).biUnion
        fun x ↦ (composedSubstitution (d₀ ++ [s]) x).varFinset :=
      Finset.mem_biUnion.mpr ⟨x, hx, (mem_vars_encodeTerm _ _).mp hy⟩
    change encodeTerm (Term.var (ρ y)) = encodeTerm (composedSubstitution d y)
    rw [hρ y hyW, (hW y hyW).1]

end Cslib.LogicProgramming.SLD
