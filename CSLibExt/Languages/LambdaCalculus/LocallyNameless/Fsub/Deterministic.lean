/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Fsub.Subtype

/-!
# The deterministic fragment of full F-sub subtyping

Pierce's deterministic fragment of full F-sub subtyping at a generic width `n`, over cslib's
locally nameless syntax and its full subtyping relation `Sub`. Negation is `¬τ := ∀α≤τ. α`
(`neg`), and a block is `n+1` nested quantifiers:
- an `n`-negative type is a variable or an unbounded block `∀α₀..αₙ. ¬σ` with `σ` positive;
- an `n`-positive type is `⊤` or a bounded block `∀α₀≤φ₀..αₙ≤φₙ. ¬τ` with negative bounds and
  body, where no bound mentions the block's own variables (`Frag`, `IsNeg`, `IsPos`).

A fragment statement `Γ ⊢ σ ≤ τ` has a negative context, a negative left side and a positive right
side (`IsStmt`). Membership is decidable (`isStmt`, `isStmt_eq_true_iff`).

On fragment statements, `Sub` is the height-indexed relation `D` with the three rules DTop, DVar
and DAllNeg (`sub_iff_exists_D`). The relation `D` is deterministic:
- heights are unique (`D.height_unique`);
- each statement is the conclusion of one rule only (`D.top_iff`, `D.var_iff`, `D.all_neg_iff`);
- the premises of a fragment statement are fragment statements (`IsStmt.var_premise`,
  `IsStmt.all_neg_premise`).

The rules therefore run as one partial function, `elabStep`, on well-formed fragment statements
(`D.succ_iff_elabStep`, `D.zero_iff`). Subtyping there holds exactly when iterating `elabStep`
reaches a statement `Γ ⊢ σ ≤ ⊤` (`sub_iff_elabRun`).

Outside the fragment are:
- arrow and sum types;
- positive variables;
- `⊤` in negative position;
- bounded quantifiers on the left;
- comparisons of negated with quantified types, such as `⊢ ¬⊤ ≤ ∀α. α`, which `Sub` derives;
- bounds that mention their own block's variables;
- contexts with bounds that are not negative.

## Implementation notes

Blocks are opened cofinitely at lists of `n+1` distinct names (`openBlock`, `extendBlock`), as
cslib opens a single quantifier. The decidable check `chk` reads raw terms: a bound variable must
lie in a list of allowed indices, which marks the first `i` binders of a positive block forbidden
in its bound with index `i`.

The one-step elaboration is named `elabStep` because `elab` is a Lean keyword. Its fresh names
avoid the context's domain and both sides, so `D.succ_iff_elabStep` assumes a well-formed context:
in an ill-formed one a bound can mention the name chosen and be captured.

## References

* B. C. Pierce, *Programming with Intersection Types and Bounded Polymorphism*, PhD thesis,
  Carnegie Mellon University, CMU-CS-91-205, 1991, Chapter 6: Example 6.2.3, Definitions
  6.3.1-6.3.13 and Lemma 6.3.9. The journal version is B. C. Pierce, *Bounded quantification
  is undecidable*, Information and Computation 112(1), 1994.
* R. Álvarez Castro, *Mechanized Undecidability of Subtyping in System F*, MSc thesis, Saarland
  University, 2022, §5.1: Definitions 5.2 and 5.6-5.8, Theorem 5.9.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Fsub.Deterministic

open Cslib.LambdaCalculus.LocallyNameless.Fsub Ty

variable {Var : Type*}

/-! ### Blocks -/

/-- **Negation.** `¬τ := ∀α≤τ. α`. -/
def neg (τ : Ty Var) : Ty Var := all τ (bvar 0)

/-- **Unbounded quantifiers.** `allTop k t` is `t` under `k` quantifiers bounded by `⊤`. -/
def allTop : ℕ → Ty Var → Ty Var
  | 0, t => t
  | k + 1, t => all top (allTop k t)

/-- **Bounded quantifiers.** `allBounds [φ₀, .., φₖ] t` is `∀α₀≤φ₀..αₖ≤φₖ. t`. -/
def allBounds : List (Ty Var) → Ty Var → Ty Var
  | [], t => t
  | φ :: φs, t => all φ (allBounds φs t)

/-- **Opening a block body.** `openBlock [X₀, .., Xₖ] t` opens the body `t` of `k+1` nested
quantifiers at the names `X₀, .., Xₖ`, outermost first. -/
def openBlock : List Var → Ty Var → Ty Var
  | [], t => t
  | X :: Xs, t => openBlock Xs (t⟦Xs.length ↝ fvar X⟧ᵞ)

/-- **Extending a context by a block.** `extendBlock [X₀, .., Xₖ] [φ₀, .., φₖ] Γ` is the context
`Γ, X₀<:φ₀, .., Xₖ<:φₖ`, newest binding first; unmatched names or bounds are dropped. -/
def extendBlock : List Var → List (Ty Var) → Env Var → Env Var
  | X :: Xs, φ :: φs, Γ => extendBlock Xs φs (⟨X, Binding.sub φ⟩ :: Γ)
  | _, _, Γ => Γ

/-! ### The fragment -/

/-- **The fragment's types.** `Frag n false σ` says that `σ` is `n`-negative: a variable, or an
unbounded block `∀α₀..αₙ. ¬σ'` with `σ'` positive. `Frag n true τ` says that `τ` is
`n`-positive: `⊤`, or a bounded block `∀α₀≤φ₀..αₙ≤φₙ. ¬τ'` with negative bounds and body (Pierce,
Definitions 6.3.5-6.3.6). Block bodies are opened cofinitely. The bounds are negative types of the
enclosing scope, so no bound mentions its own block's variables, which is Pierce's stipulation. -/
inductive Frag (n : ℕ) : Bool → Ty Var → Prop
  /-- **Variables are negative.** -/
  | var (X : Var) : Frag n false (fvar X)
  /-- **`⊤` is positive.** -/
  | top : Frag n true top
  /-- **Unbounded blocks with a positive body are negative.** -/
  | neg_block {σ : Ty Var} (L : Finset Var) :
      (∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        Frag n true (openBlock Xs σ)) →
      Frag n false (allTop (n + 1) (neg σ))
  /-- **Bounded blocks with negative bounds and a negative body are positive.** -/
  | pos_block {φs : List (Ty Var)} {τ : Ty Var} (L : Finset Var) :
      φs.length = n + 1 → (∀ φ ∈ φs, Frag n false φ) →
      (∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        Frag n false (openBlock Xs τ)) →
      Frag n true (allBounds φs (neg τ))

/-- **`n`-negative types.** -/
abbrev IsNeg (n : ℕ) (σ : Ty Var) : Prop := Frag n false σ

/-- **`n`-positive types.** -/
abbrev IsPos (n : ℕ) (τ : Ty Var) : Prop := Frag n true τ

/-- **`n`-negative contexts.** Every binding bounds a type variable by an `n`-negative type. -/
def NegEnv (n : ℕ) (Γ : Env Var) : Prop := ∀ b ∈ Γ, ∃ B, b.2 = Binding.sub B ∧ IsNeg n B

/-- **Fragment statements.** `Γ ⊢ σ ≤ τ` with `Γ` and `σ` `n`-negative and `τ` `n`-positive. -/
def IsStmt (n : ℕ) (Γ : Env Var) (σ τ : Ty Var) : Prop := NegEnv n Γ ∧ IsNeg n σ ∧ IsPos n τ

/-- **Positions of the membership check.** An `n`-negative or `n`-positive type, or the inside
of a negative or positive block with `k` quantifiers still to come; inside a positive block, `i` is
the index of the next bound. -/
inductive Mode
  /-- **An `n`-negative type.** -/
  | neg
  /-- **An `n`-positive type.** -/
  | pos
  /-- **Inside a negative block, `k` quantifiers before the negation.** -/
  | negBlock (k : ℕ)
  /-- **Inside a positive block, at the bound with index `i`, `k` more quantifiers to come.** -/
  | posBlock (i k : ℕ)

/-- **The membership check on raw terms.** `chk n m ok t`: the term `t` has the shape `m` at width
`n`. A bound variable `bvar j` of `t` may occur, in negative position only, exactly when
`ok.getD j false`. A block's own variables are allowed in its body. The bound with index `i` of a
positive block sees the block's first `i` variables as forbidden: Pierce's stipulation. -/
def chk (n : ℕ) : Mode → List Bool → Ty Var → Bool
  | .neg, _, fvar _ => true
  | .neg, ok, bvar j => ok.getD j false
  | .neg, ok, all top s => chk n (.negBlock n) (true :: ok) s
  | .pos, _, top => true
  | .pos, ok, all φ s => chk n .neg ok φ && chk n (.posBlock 1 n) (true :: ok) s
  | .negBlock 0, ok, all σ (bvar 0) => chk n .pos ok σ
  | .negBlock (k + 1), ok, all top s => chk n (.negBlock k) (true :: ok) s
  | .posBlock _ 0, ok, all τ (bvar 0) => chk n .neg ok τ
  | .posBlock i (k + 1), ok, all φ s =>
      chk n .neg (List.replicate i false ++ ok.drop i) φ &&
        chk n (.posBlock (i + 1) k) (true :: ok) s
  | _, _, _ => false

/-- **Fragment statements, decidably.** -/
def isStmt (n : ℕ) (Γ : Env Var) (σ τ : Ty Var) : Bool :=
  Γ.all (fun b => match b.2 with
    | Binding.sub B => chk n .neg [] B
    | Binding.ty _ => false) && chk n .neg [] σ && chk n .pos [] τ

/-- **Opening by an environment.** Open the top-level bound variables of a term, one optional
name per index. -/
private def openE : List (Option Var) → Ty Var → Ty Var
  | e, bvar j => match e[j]? with
    | some (some Y) => fvar Y
    | _ => bvar j
  | _, top => top
  | _, fvar X => fvar X
  | e, all a b => all (openE e a) (openE (none :: e) b)
  | e, arrow a b => arrow (openE e a) (openE e b)
  | e, sum a b => sum (openE e a) (openE e b)

private theorem openE_openRec (X : Var) : ∀ (t : Ty Var) (k : ℕ) (e : List (Option Var)),
    (openE (List.replicate k none ++ none :: e) t)⟦k ↝ fvar X⟧ᵞ =
      openE (List.replicate k none ++ some X :: e) t
  | top, _, _ => rfl
  | fvar _, _, _ => rfl
  | bvar j, k, e => by
    rcases lt_trichotomy j k with hj | rfl | hj
    · have h1 : (List.replicate k (none : Option Var) ++ none :: e)[j]? = some none := by
        rw [List.getElem?_append_left (by simpa using hj)]; simp [hj]
      have h2 : (List.replicate k (none : Option Var) ++ some X :: e)[j]? = some none := by
        rw [List.getElem?_append_left (by simpa using hj)]; simp [hj]
      simp only [openE, h1, h2, openRec, hj.ne', ite_false]
    · have h1 : (List.replicate j (none : Option Var) ++ none :: e)[j]? = some none := by
        rw [List.getElem?_append_right (by simp)]; simp
      have h2 : (List.replicate j (none : Option Var) ++ some X :: e)[j]? = some (some X) := by
        rw [List.getElem?_append_right (by simp)]; simp
      simp only [openE, h1, h2, openRec, ite_true]
    · have h1 : (List.replicate k (none : Option Var) ++ none :: e)[j]? = e[j - k - 1]? := by
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          show j - k = (j - k - 1) + 1 by omega, List.getElem?_cons_succ]
        simp
      have h2 : (List.replicate k (none : Option Var) ++ some X :: e)[j]? = e[j - k - 1]? := by
        rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          show j - k = (j - k - 1) + 1 by omega, List.getElem?_cons_succ]
        simp
      simp only [openE, h1, h2]
      rcases e[j - k - 1]? with _ | _ | Y
      · simp [openRec, hj.ne]
      · simp [openRec, hj.ne]
      · rfl
  | all a b, k, e => by
    have ha := openE_openRec X a k e
    have hb := openE_openRec X b (k + 1) e
    simp only [List.replicate_succ, List.cons_append] at hb
    simp only [openE, openRec, ha, hb]
  | arrow a b, k, e => by simp only [openE, openRec, openE_openRec X a, openE_openRec X b]
  | sum a b, k, e => by simp only [openE, openRec, openE_openRec X a, openE_openRec X b]

private theorem openE_neg (e : List (Option Var)) (t : Ty Var) : openE e (neg t) = neg
    (openE e t) := by
  simp [openE, neg]

private theorem replicate_succ_append {α : Type*} (k : ℕ) (a : α) (e : List α) :
    List.replicate (k + 1) a ++ e = List.replicate k a ++ a :: e := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem openE_allTop (t : Ty Var) : ∀ (k : ℕ) (e : List (Option Var)),
    openE e (allTop k t) = allTop k (openE (List.replicate k none ++ e) t)
  | 0, _ => rfl
  | k + 1, e => by
    simp only [allTop, openE, openE_allTop t k (none :: e), replicate_succ_append]

/-- **Opening block bounds.** Open each bound of a block under the block binders before it. -/
private def openBounds : List (Option Var) → List (Ty Var) → List (Ty Var)
  | _, [] => []
  | e, φ :: φs => openE e φ :: openBounds (none :: e) φs

private theorem length_openBounds : ∀ (e : List (Option Var)) (φs : List (Ty Var)),
    (openBounds e φs).length = φs.length
  | _, [] => rfl
  | e, _ :: φs => by simp [openBounds, length_openBounds (none :: e) φs]

private theorem openE_allBounds (t : Ty Var) : ∀ (φs : List (Ty Var)) (e : List (Option Var)),
    openE e (allBounds φs t) =
      allBounds (openBounds e φs) (openE (List.replicate φs.length none ++ e) t)
  | [], _ => rfl
  | φ :: φs, e => by
    simp only [allBounds, openE, openBounds, openE_allBounds t φs (none :: e), List.length_cons,
      replicate_succ_append]

private theorem openBlock_openE : ∀ (Xs : List Var) (e : List (Option Var)) (t : Ty Var),
    openBlock Xs (openE (List.replicate Xs.length none ++ e) t) =
      openE (Xs.reverse.map some ++ e) t
  | [], _, _ => rfl
  | X :: Xs, e, t => by
    simp only [openBlock, List.length_cons, replicate_succ_append, openE_openRec,
      openBlock_openE Xs (some X :: e) t, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.singleton_append]

private theorem chk_negBlock (n : ℕ) : ∀ (k : ℕ) (ok : List Bool) (s : Ty Var),
    chk n (.negBlock k) ok s = true ↔
      ∃ σ, s = allTop k (neg σ) ∧ chk n .pos (List.replicate k true ++ ok) σ = true
  | 0, ok, s => by
    constructor
    · intro h
      cases s with
      | all a b =>
        cases b with
        | bvar j =>
          cases j with
          | zero => exact ⟨a, rfl, by simpa [chk] using h⟩
          | succ j => simp [chk] at h
        | _ => simp [chk] at h
      | _ => simp [chk] at h
    · rintro ⟨σ, rfl, h⟩
      simpa [chk, allTop, neg] using h
  | k + 1, ok, s => by
    constructor
    · intro h
      cases s with
      | all a b =>
        cases a with
        | top =>
          have h' : chk n (.negBlock k) (true :: ok) b = true := by simpa [chk] using h
          obtain ⟨σ, rfl, hσ⟩ := (chk_negBlock n k (true :: ok) b).mp h'
          exact ⟨σ, rfl, by rwa [replicate_succ_append]⟩
        | _ => simp [chk] at h
      | _ => simp [chk] at h
    · rintro ⟨σ, rfl, h⟩
      have : chk n (.negBlock k) (true :: ok) (allTop k (neg σ)) = true :=
        (chk_negBlock n k (true :: ok) _).mpr ⟨σ, rfl, by rwa [← replicate_succ_append]⟩
      simpa [chk, allTop] using this

private theorem chk_posBlock (n : ℕ) (ok₀ : List Bool) : ∀ (k i : ℕ) (s : Ty Var),
    chk n (.posBlock i k) (List.replicate i true ++ ok₀) s = true ↔
      ∃ φs τ, s = allBounds φs (neg τ) ∧ φs.length = k ∧
        (∀ j (hj : j < φs.length), chk n .neg (List.replicate (i + j) false ++ ok₀) φs[j] = true) ∧
        chk n .neg (List.replicate (i + k) true ++ ok₀) τ = true
  | 0, i, s => by
    constructor
    · intro h
      cases s with
      | all a b =>
        cases b with
        | bvar j =>
          cases j with
          | zero => exact ⟨[], a, rfl, rfl, fun j hj => absurd hj (by simp), by simpa [chk] using h⟩
          | succ j => simp [chk] at h
        | _ => simp [chk] at h
      | _ => simp [chk] at h
    · rintro ⟨φs, τ, rfl, hlen, -, hτ⟩
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      simpa [chk, allBounds, neg] using hτ
  | k + 1, i, s => by
    have hdrop : (List.replicate i true ++ ok₀).drop i = ok₀ := by simp
    have hcons : true :: (List.replicate i true ++ ok₀) = List.replicate (i + 1) true ++ ok₀ := by
      rw [List.replicate_succ, List.cons_append]
    constructor
    · intro h
      cases s with
      | all φ b =>
        simp only [chk, hdrop, Bool.and_eq_true, hcons] at h
        obtain ⟨φs, τ, rfl, hlen, hφs, hτ⟩ := (chk_posBlock n ok₀ k (i + 1) b).mp h.2
        refine ⟨φ :: φs, τ, rfl, by simp [hlen], fun j hj => ?_, by
          rwa [show i + 1 + k = i + (k + 1) by omega] at hτ⟩
        cases j with
        | zero => simpa only [List.getElem_cons_zero, Nat.add_zero] using h.1
        | succ j =>
          have := hφs j (by simpa using hj)
          rw [show i + 1 + j = i + (j + 1) by omega] at this
          simpa only [List.getElem_cons_succ] using this
      | _ => simp [chk] at h
    · rintro ⟨φs, τ, rfl, hlen, hφs, hτ⟩
      cases φs with
      | nil => simp at hlen
      | cons φ φs =>
        simp only [allBounds, chk, hdrop, Bool.and_eq_true, hcons]
        have h0 := hφs 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        refine ⟨h0, (chk_posBlock n ok₀ k (i + 1) _).mpr
          ⟨φs, τ, rfl, by simpa using hlen, fun j hj => ?_, by
            rwa [show i + 1 + k = i + (k + 1) by omega]⟩⟩
        have := hφs (j + 1) (by simpa using hj)
        rw [show i + (j + 1) = i + 1 + j by omega] at this
        simpa only [List.getElem_cons_succ] using this

private theorem openE_eq_all {e : List (Option Var)} {t x y : Ty Var} (h : openE e t = all x y) :
    ∃ a b, t = all a b ∧ x = openE e a ∧ y = openE (none :: e) b := by
  cases t with
  | all a b => simp only [openE, all.injEq] at h; exact ⟨a, b, rfl, h.1.symm, h.2.symm⟩
  | bvar j => simp only [openE] at h; split at h <;> cases h
  | _ => simp [openE] at h

private theorem openE_eq_top {e : List (Option Var)} {t : Ty Var} (h : openE e t = top) : t =
    top := by
  cases t with
  | top => rfl
  | bvar j => simp only [openE] at h; split at h <;> cases h
  | _ => simp [openE] at h

private theorem openE_eq_fvar {e : List (Option Var)} {t : Ty Var} {X : Var}
    (h : openE e t = fvar X) :
    t = fvar X ∨ ∃ j, t = bvar j ∧ e[j]? = some (some X) := by
  cases t with
  | fvar Y => simp only [openE, fvar.injEq] at h; exact .inl (by rw [h])
  | bvar j =>
    simp only [openE] at h
    split at h
    · rename_i Y hY; cases h; exact .inr ⟨j, rfl, hY⟩
    · cases h
  | _ => simp [openE] at h

private theorem openE_cons_none_eq_bvar_zero {e : List (Option Var)} {t : Ty Var}
    (h : openE (none :: e) t = bvar 0) : t = bvar 0 := by
  cases t with
  | bvar j =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [openE, List.getElem?_cons_succ] at h
      split at h
      · cases h
      · cases h
  | _ => simp [openE] at h

private theorem openE_eq_allTop_neg : ∀ (k : ℕ) {e : List (Option Var)} {t σ : Ty Var},
    openE e t = allTop k (neg σ) →
      ∃ σ₀, t = allTop k (neg σ₀) ∧ σ = openE (List.replicate k none ++ e) σ₀
  | 0, e, t, σ, h => by
    obtain ⟨a, b, rfl, hx, hy⟩ := openE_eq_all h
    cases openE_cons_none_eq_bvar_zero hy.symm
    exact ⟨a, rfl, hx⟩
  | k + 1, e, t, σ, h => by
    obtain ⟨a, b, rfl, hx, hy⟩ := openE_eq_all h
    cases openE_eq_top hx.symm
    obtain ⟨σ₀, rfl, hσ⟩ := openE_eq_allTop_neg k hy.symm
    exact ⟨σ₀, rfl, by rw [hσ, replicate_succ_append]⟩

private theorem openE_eq_allBounds_neg : ∀ (φs : List (Ty Var)) {e : List (Option Var)}
    {t τ : Ty Var},
    openE e t = allBounds φs (neg τ) →
      ∃ φs₀ τ₀, t = allBounds φs₀ (neg τ₀) ∧ φs = openBounds e φs₀ ∧
        τ = openE (List.replicate φs₀.length none ++ e) τ₀
  | [], e, t, τ, h => by
    obtain ⟨σ₀, rfl, hσ⟩ := openE_eq_allTop_neg 0 h
    exact ⟨[], σ₀, rfl, rfl, hσ⟩
  | φ :: φs, e, t, τ, h => by
    obtain ⟨a, b, rfl, hx, hy⟩ := openE_eq_all h
    obtain ⟨φs₀, τ₀, rfl, hφs, hτ⟩ := openE_eq_allBounds_neg φs hy.symm
    refine ⟨a :: φs₀, τ₀, rfl, by rw [openBounds, hx, hφs], ?_⟩
    rw [hτ, List.length_cons, replicate_succ_append]

private theorem mem_openBounds : ∀ {e : List (Option Var)} {φs : List (Ty Var)} {φ' : Ty Var},
    φ' ∈ openBounds e φs → ∃ j, ∃ hj : j < φs.length,
      φ' = openE (List.replicate j none ++ e) φs[j]
  | _, [], _, h => by simp [openBounds] at h
  | e, φ :: φs, φ', h => by
    simp only [openBounds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := mem_openBounds h
      exact ⟨j + 1, by simpa using hj, by rw [replicate_succ_append]; simp⟩

private theorem getElem_openBounds : ∀ (e : List (Option Var)) (φs : List (Ty Var)) (j : ℕ)
    (hj : j < φs.length),
    (openBounds e φs)[j]'(by rwa [length_openBounds]) =
      openE (List.replicate j none ++ e) φs[j]
  | _, [], _, hj => absurd hj (by simp)
  | e, φ :: φs, 0, _ => by simp [openBounds]
  | e, φ :: φs, j + 1, hj => by
    simp only [openBounds, List.getElem_cons_succ]
    rw [getElem_openBounds (none :: e) φs j (by simpa using hj), replicate_succ_append]

private theorem map_isSome_replicate_none (j : ℕ) (e : List (Option Var)) :
    (List.replicate j none ++ e).map Option.isSome =
      List.replicate j false ++ e.map Option.isSome := by
  simp

private theorem map_isSome_reverse_some (Xs : List Var) (e : List (Option Var)) :
    (Xs.reverse.map some ++ e).map Option.isSome =
      List.replicate Xs.length true ++ e.map Option.isSome := by
  simp [List.map_reverse, Function.comp_def]

private theorem chk_neg_iff (n : ℕ) (ok : List Bool) (t : Ty Var) :
    chk n .neg ok t = true ↔ (∃ X, t = fvar X) ∨ (∃ j, t = bvar j ∧ ok.getD j false = true) ∨
      ∃ σ, t = allTop (n + 1) (neg σ) ∧
        chk n .pos (List.replicate (n + 1) true ++ ok) σ = true := by
  cases t with
  | top => simp [chk, allTop]
  | bvar j => simp [chk, allTop]
  | fvar X => simp [chk, allTop]
  | arrow a b => simp [chk, allTop]
  | sum a b => simp [chk, allTop]
  | all a b =>
    cases a with
    | top =>
      simp only [chk]
      rw [chk_negBlock]
      constructor
      · rintro ⟨σ, rfl, h⟩
        exact .inr (.inr ⟨σ, rfl, by rwa [replicate_succ_append]⟩)
      · rintro (⟨X, h⟩ | ⟨j, h, -⟩ | ⟨σ, h, hσ⟩)
        · cases h
        · cases h
        · simp only [allTop, all.injEq, true_and] at h
          exact ⟨σ, h, by rwa [← replicate_succ_append]⟩
    | _ =>
      simp only [chk, Bool.false_eq_true, false_iff]
      rintro (⟨X, h⟩ | ⟨j, h, -⟩ | ⟨σ, h, -⟩) <;> simp [allTop] at h

private theorem allBounds_neg_isAll (φs : List (Ty Var)) (τ : Ty Var) :
    ∃ a b, allBounds φs (neg τ) = all a b := by
  cases φs <;> exact ⟨_, _, rfl⟩

private theorem chk_pos_iff (n : ℕ) (ok : List Bool) (t : Ty Var) :
    chk n .pos ok t = true ↔ t = top ∨ ∃ φs τ, t = allBounds φs (neg τ) ∧ φs.length = n + 1 ∧
      (∀ j (hj : j < φs.length), chk n .neg (List.replicate j false ++ ok) φs[j] = true) ∧
      chk n .neg (List.replicate (n + 1) true ++ ok) τ = true := by
  cases t with
  | top => simp [chk]
  | all φ s =>
    have hpb := chk_posBlock n ok n 1 s
    simp only [List.replicate_one, List.singleton_append] at hpb
    simp only [chk, Bool.and_eq_true, hpb]
    constructor
    · rintro ⟨h0, φs, τ, rfl, hlen, hφs, hτ⟩
      refine .inr ⟨φ :: φs, τ, rfl, by simp [hlen], fun j hj => ?_, by
        rwa [show 1 + n = n + 1 by omega] at hτ⟩
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := hφs j (by simpa using hj)
        rw [show 1 + j = j + 1 by omega] at this
        simpa only [List.getElem_cons_succ] using this
    · rintro (h | ⟨φs, τ, h, hlen, hφs, hτ⟩)
      · cases h
      · cases φs with
        | nil => simp at hlen
        | cons φ' φs =>
          simp only [allBounds, all.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h0 := hφs 0 (by simp)
          simp only [List.getElem_cons_zero, List.replicate_zero, List.nil_append] at h0
          refine ⟨h0, φs, τ, rfl, by simpa using hlen, fun j hj => ?_, by
            rwa [show 1 + n = n + 1 by omega]⟩
          have := hφs (j + 1) (by simpa using hj)
          rw [show 1 + j = j + 1 by omega]
          simpa only [List.getElem_cons_succ] using this
  | _ =>
    simp only [chk, Bool.false_eq_true, false_iff, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨φs, τ, h, -⟩
    obtain ⟨a, b, hab⟩ := allBounds_neg_isAll φs τ
    rw [hab] at h; cases h

/-- **Type size.** A size measure on types. -/
private def tsize : Ty Var → ℕ
  | all a b => tsize a + tsize b + 1
  | arrow a b => tsize a + tsize b + 1
  | sum a b => tsize a + tsize b + 1
  | _ => 0

private theorem tsize_lt_allTop (σ : Ty Var) : ∀ k, tsize σ < tsize (allTop k (neg σ))
  | 0 => by simp [allTop, neg, tsize]
  | k + 1 => by have := tsize_lt_allTop σ k; simp only [allTop, tsize]; omega

private theorem tsize_lt_allBounds_body (τ : Ty Var) : ∀ φs : List (Ty Var),
    tsize τ < tsize (allBounds φs (neg τ))
  | [] => by simp [allBounds, neg, tsize]
  | φ :: φs => by have := tsize_lt_allBounds_body τ φs; simp only [allBounds, tsize]; omega

private theorem tsize_lt_allBounds_bound (τ : Ty Var) : ∀ (φs : List (Ty Var)) (j : ℕ)
    (hj : j < φs.length),
    tsize φs[j] < tsize (allBounds φs (neg τ))
  | [], _, hj => absurd hj (by simp)
  | φ :: φs, 0, _ => by simp only [allBounds, tsize, List.getElem_cons_zero]; omega
  | φ :: φs, j + 1, hj => by
    have := tsize_lt_allBounds_bound τ φs j (by simpa using hj)
    simp only [allBounds, tsize, List.getElem_cons_succ]; omega

private theorem getD_map_isSome {e : List (Option Var)} {j : ℕ}
    (h : (e.map Option.isSome).getD j false = true) : ∃ Y, e[j]? = some (some Y) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at h
  rcases hj : e[j]? with _ | _ | Y <;> simp_all

private theorem chk_fwd (n : ℕ) : ∀ (N : ℕ) (b : Bool) (t : Ty Var), tsize t < N → ∀ e : List
    (Option Var),
    chk n (if b then .pos else .neg) (e.map Option.isSome) t = true → Frag n b (openE e t)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, false, t, hN, e, h => by
    rcases (chk_neg_iff n _ t).mp h with ⟨X, rfl⟩ | ⟨j, rfl, hj⟩ | ⟨σ, rfl, hσ⟩
    · exact .var X
    · obtain ⟨Y, hY⟩ := getD_map_isSome hj
      simp only [openE, hY]
      exact .var Y
    · rw [openE_allTop, openE_neg]
      refine .neg_block ∅ fun Xs hlen _ _ => ?_
      rw [← hlen, openBlock_openE]
      refine chk_fwd n N true σ (by have := tsize_lt_allTop σ (n + 1); omega) _ ?_
      rwa [map_isSome_reverse_some, hlen]
  | N + 1, true, t, hN, e, h => by
    rcases (chk_pos_iff n _ t).mp h with rfl | ⟨φs, τ, rfl, hlen, hφs, hτ⟩
    · exact .top
    · rw [openE_allBounds, openE_neg]
      refine .pos_block ∅ (by rw [length_openBounds, hlen]) (fun φ' hφ' => ?_) fun Xs hXs _ _ => ?_
      · obtain ⟨j, hj, rfl⟩ := mem_openBounds hφ'
        refine chk_fwd n N false φs[j] (by have := tsize_lt_allBounds_bound τ φs j hj; omega) _ ?_
        rw [map_isSome_replicate_none]
        exact hφs j hj
      · rw [hlen, ← hXs, openBlock_openE]
        refine chk_fwd n N false τ (by have := tsize_lt_allBounds_body τ φs; omega) _ ?_
        rwa [map_isSome_reverse_some, hXs]

private theorem exists_fresh_list [HasFresh Var] : ∀ (k : ℕ) (s : Finset Var),
    ∃ Xs : List Var, Xs.length = k ∧ Xs.Nodup ∧ ∀ X ∈ Xs, X ∉ s
  | 0, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | k + 1, s => by
    classical
    obtain ⟨X, hX⟩ := HasFresh.fresh_exists s
    obtain ⟨Xs, hlen, hnd, hfr⟩ := exists_fresh_list k (insert X s)
    refine ⟨X :: Xs, by simp [hlen], List.nodup_cons.mpr ⟨fun hm => hfr X hm (by simp), hnd⟩, ?_⟩
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY
    · exact hX
    · exact fun hm => hfr Y hY (Finset.mem_insert_of_mem hm)

private theorem openE_replicate_none : ∀ (t : Ty Var) (k : ℕ), openE (List.replicate k none) t = t
  | top, _ => rfl
  | fvar _, _ => rfl
  | bvar j, k => by
    simp only [openE]
    rcases h : (List.replicate k (none : Option Var))[j]? with _ | _ | Y
    · rfl
    · rfl
    · simp [List.getElem?_replicate] at h
  | all a b, k => by
    simp only [openE, openE_replicate_none a k]
    rw [← List.replicate_succ, openE_replicate_none b]
  | arrow a b, k => by simp only [openE, openE_replicate_none a, openE_replicate_none b]
  | sum a b, k => by simp only [openE, openE_replicate_none a, openE_replicate_none b]

private theorem chk_bwd (n : ℕ) [HasFresh Var] {b : Bool} {u : Ty Var} (h : Frag n b u) :
    ∀ (t : Ty Var) (e : List (Option Var)), u = openE e t →
      chk n (if b then .pos else .neg) (e.map Option.isSome) t = true := by
  induction h with
  | var X =>
    intro t e he
    rcases openE_eq_fvar he.symm with rfl | ⟨j, rfl, hj⟩
    · simp [chk]
    · simp [chk, List.getD_eq_getElem?_getD, hj]
  | top =>
    intro t e he
    cases openE_eq_top he.symm
    simp [chk]
  | neg_block L _ ih =>
    intro t e he
    obtain ⟨σ₀, rfl, hσ⟩ := openE_eq_allTop_neg (n + 1) he.symm
    obtain ⟨Xs, hlen, hnd, hfr⟩ : ∃ Xs : List Var, Xs.length = n + 1 ∧ Xs.Nodup ∧
        ∀ X ∈ Xs, X ∉ L := exists_fresh_list (n + 1) L
    have := ih _ hlen hnd hfr σ₀ (Xs.reverse.map some ++ e)
      (by rw [hσ, ← hlen, openBlock_openE])
    rw [map_isSome_reverse_some, hlen] at this
    exact (chk_neg_iff n _ _).mpr (.inr (.inr ⟨σ₀, rfl, this⟩))
  | pos_block L hlen _ _ ihφ ihτ =>
    intro t e he
    obtain ⟨φs₀, τ₀, rfl, hφs, hτ⟩ := openE_eq_allBounds_neg _ he.symm
    subst hφs
    rw [length_openBounds] at hlen
    obtain ⟨Xs, hl, hnd, hfr⟩ : ∃ Xs : List Var, Xs.length = n + 1 ∧ Xs.Nodup ∧
        ∀ X ∈ Xs, X ∉ L := exists_fresh_list (n + 1) L
    have hτ' := ihτ _ hl hnd hfr τ₀ (Xs.reverse.map some ++ e)
      (by rw [hτ, hlen, ← hl, openBlock_openE])
    rw [map_isSome_reverse_some, hl] at hτ'
    refine (chk_pos_iff n _ _).mpr (.inr ⟨φs₀, τ₀, rfl, hlen, fun j hj => ?_, hτ'⟩)
    have hmem : (openBounds e φs₀)[j]'(by rwa [length_openBounds]) ∈ openBounds e φs₀ :=
      List.getElem_mem _
    have := ihφ _ hmem φs₀[j] (List.replicate j none ++ e) (getElem_openBounds e φs₀ j hj)
    rwa [map_isSome_replicate_none] at this

private theorem frag_iff_chk (n : ℕ) [HasFresh Var] (b : Bool) (t : Ty Var) :
    Frag n b t ↔ chk n (if b then .pos else .neg) [] t = true := by
  classical
  constructor
  · intro h
    have := chk_bwd n h t [] (openE_replicate_none t 0).symm
    simpa using this
  · intro h
    have := chk_fwd n (tsize t + 1) b t (Nat.lt_succ_self _) [] (by simpa using h)
    rwa [show ([] : List (Option Var)) = List.replicate 0 none from rfl,
      openE_replicate_none] at this

/-- **Fragment membership is decidable.** The check `isStmt` decides fragment statements. It is
syntactic: well-formedness is a separate hypothesis wherever `Sub` is involved. -/
theorem isStmt_eq_true_iff [HasFresh Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var} :
    isStmt n Γ σ τ = true ↔ IsStmt n Γ σ τ := by
  have hb : ∀ b : (_ : Var) × Binding Var, (match b.2 with
      | Binding.sub B => chk n .neg [] B
      | Binding.ty _ => false) = true ↔ ∃ B, b.2 = Binding.sub B ∧ IsNeg n B := by
    rintro ⟨X, B | B⟩
    · simp [IsNeg, frag_iff_chk n false]
    · simp
  constructor
  · intro h
    simp only [isStmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hΓ, hσ⟩, hτ⟩ := h
    exact ⟨fun b hb' => (hb b).mp (hΓ b hb'), (frag_iff_chk n false σ).mpr (by simpa using hσ),
      (frag_iff_chk n true τ).mpr (by simpa using hτ)⟩
  · rintro ⟨hΓ, hσ, hτ⟩
    simp only [isStmt, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun b hb' => (hb b).mpr (hΓ b hb'), by simpa using (frag_iff_chk n false σ).mp hσ⟩,
      by simpa using (frag_iff_chk n true τ).mp hτ⟩

/-! ### The deterministic relation -/

/-- **The deterministic relation.** `D n Γ h σ τ`: the statement `Γ ⊢ σ ≤ τ` has a derivation of
height `h` by the rules DTop, DVar and DAllNeg (Pierce's system F≤D at width `n`; Álvarez Castro,
Definition 5.7). -/
inductive D [DecidableEq Var] (n : ℕ) : Env Var → ℕ → Ty Var → Ty Var → Prop
  /-- **DTop.** Every statement `Γ ⊢ σ ≤ ⊤` holds at height 0. -/
  | dtop {Γ : Env Var} {σ : Ty Var} : D n Γ 0 σ top
  /-- **DVar.** A variable is compared through its bound, against a right side other than `⊤`. -/
  | dvar {Γ : Env Var} {X : Var} {B τ : Ty Var} {h : ℕ} :
      Binding.sub B ∈ Γ.dlookup X → τ ≠ top → D n Γ h B τ → D n Γ (h + 1) (fvar X) τ
  /-- **DAllNeg.** Two blocks are compared by opening both at fresh names bound by the right
  block's bounds and comparing the bodies with the sides flipped. -/
  | dall_neg {Γ : Env Var} {σ τ : Ty Var} {φs : List (Ty Var)} {h : ℕ} (L : Finset Var) :
      φs.length = n + 1 →
      (∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        D n (extendBlock Xs φs Γ) h (openBlock Xs τ) (openBlock Xs σ)) →
      D n Γ (h + 1) (allTop (n + 1) (neg σ)) (allBounds φs (neg τ))

private theorem allTop_neg_ne_fvar : ∀ (k : ℕ) (σ : Ty Var) (X : Var), allTop k (neg σ) ≠ fvar X
  | 0, _, _ => by simp [allTop, neg]
  | _ + 1, _, _ => by simp [allTop]

private theorem allTop_neg_ne_bvar : ∀ (k : ℕ) (σ : Ty Var) (j : ℕ), allTop k (neg σ) ≠ bvar j
  | 0, _, _ => by simp [allTop, neg]
  | _ + 1, _, _ => by simp [allTop]

private theorem allBounds_neg_ne_top : ∀ (φs : List (Ty Var)) (τ : Ty Var), allBounds φs (neg τ) ≠
    top
  | [], _ => by simp [allBounds, neg]
  | _ :: _, _ => by simp [allBounds]

private theorem allBounds_neg_ne_bvar : ∀ (φs : List (Ty Var)) (τ : Ty Var) (j : ℕ),
    allBounds φs (neg τ) ≠ bvar j
  | [], _, _ => by simp [allBounds, neg]
  | _ :: _, _, _ => by simp [allBounds]

private theorem allTop_neg_inj : ∀ {k k' : ℕ} {σ σ' : Ty Var},
    allTop k (neg σ) = allTop k' (neg σ') → k = k' ∧ σ = σ'
  | 0, 0, _, _, h => by simp only [allTop, neg, all.injEq, and_true] at h; exact ⟨rfl, h⟩
  | 0, _ + 1, _, _, h => by
    simp only [allTop, neg, all.injEq] at h
    exact absurd h.2.symm (allTop_neg_ne_bvar _ _ _)
  | _ + 1, 0, _, _, h => by
    simp only [allTop, neg, all.injEq] at h
    exact absurd h.2 (allTop_neg_ne_bvar _ _ _)
  | _ + 1, _ + 1, _, _, h => by
    simp only [allTop, all.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := allTop_neg_inj h
    exact ⟨by rw [h1], h2⟩

private theorem allBounds_neg_inj : ∀ {φs φs' : List (Ty Var)} {τ τ' : Ty Var},
    allBounds φs (neg τ) = allBounds φs' (neg τ') → φs = φs' ∧ τ = τ'
  | [], [], _, _, h => by simp only [allBounds, neg, all.injEq, and_true] at h; exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by
    simp only [allBounds, neg, all.injEq] at h
    exact absurd h.2.symm (allBounds_neg_ne_bvar _ _ _)
  | _ :: _, [], _, _, h => by
    simp only [allBounds, neg, all.injEq] at h
    exact absurd h.2 (allBounds_neg_ne_bvar _ _ _)
  | _ :: _, _ :: _, _, _, h => by
    simp only [allBounds, all.injEq] at h
    obtain ⟨h1, h2⟩ := allBounds_neg_inj h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- **Negative inversion.** Inversion of negative fragment types. -/
private theorem frag_false_inv {n : ℕ} {t : Ty Var} (h : Frag n false t) :
    (∃ X, t = fvar X) ∨ ∃ σ, ∃ L : Finset Var, t = allTop (n + 1) (neg σ) ∧
      ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        Frag n true (openBlock Xs σ) := by
  cases h with
  | var X => exact .inl ⟨X, rfl⟩
  | neg_block L h => exact .inr ⟨_, L, rfl, h⟩

/-- **Positive inversion.** Inversion of positive fragment types. -/
private theorem frag_true_inv {n : ℕ} {t : Ty Var} (h : Frag n true t) :
    t = top ∨ ∃ φs τ, ∃ L : Finset Var, t = allBounds φs (neg τ) ∧ φs.length = n + 1 ∧
      (∀ φ ∈ φs, Frag n false φ) ∧
      ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        Frag n false (openBlock Xs τ) := by
  cases h with
  | top => exact .inl rfl
  | pos_block L hlen hφs h => exact .inr ⟨_, _, L, rfl, hlen, hφs, h⟩

private theorem negEnv_extendBlock (n : ℕ) {Γ : Env Var} (hΓ : NegEnv n Γ) :
    ∀ {Xs : List Var} {φs : List (Ty Var)}, (∀ φ ∈ φs, IsNeg n φ) →
      NegEnv n (extendBlock Xs φs Γ) := by
  intro Xs
  induction Xs generalizing Γ with
  | nil => intro φs _; cases φs <;> exact hΓ
  | cons X Xs ih =>
    intro φs hφs
    cases φs with
    | nil => exact hΓ
    | cons φ φs =>
      refine ih (Γ := ⟨X, Binding.sub φ⟩ :: Γ) ?_ (fun ψ hψ => hφs ψ (by simp [hψ]))
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨φ, rfl, hφs φ (by simp)⟩
      · exact hΓ b hb

private theorem stmt_var_premise [DecidableEq Var] (n : ℕ) {Γ : Env Var} {X : Var} {B τ : Ty Var}
    (hs : IsStmt n Γ (fvar X) τ) (hB : Binding.sub B ∈ Γ.dlookup X) : IsStmt n Γ B τ := by
  obtain ⟨B', hb, hB'⟩ := hs.1 _ (List.of_mem_dlookup hB)
  cases hb
  exact ⟨hs.1, hB', hs.2.2⟩

private theorem allBounds_neg_ne_fvar : ∀ (φs : List (Ty Var)) (τ : Ty Var) (X : Var),
    allBounds φs (neg τ) ≠ fvar X
  | [], _, _ => by simp [allBounds, neg]
  | _ :: _, _, _ => by simp [allBounds]

private theorem not_pos_fvar {n : ℕ} {X : Var} : ¬ Frag n true (fvar X) := by
  intro h
  rcases frag_true_inv h with h | ⟨φs, τ, L, h, -⟩
  · cases h
  · exact allBounds_neg_ne_fvar φs τ X h.symm

/-- **Negative block body.** The body of a negative block is positive at every list of names. -/
private theorem frag_neg_block_body (n : ℕ) [HasFresh Var] {σ : Ty Var}
    (h : Frag n false (allTop (n + 1) (neg σ))) :
    ∀ Xs : List Var, Xs.length = n + 1 → Frag n true (openBlock Xs σ) := by
  intro Xs hlen
  have hc := (frag_iff_chk n false _).mp h
  rcases (chk_neg_iff n _ _).mp hc with ⟨X, hX⟩ | ⟨j, hj, -⟩ | ⟨σ', hσ', hc'⟩
  · exact absurd hX (allTop_neg_ne_fvar _ _ _)
  · exact absurd hj (allTop_neg_ne_bvar _ _ _)
  · obtain ⟨-, rfl⟩ := allTop_neg_inj hσ'
    have := chk_fwd n (tsize σ + 1) true σ (Nat.lt_succ_self _) (Xs.reverse.map some)
      (by rw [show Xs.reverse.map some = Xs.reverse.map some ++ [] by simp, map_isSome_reverse_some,
        hlen]; simpa using hc')
    rwa [show Xs.reverse.map some = Xs.reverse.map some ++ [] by simp, ← openBlock_openE,
      List.append_nil, openE_replicate_none] at this

/-- **Positive block body.** The body of a positive block is negative at every list of names. -/
private theorem frag_pos_block_body (n : ℕ) [HasFresh Var] {φs : List (Ty Var)} {τ : Ty Var}
    (h : Frag n true (allBounds φs (neg τ))) :
    ∀ Xs : List Var, Xs.length = n + 1 → Frag n false (openBlock Xs τ) := by
  intro Xs hlen
  have hc := (frag_iff_chk n true _).mp h
  rcases (chk_pos_iff n _ _).mp hc with hτ | ⟨φs', τ', hτ', hlen', -, hc'⟩
  · exact absurd hτ (allBounds_neg_ne_top _ _)
  · obtain ⟨rfl, rfl⟩ := allBounds_neg_inj hτ'
    have := chk_fwd n (tsize τ + 1) false τ (Nat.lt_succ_self _) (Xs.reverse.map some)
      (by rw [show Xs.reverse.map some = Xs.reverse.map some ++ [] by simp, map_isSome_reverse_some,
        hlen]; simpa using hc')
    rwa [show Xs.reverse.map some = Xs.reverse.map some ++ [] by simp, ← openBlock_openE,
      List.append_nil, openE_replicate_none] at this

private def swapV [DecidableEq Var] (X Y Z : Var) : Var := if Z = X then Y else if Z = Y then X
    else Z

private theorem swapV_swapV [DecidableEq Var] (X Y Z : Var) : swapV X Y (swapV X Y Z) = Z := by
  unfold swapV; split_ifs <;> simp_all

private theorem swapV_of_ne [DecidableEq Var] {X Y Z : Var} (hX : Z ≠ X) (hY : Z ≠ Y) : swapV X Y
    Z = Z := by
  simp [swapV, hX, hY]

private theorem swapV_injective [DecidableEq Var] (X Y : Var) : Function.Injective (swapV X Y) :=
    fun a b h => by
  rw [← swapV_swapV X Y a, h, swapV_swapV]

private def swapT [DecidableEq Var] (X Y : Var) : Ty Var → Ty Var
  | top => top
  | bvar j => bvar j
  | fvar Z => fvar (swapV X Y Z)
  | arrow a b => arrow (swapT X Y a) (swapT X Y b)
  | all a b => all (swapT X Y a) (swapT X Y b)
  | sum a b => sum (swapT X Y a) (swapT X Y b)

private theorem swapT_openRec [DecidableEq Var] (X Y W : Var) : ∀ (t : Ty Var) (k : ℕ),
    swapT X Y (t⟦k ↝ fvar W⟧ᵞ) = (swapT X Y t)⟦k ↝ fvar (swapV X Y W)⟧ᵞ
  | top, _ => rfl
  | bvar j, k => by by_cases h : k = j <;> simp [openRec, swapT, h]
  | fvar _, _ => rfl
  | arrow a b, k => by simp only [openRec, swapT, swapT_openRec X Y W a, swapT_openRec X Y W b]
  | all a b, k => by simp only [openRec, swapT, swapT_openRec X Y W a, swapT_openRec X Y W b]
  | sum a b, k => by simp only [openRec, swapT, swapT_openRec X Y W a, swapT_openRec X Y W b]

private theorem swapT_neg [DecidableEq Var] (X Y : Var) (t : Ty Var) : swapT X Y (neg t) = neg
    (swapT X Y t) := rfl

private theorem swapT_allTop [DecidableEq Var] (X Y : Var) (t : Ty Var) : ∀ k, swapT X Y
    (allTop k t) = allTop k (swapT X Y t)
  | 0 => rfl
  | k + 1 => by simp only [allTop, swapT, swapT_allTop X Y t k]

private theorem swapT_allBounds [DecidableEq Var] (X Y : Var) (t : Ty Var) : ∀ φs : List (Ty Var),
    swapT X Y (allBounds φs t) = allBounds (φs.map (swapT X Y)) (swapT X Y t)
  | [] => rfl
  | φ :: φs => by simp only [allBounds, swapT, List.map_cons, swapT_allBounds X Y t φs]

private theorem swapT_openBlock [DecidableEq Var] (X Y : Var) : ∀ (Ws : List Var) (t : Ty Var),
    swapT X Y (openBlock Ws t) = openBlock (Ws.map (swapV X Y)) (swapT X Y t)
  | [], _ => rfl
  | W :: Ws, t => by
    simp only [openBlock, List.map_cons, List.length_map, swapT_openBlock X Y Ws, swapT_openRec]

private theorem swapT_eq_self [DecidableEq Var] {X Y : Var} : ∀ {t : Ty Var}, X ∉ t.fv → Y ∉ t.fv
    → swapT X Y t = t
  | top, _, _ => rfl
  | bvar _, _, _ => rfl
  | fvar Z, hX, hY => by
    simp only [Ty.fv, Finset.mem_singleton] at hX hY
    simp only [swapT, swapV_of_ne (Ne.symm hX) (Ne.symm hY)]
  | arrow a b, hX, hY => by
    simp only [Ty.fv, Finset.mem_union, not_or] at hX hY
    simp only [swapT, swapT_eq_self hX.1 hY.1, swapT_eq_self hX.2 hY.2]
  | all a b, hX, hY => by
    simp only [Ty.fv, Finset.mem_union, not_or] at hX hY
    simp only [swapT, swapT_eq_self hX.1 hY.1, swapT_eq_self hX.2 hY.2]
  | sum a b, hX, hY => by
    simp only [Ty.fv, Finset.mem_union, not_or] at hX hY
    simp only [swapT, swapT_eq_self hX.1 hY.1, swapT_eq_self hX.2 hY.2]

private theorem swapT_eq_top [DecidableEq Var] {X Y : Var} {t : Ty Var} : swapT X Y t = top ↔ t =
    top := by
  cases t <;> simp [swapT]

private def swapB [DecidableEq Var] (X Y : Var) : Binding Var → Binding Var
  | .sub B => .sub (swapT X Y B)
  | .ty B => .ty (swapT X Y B)

private def swapE [DecidableEq Var] (X Y : Var) (Γ : Env Var) : Env Var :=
  Γ.map fun b => ⟨swapV X Y b.1, swapB X Y b.2⟩

private theorem dlookup_swapE [DecidableEq Var] (X Y Z : Var) : ∀ Γ : Env Var,
    (swapE X Y Γ).dlookup (swapV X Y Z) = (Γ.dlookup Z).map (swapB X Y)
  | [] => rfl
  | ⟨W, b⟩ :: Γ => by
    simp only [swapE, List.map_cons] at *
    by_cases h : Z = W
    · subst h; simp [List.dlookup_cons_eq]
    · have h' : swapV X Y Z ≠ swapV X Y W := fun e => h (swapV_injective X Y e)
      rw [List.dlookup_cons_ne _ _ h', List.dlookup_cons_ne _ _ h]
      exact dlookup_swapE X Y Z Γ

private theorem swapE_extendBlock [DecidableEq Var] (X Y : Var) : ∀ (Ws : List Var)
    (φs : List (Ty Var)) (Γ : Env Var),
    swapE X Y (extendBlock Ws φs Γ) =
      extendBlock (Ws.map (swapV X Y)) (φs.map (swapT X Y)) (swapE X Y Γ)
  | [], _, _ => by cases ‹List (Ty Var)› <;> rfl
  | _ :: _, [], _ => rfl
  | W :: Ws, φ :: φs, Γ => by
    simp only [extendBlock, List.map_cons, swapE_extendBlock X Y Ws φs]
    rfl

/-- **Context variables.** The names of a context and the free variables of their bounds. -/
private def envFv [DecidableEq Var] : Env Var → Finset Var
  | [] => ∅
  | b :: Γ => insert b.1 (b.2.fv ∪ envFv Γ)

private theorem swapE_eq_self [DecidableEq Var] {X Y : Var} : ∀ {Γ : Env Var}, X ∉ envFv Γ → Y ∉
    envFv Γ → swapE X Y Γ = Γ
  | [], _, _ => rfl
  | ⟨W, b⟩ :: Γ, hX, hY => by
    simp only [envFv, Finset.mem_insert, Finset.mem_union, not_or] at hX hY
    simp only [swapE, List.map_cons]
    have hΓ := swapE_eq_self hX.2.2 hY.2.2
    simp only [swapE] at hΓ
    rw [hΓ, swapV_of_ne (Ne.symm hX.1) (Ne.symm hY.1)]
    congr
    cases b with
    | sub B => simp only [swapB, swapT_eq_self (by simpa [Binding.fv] using hX.2.1)
        (by simpa [Binding.fv] using hY.2.1)]
    | ty B => simp only [swapB, swapT_eq_self (by simpa [Binding.fv] using hX.2.1)
        (by simpa [Binding.fv] using hY.2.1)]

private theorem D_swap [DecidableEq Var] (n : ℕ) (X Y : Var) {Γ : Env Var} {h : ℕ} {σ τ : Ty Var}
    (hd : D n Γ h σ τ) :
    D n (swapE X Y Γ) h (swapT X Y σ) (swapT X Y τ) := by
  induction hd with
  | dtop => exact .dtop
  | @dvar Γ Z B τ h hB hτ _ ih =>
    refine .dvar (B := swapT X Y B) ?_ (fun e => hτ (swapT_eq_top.mp e)) ih
    rw [dlookup_swapE, Option.mem_def.mp hB]
    rfl
  | @dall_neg Γ σ τ φs h L hlen _ ih =>
    rw [swapT_allTop, swapT_neg, swapT_allBounds, swapT_neg]
    refine .dall_neg (L.image (swapV X Y)) (by simp [hlen]) fun Zs hZs hnd hfr => ?_
    have h1 := ih (Zs.map (swapV X Y)) (by simp [hZs])
      ((List.nodup_map_iff (swapV_injective X Y)).mpr hnd)
      (fun W hW hWL => by
        obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hW
        exact hfr V hV (Finset.mem_image.mpr ⟨_, hWL, swapV_swapV X Y V⟩))
    rw [swapE_extendBlock, swapT_openBlock, swapT_openBlock, List.map_map] at h1
    have hid : Zs.map (swapV X Y ∘ swapV X Y) = Zs := by
      conv_rhs => rw [← List.map_id Zs]
      exact List.map_congr_left fun V _ => swapV_swapV X Y V
    rwa [hid] at h1

private theorem nodup_swap_step {Ps Xs Ys : List Var} {X Y : Var}
    (h : (Ps ++ (X :: Xs) ++ (Y :: Ys)).Nodup) :
    X ∉ Ps ∧ Y ∉ Ps ∧ X ∉ Xs ∧ Y ∉ Xs ∧ (Ps ++ [Y] ++ Xs ++ Ys).Nodup := by
  classical
  have hp : (Ps ++ (X :: Xs) ++ (Y :: Ys)).Perm (X :: Y :: (Ps ++ Xs ++ Ys)) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_cons]; omega
  have h' := hp.nodup_iff.mp h
  rw [List.nodup_cons, List.nodup_cons] at h'
  obtain ⟨hX, hY, hnd⟩ := h'
  simp only [List.mem_cons, List.mem_append, not_or] at hX hY
  refine ⟨hX.2.1.1, hY.1.1, hX.2.1.2, hY.1.2, ?_⟩
  have hq : (Ps ++ [Y] ++ Xs ++ Ys).Perm (Y :: (Ps ++ Xs ++ Ys)) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.count_cons,
      List.count_nil]; omega
  exact hq.nodup_iff.mpr
    (List.nodup_cons.mpr ⟨by simp only [List.mem_append, not_or]; exact hY, hnd⟩)

private theorem map_swapV_eq_self [DecidableEq Var] {X Y : Var} {Zs : List Var} (hX : X ∉ Zs)
    (hY : Y ∉ Zs) :
    Zs.map (swapV X Y) = Zs := by
  conv_rhs => rw [← List.map_id Zs]
  exact List.map_congr_left fun Z hZ =>
    swapV_of_ne (fun e => hX (e ▸ hZ)) (fun e => hY (e ▸ hZ))

/-- **Renaming the names of a block.** -/
private theorem D_rename_block [DecidableEq Var] (n : ℕ) {Γ : Env Var} {φs : List (Ty Var)}
    {s t : Ty Var} {h : ℕ}
    (S : Finset Var) (hΓ : envFv Γ ⊆ S) (hs : s.fv ⊆ S) (ht : t.fv ⊆ S)
    (hφs : ∀ φ ∈ φs, φ.fv ⊆ S) : ∀ (Xs Ys Ps : List Var), Xs.length = Ys.length →
      (Ps ++ Xs ++ Ys).Nodup → (∀ Z ∈ Xs ++ Ys, Z ∉ S) →
      D n (extendBlock (Ps ++ Xs) φs Γ) h (openBlock (Ps ++ Xs) t) (openBlock (Ps ++ Xs) s) →
      D n (extendBlock (Ps ++ Ys) φs Γ) h (openBlock (Ps ++ Ys) t) (openBlock (Ps ++ Ys) s)
  | [], [], _, _, _, _, hd => hd
  | [], _ :: _, _, hl, _, _, _ => absurd hl (by simp)
  | _ :: _, [], _, hl, _, _, _ => absurd hl (by simp)
  | X :: Xs, Y :: Ys, Ps, hl, hnd, hfr, hd => by
    obtain ⟨hXP, hYP, hXX, hYX, hnd'⟩ := nodup_swap_step hnd
    have hXS : X ∉ S := hfr X (by simp)
    have hYS : Y ∉ S := hfr Y (by simp)
    have hsw := D_swap n X Y hd
    have hmap : (Ps ++ X :: Xs).map (swapV X Y) = Ps ++ [Y] ++ Xs := by
      simp only [List.map_append, List.map_cons, map_swapV_eq_self hXP hYP,
        map_swapV_eq_self hXX hYX, List.append_assoc, List.singleton_append]
      simp [swapV]
    have hφs' : φs.map (swapT X Y) = φs := by
      conv_rhs => rw [← List.map_id φs]
      exact List.map_congr_left fun φ hφ =>
        swapT_eq_self (fun hm => hXS (hφs φ hφ hm)) (fun hm => hYS (hφs φ hφ hm))
    rw [swapE_extendBlock, swapT_openBlock, swapT_openBlock, hmap, hφs',
      swapE_eq_self (fun hm => hXS (hΓ hm)) (fun hm => hYS (hΓ hm)),
      swapT_eq_self (fun hm => hXS (ht hm)) (fun hm => hYS (ht hm)),
      swapT_eq_self (fun hm => hXS (hs hm)) (fun hm => hYS (hs hm))] at hsw
    have := D_rename_block n S hΓ hs ht hφs Xs Ys (Ps ++ [Y]) (by simpa using hl) hnd'
      (fun Z hZ => hfr Z (by simp at hZ ⊢; tauto)) hsw
    simpa only [List.append_assoc, List.singleton_append] using this

private theorem openRec_neg (i : ℕ) (δ t : Ty Var) : (neg t)⟦i ↝ δ⟧ᵞ = neg (t⟦i ↝ δ⟧ᵞ) := by
  simp [neg, openRec]

private theorem openRec_allTop (δ t : Ty Var) : ∀ (k i : ℕ),
    (allTop k t)⟦i ↝ δ⟧ᵞ = allTop k (t⟦i + k ↝ δ⟧ᵞ)
  | 0, i => rfl
  | k + 1, i => by
    simp only [allTop, openRec]
    rw [openRec_allTop δ t k (i + 1), Nat.add_right_comm, Nat.add_assoc]

private theorem openRec_allBounds_closed (δ t : Ty Var) : ∀ (φs : List (Ty Var)) (i : ℕ),
    (∀ j (hj : j < φs.length), φs[j]⟦i + j ↝ δ⟧ᵞ = φs[j]) →
    (allBounds φs t)⟦i ↝ δ⟧ᵞ = allBounds φs (t⟦i + φs.length ↝ δ⟧ᵞ)
  | [], i, _ => rfl
  | φ :: φs, i, h => by
    simp only [allBounds, openRec, List.length_cons]
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [h0, openRec_allBounds_closed δ t φs (i + 1) (fun j hj => by
      have := h (j + 1) (by simpa using hj)
      simpa [show i + (j + 1) = i + 1 + j by omega] using this), Nat.add_right_comm, Nat.add_assoc]

/-- **Closed types.** Types unchanged by opening at every index. -/
private def Closed (φ : Ty Var) : Prop := ∀ (k : ℕ) (δ : Ty Var), φ⟦k ↝ δ⟧ᵞ = φ

private theorem openRec_allBounds' (δ t : Ty Var) (φs : List (Ty Var)) (hφs : ∀ φ ∈ φs, Closed φ)
    (i : ℕ) : (allBounds φs t)⟦i ↝ δ⟧ᵞ = allBounds φs (t⟦i + φs.length ↝ δ⟧ᵞ) :=
  openRec_allBounds_closed δ t φs i fun _ hj => hφs _ (List.getElem_mem hj) _ _

private theorem getD_replicate_append {α : Type*} (m : ℕ) (b d : α) (ok : List α) (k : ℕ) :
    (List.replicate m b ++ ok).getD (k + m) d = ok.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel]

private theorem chk_closed (n : ℕ) : ∀ (N : ℕ) (b : Bool) (t : Ty Var), tsize t < N → ∀ ok : List
    Bool,
    chk n (if b then .pos else .neg) ok t = true → ∀ k, ok.getD k false = false → ∀ δ,
      t⟦k ↝ δ⟧ᵞ = t
  | 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, false, t, hN, ok, h, k, hk, δ => by
    rcases (chk_neg_iff n ok t).mp h with ⟨X, rfl⟩ | ⟨j, rfl, hj⟩ | ⟨σ, rfl, hσ⟩
    · rfl
    · have : k ≠ j := fun e => by rw [e] at hk; rw [hk] at hj; cases hj
      simp [openRec, this]
    · rw [openRec_allTop, openRec_neg, chk_closed n N true σ
        (by have := tsize_lt_allTop σ (n + 1); omega) _ hσ (k + (n + 1))
        (by rw [getD_replicate_append]; exact hk) δ]
  | N + 1, true, t, hN, ok, h, k, hk, δ => by
    rcases (chk_pos_iff n ok t).mp h with rfl | ⟨φs, τ, rfl, hlen, hφs, hτ⟩
    · rfl
    · rw [openRec_allBounds_closed δ _ φs k (fun j hj => chk_closed n N false φs[j]
        (by have := tsize_lt_allBounds_bound τ φs j hj; omega) _ (hφs j hj) (k + j)
        (by rw [getD_replicate_append]; exact hk) δ), openRec_neg, hlen,
        chk_closed n N false τ (by have := tsize_lt_allBounds_body τ φs; omega) _ hτ (k + (n + 1))
        (by rw [getD_replicate_append]; exact hk) δ]

private theorem frag_closed [HasFresh Var] {n : ℕ} {b : Bool} {t : Ty Var} (h : Frag n b t)
    : Closed t :=
  fun k δ => chk_closed n (tsize t + 1) b t (Nat.lt_succ_self _) [] ((frag_iff_chk n b t).mp h) k
    (by simp) δ

private theorem wf_lookup [DecidableEq Var] {Γ : Env Var} (hΓ : Γ.Wf) {X : Var} {B : Ty Var}
    (hB : Binding.sub B ∈ Γ.dlookup X) : B.Wf Γ := by
  induction hΓ with
  | empty => simp at hB
  | @sub Γ Y τ hΓ hτ hY ih =>
    have hok := Env.Wf.to_ok (Env.Wf.sub hΓ hτ hY)
    by_cases h : X = Y
    · subst h
      simp only [List.dlookup_cons_eq, Option.mem_def, Option.some.injEq, Binding.sub.injEq] at hB
      subst hB
      exact Ty.Wf.weaken_cons hτ hok
    · rw [List.dlookup_cons_ne _ _ h] at hB
      exact Ty.Wf.weaken_cons (ih hB) hok
  | @ty Γ Y τ hΓ hτ hY ih =>
    have hok := Env.Wf.to_ok (Env.Wf.ty hΓ hτ hY)
    by_cases h : X = Y
    · subst h
      simp [List.dlookup_cons_eq] at hB
    · rw [List.dlookup_cons_ne _ _ h] at hB
      exact Ty.Wf.weaken_cons (ih hB) hok

private theorem wf_open_cons [DecidableEq Var] [HasFresh Var] {Γ : Env Var} (hΓ : Γ.Wf)
    {a b β : Ty Var}
    (hab : (all a b).Wf Γ) (hβ : β.Wf Γ) {Y : Var} (hY : Y ∉ Γ.dom) :
    (b ⟦0 ↝ fvar Y⟧ᵞ).Wf (⟨Y, Binding.sub β⟩ :: Γ) := by
  have hwf : Env.Wf (⟨Y, Binding.sub β⟩ :: Γ) := .sub hΓ hβ hY
  exact Ty.Wf.open_lc (Env.Wf.to_ok hwf) (Ty.Wf.weaken_cons hab (Env.Wf.to_ok hwf))
    (Ty.Wf.var (σ := β) (by simp))

private theorem wf_all_bound [DecidableEq Var] {Γ : Env Var} {a b : Ty Var} (h : (all a b).Wf Γ)
    : a.Wf Γ := by
  cases h with
  | all _ ha _ => exact ha

private theorem env_wf_extendBlock [DecidableEq Var] : ∀ {Ws : List Var} {φs : List (Ty Var)}
    {Γ : Env Var},
    (extendBlock Ws φs Γ).Wf → Γ.Wf
  | [], _, _, h => by cases ‹List (Ty Var)› <;> exact h
  | _ :: _, [], _, h => h
  | W :: Ws, φ :: φs, Γ, h => by
    have := env_wf_extendBlock (Ws := Ws) (φs := φs) h
    cases this with
    | sub hΓ _ _ => exact hΓ

private theorem mem_dom_cons [DecidableEq Var] {X Y : Var} {b : Binding Var} {Γ : Env Var} :
    X ∈ Context.dom (⟨Y, b⟩ :: Γ) ↔ X = Y ∨ X ∈ Context.dom Γ := by
  simp [Context.dom]

private theorem wf_block_open [DecidableEq Var] [HasFresh Var] : ∀ (ψs : List (Ty Var))
    {Γ : Env Var} {s t : Ty Var}
    {Ys : List Var}, Γ.Wf → (allTop ψs.length (neg s)).Wf Γ → (allBounds ψs (neg t)).Wf Γ →
    (∀ ψ ∈ ψs, Closed ψ) → Ys.length = ψs.length → Ys.Nodup → (∀ Y ∈ Ys, Y ∉ Γ.dom) →
    (extendBlock Ys ψs Γ).Wf ∧ (openBlock Ys t).Wf (extendBlock Ys ψs Γ) ∧
      (openBlock Ys s).Wf (extendBlock Ys ψs Γ)
  | [], Γ, s, t, Ys, hΓ, hs, ht, _, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]
    exact ⟨hΓ, wf_all_bound ht, wf_all_bound hs⟩
  | ψ :: ψs, Γ, s, t, Ys, hΓ, hs, ht, hc, hl, hnd, hfr => by
    obtain ⟨Y, Ys', rfl⟩ : ∃ Y Ys', Ys = Y :: Ys' := by
      match Ys, hl with
      | Y :: Ys', _ => exact ⟨Y, Ys', rfl⟩
    have hψ : ψ.Wf Γ := wf_all_bound ht
    have hY : Y ∉ Γ.dom := hfr Y (by simp)
    have hΓ' : Env.Wf (⟨Y, Binding.sub ψ⟩ :: Γ) := .sub hΓ hψ hY
    have hs' := wf_open_cons hΓ hs hψ hY
    have ht' := wf_open_cons hΓ ht hψ hY
    rw [openRec_allTop, openRec_neg, Nat.zero_add] at hs'
    rw [openRec_allBounds' _ _ ψs (fun φ hφ => hc φ (by simp [hφ])), openRec_neg,
      Nat.zero_add] at ht'
    have hl' : Ys'.length = ψs.length := by simpa using hl
    have hnd' := List.nodup_cons.mp hnd
    have := wf_block_open ψs hΓ' hs' ht' (fun φ hφ => hc φ (by simp [hφ])) hl' hnd'.2
      (fun Z hZ hm => by
        rcases mem_dom_cons.mp hm with rfl | hm
        · exact hnd'.1 hZ
        · exact hfr Z (by simp [hZ]) hm)
    simpa only [extendBlock, openBlock, hl'] using this

private theorem sub_neg_iff [DecidableEq Var] {Γ : Env Var} {σ τ : Ty Var} : Sub Γ (neg σ) (neg τ)
    ↔ Sub Γ τ σ := by
  constructor
  · intro h
    cases h with
    | all _ hb _ => exact hb
  · intro h
    obtain ⟨hΓ, hτ, -⟩ := Sub.wf _ _ _ h
    refine Sub.all (Γ.dom) h (fun Y hY => ?_)
    have hwf : Env.Wf (⟨Y, Binding.sub τ⟩ :: Γ) := .sub hΓ hτ hY
    exact Sub.refl_tvar hwf (.var (σ := τ) (by simp))

/-- **Block subtyping.** A block subtyping from its premise at every fresh list of names. -/
private theorem sub_block_of_open [DecidableEq Var] [HasFresh Var] : ∀ (ψs : List (Ty Var))
    {Γ : Env Var} {s t : Ty Var}
    (L : Finset Var), (∀ ψ ∈ ψs, Closed ψ) →
    (∀ Xs : List Var, Xs.length = ψs.length → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      Sub (extendBlock Xs ψs Γ) (openBlock Xs t) (openBlock Xs s)) →
    Sub Γ (allTop ψs.length (neg s)) (allBounds ψs (neg t))
  | [], Γ, s, t, L, _, hprem => sub_neg_iff.mpr (hprem [] rfl List.nodup_nil (by simp))
  | ψ :: ψs, Γ, s, t, L, hc, hprem => by
    obtain ⟨Xs₀, hl₀, hnd₀, hfr₀⟩ := exists_fresh_list (ψs.length + 1) L
    obtain ⟨hwf₀, -, -⟩ := Sub.wf _ _ _ (hprem Xs₀ (by simpa using hl₀) hnd₀ hfr₀)
    obtain ⟨X₀, Xs₀', rfl⟩ : ∃ X Xs', Xs₀ = X :: Xs' := by
      match Xs₀, hl₀ with
      | X :: Xs', _ => exact ⟨X, Xs', rfl⟩
    have hwf₁ := env_wf_extendBlock (Ws := Xs₀') (φs := ψs) hwf₀
    obtain ⟨hΓ, hψ⟩ : Γ.Wf ∧ ψ.Wf Γ := by
      cases hwf₁ with
      | sub hΓ hψ _ => exact ⟨hΓ, hψ⟩
    refine Sub.all (L ∪ Γ.dom) (Sub.top hΓ hψ) (fun Y hY => ?_)
    simp only [Finset.mem_union, not_or] at hY
    change Sub _ ((allTop ψs.length (neg s))⟦0 ↝ fvar Y⟧ᵞ)
      ((allBounds ψs (neg t))⟦0 ↝ fvar Y⟧ᵞ)
    rw [openRec_allTop, openRec_allBounds' _ _ ψs (fun φ hφ => hc φ (by simp [hφ])), openRec_neg,
      openRec_neg, Nat.zero_add]
    refine sub_block_of_open ψs (L ∪ {Y}) (fun φ hφ => hc φ (by simp [hφ])) ?_
    intro Xs hl hnd hfr
    have hYXs : Y ∉ Xs := fun hm => by simpa using hfr Y hm
    have := hprem (Y :: Xs) (by simp [hl]) (List.nodup_cons.mpr ⟨hYXs, hnd⟩)
      (fun Z hZ => by
        rcases List.mem_cons.mp hZ with rfl | hZ
        · exact hY.1
        · exact fun hm => hfr Z hZ (Finset.mem_union_left _ hm))
    simpa only [extendBlock, openBlock, hl] using this

private theorem pos_block_bounds (n : ℕ) {φs : List (Ty Var)} {τ : Ty Var}
    (h : IsPos n (allBounds φs (neg τ))) :
    ∀ φ ∈ φs, IsNeg n φ := by
  rcases frag_true_inv h with h' | ⟨φs', τ', L, h', -, hφs, -⟩
  · exact absurd h' (allBounds_neg_ne_top _ _)
  · obtain ⟨rfl, rfl⟩ := allBounds_neg_inj h'
    exact hφs

private theorem stmt_premise_all [HasFresh Var] (n : ℕ) {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)}
    (hs : IsStmt n Γ (allTop (n + 1) (neg σ)) (allBounds φs (neg τ))) :
    ∀ Xs : List Var, Xs.length = n + 1 →
      IsStmt n (extendBlock Xs φs Γ) (openBlock Xs τ) (openBlock Xs σ) :=
  fun Xs hXs => ⟨negEnv_extendBlock n hs.1 (pos_block_bounds n hs.2.2),
    frag_pos_block_body n hs.2.2 Xs hXs, frag_neg_block_body n hs.2.1 Xs hXs⟩

private theorem sub_of_D [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var} {h : ℕ}
    {σ τ : Ty Var} (hd : D n Γ h σ τ) :
    IsStmt n Γ σ τ → Γ.Wf → σ.Wf Γ → τ.Wf Γ → Sub Γ σ τ := by
  induction hd with
  | dtop => intro _ hΓ hσ _; exact Sub.top hΓ hσ
  | dvar hB _ _ ih =>
    intro hs hΓ _ hτ
    exact Sub.trans_tvar hB (ih (stmt_var_premise n hs hB) hΓ (wf_lookup hΓ hB) hτ)
  | @dall_neg Γ σ τ φs h L hlen _ ih =>
    intro hs hΓ hσ hτ
    have hc : ∀ φ ∈ φs, Closed φ := fun φ hφ => frag_closed (pos_block_bounds n hs.2.2 φ hφ)
    have := sub_block_of_open φs (L ∪ Γ.dom) hc fun Xs hl hnd hfr => by
      have hfrL : ∀ X ∈ Xs, X ∉ L := fun X hX hm => hfr X hX (Finset.mem_union_left _ hm)
      have hfrΓ : ∀ X ∈ Xs, X ∉ Γ.dom := fun X hX hm => hfr X hX (Finset.mem_union_right _ hm)
      obtain ⟨h1, h2, h3⟩ := wf_block_open φs hΓ (by rwa [hlen]) hτ hc hl hnd hfrΓ
      exact ih Xs (by rw [hl, hlen]) hnd hfrL (stmt_premise_all n hs Xs (by rw [hl, hlen])) h1 h2 h3
    rwa [hlen] at this

private theorem envFv_fv_subset [DecidableEq Var] : ∀ (φs : List (Ty Var)), ∃ S : Finset Var, ∀ φ
    ∈ φs, φ.fv ⊆ S
  | [] => ⟨∅, by simp⟩
  | φ :: φs => by
    obtain ⟨S, hS⟩ := envFv_fv_subset φs
    exact ⟨φ.fv ∪ S, fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact Finset.subset_union_left
      · exact (hS ψ hψ).trans Finset.subset_union_right⟩

private theorem D_of_sub [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var} {A B : Ty Var}
    (hsub : Sub Γ A B) :
    (IsStmt n Γ A B → ∃ h, D n Γ h A B) ∧
    (∀ (j : ℕ) (s t : Ty Var) (ψs : List (Ty Var)), A = allTop j (neg s) →
      B = allBounds ψs (neg t) → ψs.length = j → NegEnv n Γ → (∀ ψ ∈ ψs, IsNeg n ψ) →
      (∀ Xs : List Var, Xs.length = j → IsNeg n (openBlock Xs t) ∧ IsPos n (openBlock Xs s)) →
      ∃ h, ∃ L : Finset Var, ∀ Xs : List Var, Xs.length = j → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
        D n (extendBlock Xs ψs Γ) h (openBlock Xs t) (openBlock Xs s)) := by
  induction hsub with
  | top _ _ =>
    refine ⟨fun _ => ⟨0, .dtop⟩, ?_⟩
    intro j s t ψs _ hB
    exact absurd hB.symm (allBounds_neg_ne_top _ _)
  | refl_tvar _ _ =>
    refine ⟨fun hs => absurd hs.2.2 not_pos_fvar, ?_⟩
    intro j s t ψs hA
    exact absurd hA.symm (allTop_neg_ne_fvar _ _ _)
  | @trans_tvar σ' Γ τ X hB _ ih =>
    refine ⟨fun hs => ?_, ?_⟩
    · obtain ⟨h, hd⟩ := ih.1 (stmt_var_premise n hs hB)
      by_cases hτ : τ = top
      · subst hτ; exact ⟨0, .dtop⟩
      · exact ⟨h + 1, .dvar hB hτ hd⟩
    · intro j s t ψs hA
      exact absurd hA.symm (allTop_neg_ne_fvar _ _ _)
  | arrow _ _ _ _ =>
    refine ⟨fun hs => ?_, ?_⟩
    · rcases frag_false_inv hs.2.1 with ⟨X, h⟩ | ⟨σ, L, h, -⟩
      · cases h
      · cases n <;> simp [allTop, neg] at h
    · intro j s t ψs hA
      cases j <;> simp [allTop, neg] at hA
  | sum _ _ _ _ =>
    refine ⟨fun hs => ?_, ?_⟩
    · rcases frag_false_inv hs.2.1 with ⟨X, h⟩ | ⟨σ, L, h, -⟩
      · cases h
      · cases n <;> simp [allTop, neg] at h
    · intro j s t ψs hA
      cases j <;> simp [allTop, neg] at hA
  | @all Γ σ σ' τ' τ L₀ hb hbody ihb ihbody =>
    have hblock : ∀ (j : ℕ) (s t : Ty Var) (ψs : List (Ty Var)), all σ' τ' = allTop j (neg s) →
        all σ τ = allBounds ψs (neg t) → ψs.length = j → NegEnv n Γ → (∀ ψ ∈ ψs, IsNeg n ψ) →
        (∀ Xs : List Var, Xs.length = j → IsNeg n (openBlock Xs t) ∧ IsPos n (openBlock Xs s)) →
        ∃ h, ∃ L : Finset Var, ∀ Xs : List Var, Xs.length = j → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
          D n (extendBlock Xs ψs Γ) h (openBlock Xs t) (openBlock Xs s) := by
      intro j s t ψs hA hB hlen hΓn hψs hfrag
      cases j with
      | zero =>
        rw [List.length_eq_zero_iff] at hlen
        subst hlen
        simp only [allTop, allBounds, neg, all.injEq] at hA hB
        obtain ⟨rfl, rfl⟩ := hA
        obtain ⟨rfl, rfl⟩ := hB
        obtain ⟨h, hd⟩ := ihb.1 ⟨hΓn, (hfrag [] rfl).1, (hfrag [] rfl).2⟩
        refine ⟨h, ∅, fun Xs hXs _ _ => ?_⟩
        rw [List.length_eq_zero_iff.mp hXs]
        exact hd
      | succ j =>
        obtain ⟨ψ₀, ψs', rfl⟩ : ∃ ψ₀ ψs', ψs = ψ₀ :: ψs' := by
          match ψs, hlen with
          | ψ₀ :: ψs', _ => exact ⟨ψ₀, ψs', rfl⟩
        simp only [allTop, allBounds, all.injEq] at hA hB
        obtain ⟨rfl, rfl⟩ := hA
        obtain ⟨rfl, rfl⟩ := hB
        have hlen' : ψs'.length = j := by simpa using hlen
        have hc : ∀ ψ ∈ ψs', Closed ψ := fun ψ hψ => frag_closed (hψs ψ (by simp [hψ]))
        obtain ⟨Sφ, hSφ⟩ := envFv_fv_subset (σ :: ψs')
        let S : Finset Var := envFv Γ ∪ s.fv ∪ t.fv ∪ Sφ
        obtain ⟨X₀, hX₀⟩ := HasFresh.fresh_exists (L₀ ∪ S)
        have hX₀L : X₀ ∉ L₀ := fun hm => hX₀ (Finset.mem_union_left _ hm)
        have hX₀S : X₀ ∉ S := fun hm => hX₀ (Finset.mem_union_right _ hm)
        obtain ⟨h, L₁, hD⟩ := (ihbody X₀ hX₀L).2 j (s⟦j ↝ fvar X₀⟧ᵞ) (t⟦j ↝ fvar X₀⟧ᵞ) ψs'
          (by change (allTop j (neg s))⟦0 ↝ fvar X₀⟧ᵞ = _
              rw [openRec_allTop, openRec_neg, Nat.zero_add])
          (by change (allBounds ψs' (neg t))⟦0 ↝ fvar X₀⟧ᵞ = _
              rw [openRec_allBounds' _ _ ψs' hc, openRec_neg, Nat.zero_add, hlen'])
          hlen'
          (negEnv_extendBlock (Xs := [X₀]) (φs := [σ]) n hΓn (fun ψ hψ => hψs ψ (by simp_all)))
          (fun ψ hψ => hψs ψ (by simp [hψ]))
          (fun Xs hXs => by
            have := hfrag (X₀ :: Xs) (by simp [hXs])
            simpa only [openBlock, hXs] using this)
        refine ⟨h, L₁ ∪ S ∪ {X₀}, fun Xs hXs hnd hfr => ?_⟩
        obtain ⟨Ws, hWl, hWnd, hWfr⟩ := exists_fresh_list j (L₁ ∪ S ∪ {X₀} ∪ Xs.toFinset)
        have hW := hD Ws hWl hWnd (fun W hW hm => hWfr W hW (by simp [hm]))
        have hW' : D n (extendBlock (X₀ :: Ws) (σ :: ψs') Γ) h (openBlock (X₀ :: Ws) t)
            (openBlock (X₀ :: Ws) s) := by
          simpa only [extendBlock, openBlock, hWl] using hW
        have hSs : s.fv ⊆ S := fun x hx => by simp only [S, Finset.mem_union]; tauto
        have hSt : t.fv ⊆ S := fun x hx => by simp only [S, Finset.mem_union]; tauto
        have hSΓ : envFv Γ ⊆ S := fun x hx => by simp only [S, Finset.mem_union]; tauto
        have hSφ' : ∀ φ ∈ σ :: ψs', φ.fv ⊆ S := fun φ hφ x hx => by
          have := hSφ φ hφ hx
          simp only [S, Finset.mem_union]; tauto
        have hndall : ([] ++ (X₀ :: Ws) ++ Xs).Nodup := by
          rw [List.nil_append, List.cons_append, List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨fun hm => hWfr X₀ hm (by simp), fun hm => hfr X₀ hm (by simp)⟩,
            List.Nodup.append hWnd hnd
              (List.disjoint_left.mpr fun a ha hb => hWfr a ha (by simp [hb]))⟩
        have := D_rename_block n S hSΓ hSs hSt hSφ' (X₀ :: Ws) Xs [] (by simp [hWl, hXs]) hndall
          (fun Z hZ => by
            simp only [List.cons_append, List.mem_cons, List.mem_append] at hZ
            rcases hZ with rfl | hZ | hZ
            · exact hX₀S
            · exact fun hm => hWfr Z hZ (by simp [hm])
            · exact fun hm => hfr Z hZ (by simp [hm])) (by simpa using hW')
        simpa using this
    refine ⟨fun hs => ?_, hblock⟩
    rcases frag_false_inv hs.2.1 with ⟨X, hX⟩ | ⟨s₀, L, hA, -⟩
    · cases hX
    · rcases frag_true_inv hs.2.2 with hT | ⟨φs, t₀, L', hB, hlen, hφs, -⟩
      · cases hT
      · obtain ⟨h, L₁, hD⟩ := hblock (n + 1) s₀ t₀ φs hA hB hlen hs.1 hφs (fun Xs hXs =>
          ⟨by have h2 := hs.2.2; rw [hB] at h2; exact frag_pos_block_body n h2 Xs hXs,
           by have h1 := hs.2.1; rw [hA] at h1; exact frag_neg_block_body n h1 Xs hXs⟩)
        exact ⟨h + 1, by rw [hA, hB]; exact .dall_neg L₁ hlen hD⟩

/-- **Conservativity.** On well-formed fragment statements, full F-sub subtyping is the
deterministic relation (Pierce, Lemma 6.3.9; Álvarez Castro, Theorem 5.9). -/
theorem sub_iff_exists_D [DecidableEq Var] [HasFresh Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) (hσ : σ.Wf Γ) (hτ : τ.Wf Γ) :
    Sub Γ σ τ ↔ ∃ h, D n Γ h σ τ := by
  exact ⟨fun hsub => (D_of_sub n hsub).1 hs, fun ⟨_, hd⟩ => sub_of_D n hd hs hΓ hσ hτ⟩

/-! ### Determinism -/

private theorem D_top_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ : Ty Var} {h : ℕ} :
    D n Γ h σ top ↔ h = 0 := by
  constructor
  · intro hd
    generalize ht : (top : Ty Var) = t at hd
    cases hd with
    | dtop => rfl
    | dvar _ hτ _ => exact absurd ht.symm hτ
    | dall_neg _ _ _ => exact absurd ht.symm (allBounds_neg_ne_top _ _)
  · rintro rfl; exact .dtop

private theorem D_var_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var} {τ : Ty Var} {h : ℕ}
    (hτ : τ ≠ top) :
    D n Γ h (fvar X) τ ↔ ∃ h' B, h = h' + 1 ∧ Binding.sub B ∈ Γ.dlookup X ∧ D n Γ h' B τ := by
  constructor
  · intro hd
    generalize hx : (fvar X : Ty Var) = s at hd
    cases hd with
    | dtop => exact absurd rfl hτ
    | dvar hB _ hd' => cases hx; exact ⟨_, _, rfl, hB, hd'⟩
    | dall_neg _ _ _ => exact absurd hx.symm (allTop_neg_ne_fvar _ _ _)
  · rintro ⟨h', B, rfl, hB, hd⟩; exact .dvar hB hτ hd

private theorem D_all_neg_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} {h : ℕ}
    (hlen : φs.length = n + 1) :
    D n Γ h (allTop (n + 1) (neg σ)) (allBounds φs (neg τ)) ↔
      ∃ h', ∃ L : Finset Var, h = h' + 1 ∧ ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup →
        (∀ X ∈ Xs, X ∉ L) → D n (extendBlock Xs φs Γ) h' (openBlock Xs τ) (openBlock Xs σ) := by
  constructor
  · intro hd
    generalize hs : allTop (n + 1) (neg σ) = s at hd
    generalize ht : allBounds φs (neg τ) = t at hd
    cases hd with
    | dtop => exact absurd ht (allBounds_neg_ne_top _ _)
    | dvar _ _ _ => exact absurd hs (allTop_neg_ne_fvar _ _ _)
    | dall_neg L _ hd' =>
      obtain ⟨-, rfl⟩ := allTop_neg_inj hs
      obtain ⟨rfl, rfl⟩ := allBounds_neg_inj ht
      exact ⟨_, L, rfl, hd'⟩
  · rintro ⟨h', L, rfl, hd⟩; exact .dall_neg L hlen hd

/-- **Unique heights.** All derivations of a statement have the same height. -/
theorem D.height_unique [DecidableEq Var] [HasFresh Var] {n : ℕ} {Γ : Env Var} {h h' : ℕ}
    {σ τ : Ty Var} (hd : D n Γ h σ τ) (hd' : D n Γ h' σ τ) : h = h' := by
  induction hd generalizing h' with
  | dtop => exact (D_top_iff.mp hd').symm
  | dvar hB hτ _ ih =>
    obtain ⟨h'', B', rfl, hB', hd''⟩ := (D_var_iff hτ).mp hd'
    rw [Option.mem_def] at hB hB'
    rw [hB] at hB'
    cases hB'
    rw [ih hd'']
  | @dall_neg Γ σ τ φs h L hlen _ ih =>
    obtain ⟨h'', L', rfl, hD'⟩ := (D_all_neg_iff hlen).mp hd'
    obtain ⟨Xs, hl, hnd, hfr⟩ := exists_fresh_list (n + 1) (L ∪ L')
    rw [ih Xs hl hnd (fun X hX hm => hfr X hX (Finset.mem_union_left _ hm))
      (hD' Xs hl hnd (fun X hX hm => hfr X hX (Finset.mem_union_right _ hm)))]

/-- **Rule exclusivity, DTop.** A statement with right side `⊤` is derived by DTop only, at
height 0. -/
theorem D.top_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ : Ty Var} {h : ℕ} :
    D n Γ h σ top ↔ h = 0 := by
  exact D_top_iff

/-- **Rule exclusivity, DVar.** Against a right side other than `⊤`, a variable is derived by
DVar only, through its bound. -/
theorem D.var_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var} {τ : Ty Var} {h : ℕ}
    (hτ : τ ≠ top) :
    D n Γ h (fvar X) τ ↔ ∃ h' B, h = h' + 1 ∧ Binding.sub B ∈ Γ.dlookup X ∧ D n Γ h' B τ := by
  exact D_var_iff hτ

/-- **Rule exclusivity, DAllNeg.** A negative block against a positive block is derived by
DAllNeg only, from the flipped comparison of the bodies at every name list avoiding some finite
set. -/
theorem D.all_neg_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} {h : ℕ} (hlen : φs.length = n + 1) :
    D n Γ h (allTop (n + 1) (neg σ)) (allBounds φs (neg τ)) ↔
      ∃ h', ∃ L : Finset Var, h = h' + 1 ∧ ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup →
        (∀ X ∈ Xs, X ∉ L) → D n (extendBlock Xs φs Γ) h' (openBlock Xs τ) (openBlock Xs σ) := by
  exact D_all_neg_iff hlen

/-- **Premise closure, DVar** (Pierce, Fact 6.3.2). The premise of a fragment statement under DVar
is a fragment statement. -/
theorem IsStmt.var_premise [DecidableEq Var] {n : ℕ} {Γ : Env Var} {X : Var} {B τ : Ty Var}
    (hs : IsStmt n Γ (fvar X) τ) (hB : Binding.sub B ∈ Γ.dlookup X) : IsStmt n Γ B τ := by
  exact stmt_var_premise n hs hB

/-- **Premise closure, DAllNeg** (Pierce, Fact 6.3.2). The premises of a fragment statement under
DAllNeg are fragment statements, at every name list avoiding some finite set. -/
theorem IsStmt.all_neg_premise {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    {φs : List (Ty Var)} (hlen : φs.length = n + 1)
    (hs : IsStmt n Γ (allTop (n + 1) (neg σ)) (allBounds φs (neg τ))) :
    ∃ L : Finset Var, ∀ Xs : List Var, Xs.length = n + 1 → Xs.Nodup → (∀ X ∈ Xs, X ∉ L) →
      IsStmt n (extendBlock Xs φs Γ) (openBlock Xs τ) (openBlock Xs σ) := by
  classical
  -- `hs` already fixes the block width, so `hlen` is implied; it is referenced, not needed.
  have _ := hlen
  rcases frag_false_inv hs.2.1 with ⟨X, hX⟩ | ⟨σ', L₁, hσ', h₁⟩
  · exact absurd hX (allTop_neg_ne_fvar _ _ _)
  · rcases frag_true_inv hs.2.2 with hT | ⟨φs', τ', L₂, hτ', -, hφs', h₂⟩
    · exact absurd hT (allBounds_neg_ne_top _ _)
    · obtain ⟨-, rfl⟩ := allTop_neg_inj hσ'
      obtain ⟨rfl, rfl⟩ := allBounds_neg_inj hτ'
      exact ⟨L₁ ∪ L₂, fun Xs hl hnd hfr => ⟨negEnv_extendBlock n hs.1 hφs',
        h₂ Xs hl hnd (fun X hX hm => hfr X hX (Finset.mem_union_right _ hm)),
        h₁ Xs hl hnd (fun X hX hm => hfr X hX (Finset.mem_union_left _ hm))⟩⟩

/-! ### Elaboration -/

/-- **Splitting two blocks.** `peel k σ τ` splits a negative block `σ` and a positive block `τ`,
both of width `k+1`, into the bounds of `τ` and the two bodies. -/
def peel : ℕ → Ty Var → Ty Var → Option (List (Ty Var) × Ty Var × Ty Var)
  | 0, all top (all σ (bvar 0)), all φ (all τ (bvar 0)) => some ([φ], σ, τ)
  | k + 1, all top σ, all φ τ => (peel k σ τ).map fun r => (φ :: r.1, r.2.1, r.2.2)
  | _, _, _ => none

/-- **Fresh names.** `freshList k s` is a list of `k` distinct names outside `s`, each chosen by
`HasFresh.fresh`. -/
def freshList [DecidableEq Var] [HasFresh Var] : ℕ → Finset Var → List Var
  | 0, _ => []
  | k + 1, s => HasFresh.fresh s :: freshList k (insert (HasFresh.fresh s) s)

/-- **One-step elaboration** (Pierce, Definition 6.3.10). The premise of the only rule that can
derive the statement other than DTop: `none` on statements `Γ ⊢ σ ≤ ⊤`; DVar replaces a variable
by its bound; DAllNeg opens both blocks at names fresh for the context and both sides, and flips
the sides. -/
def elabStep [DecidableEq Var] [HasFresh Var] (n : ℕ) (Γ : Env Var) (σ τ : Ty Var) :
    Option (Env Var × Ty Var × Ty Var) :=
  match τ with
  | top => none
  | _ =>
    match σ with
    | fvar X =>
      match Γ.dlookup X with
      | some (Binding.sub B) => some (Γ, B, τ)
      | _ => none
    | _ =>
      match peel n σ τ with
      | some (φs, σ', τ') =>
        some (extendBlock (freshList (n + 1) (Γ.dom ∪ σ.fv ∪ τ.fv)) φs Γ,
          openBlock (freshList (n + 1) (Γ.dom ∪ σ.fv ∪ τ.fv)) τ',
          openBlock (freshList (n + 1) (Γ.dom ∪ σ.fv ∪ τ.fv)) σ')
      | none => none

/-- **Running the elaboration.** `elabRun n k Γ σ τ`: at most `k` elaboration steps from
`Γ ⊢ σ ≤ τ` reach a statement whose right side is `⊤`. -/
def elabRun [DecidableEq Var] [HasFresh Var] (n : ℕ) : ℕ → Env Var → Ty Var → Ty Var → Bool
  | _, _, _, top => true
  | 0, _, _, _ => false
  | k + 1, Γ, σ, τ =>
    match elabStep n Γ σ τ with
    | some J => elabRun n k J.1 J.2.1 J.2.2
    | none => false

private theorem fv_subset_openRec [DecidableEq Var] : ∀ (t : Ty Var) (k : ℕ) (δ : Ty Var), t.fv ⊆
    (t⟦k ↝ δ⟧ᵞ).fv
  | top, _, _ => by simp [Ty.fv]
  | bvar _, _, _ => by simp [Ty.fv]
  | fvar _, _, _ => by simp [Ty.fv, openRec]
  | arrow a b, k, δ => Finset.union_subset_union (fv_subset_openRec a k δ) (fv_subset_openRec b k δ)
  | all a b, k, δ => Finset.union_subset_union (fv_subset_openRec a k δ) (fv_subset_openRec b _ δ)
  | sum a b, k, δ => Finset.union_subset_union (fv_subset_openRec a k δ) (fv_subset_openRec b k δ)

private theorem mem_dom_of_dlookup [DecidableEq Var] {Γ : Env Var} {X : Var} {b : Binding Var}
    (h : b ∈ Γ.dlookup X) :
    X ∈ Γ.dom := by
  have := List.of_mem_dlookup h
  simp only [Context.dom, List.mem_toFinset]
  exact List.mem_keys_of_mem this

private theorem wf_fv [DecidableEq Var] [HasFresh Var] {Γ : Env Var} {τ : Ty Var} (h : τ.Wf Γ)
    : τ.fv ⊆ Γ.dom := by
  induction h with
  | top => simp [Ty.fv]
  | var hB => simpa [Ty.fv] using mem_dom_of_dlookup hB
  | arrow _ _ iha ihb => exact Finset.union_subset iha ihb
  | sum _ _ iha ihb => exact Finset.union_subset iha ihb
  | @all Γ a b L _ _ iha ihb =>
    refine Finset.union_subset iha fun x hx => ?_
    obtain ⟨Y, hY⟩ := HasFresh.fresh_exists (L ∪ b.fv)
    simp only [Finset.mem_union, not_or] at hY
    have := ihb Y hY.1 (fv_subset_openRec b 0 (fvar Y) hx)
    rcases mem_dom_cons.mp this with rfl | h
    · exact absurd hx hY.2
    · exact h

private theorem wf_envFv [DecidableEq Var] [HasFresh Var] {Γ : Env Var} (hΓ : Γ.Wf) : envFv Γ ⊆
    Γ.dom := by
  induction hΓ with
  | empty => simp [envFv]
  | @sub Γ X τ _ hτ _ ih =>
    intro x hx
    simp only [envFv, Finset.mem_insert, Finset.mem_union, Binding.fv] at hx
    rcases hx with rfl | hx | hx
    · simp [Context.dom]
    · exact mem_dom_cons.mpr (.inr (wf_fv hτ hx))
    · exact mem_dom_cons.mpr (.inr (ih hx))
  | @ty Γ X τ _ hτ _ ih =>
    intro x hx
    simp only [envFv, Finset.mem_insert, Finset.mem_union, Binding.fv] at hx
    rcases hx with rfl | hx | hx
    · simp [Context.dom]
    · exact mem_dom_cons.mpr (.inr (wf_fv hτ hx))
    · exact mem_dom_cons.mpr (.inr (ih hx))

private theorem fv_neg [DecidableEq Var] (t : Ty Var) : (neg t).fv = t.fv := by simp [neg, Ty.fv]

private theorem fv_allTop [DecidableEq Var] (t : Ty Var) : ∀ k : ℕ, (allTop k t).fv = t.fv
  | 0 => rfl
  | k + 1 => by simp [allTop, Ty.fv, fv_allTop t k]

private theorem fv_allBounds_body [DecidableEq Var] (t : Ty Var) : ∀ φs : List (Ty Var), t.fv ⊆
    (allBounds φs t).fv
  | [] => subset_rfl
  | _ :: φs => (fv_allBounds_body t φs).trans Finset.subset_union_right

private theorem fv_allBounds_bound [DecidableEq Var] (t : Ty Var) : ∀ φs : List (Ty Var), ∀ φ ∈
    φs, φ.fv ⊆ (allBounds φs t).fv
  | [], _, h => by simp at h
  | ψ :: φs, φ, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Finset.subset_union_left
    · exact (fv_allBounds_bound t φs φ h).trans Finset.subset_union_right

private theorem peel_spec (s t : Ty Var) : ∀ (k : ℕ) (φs : List (Ty Var)), φs.length = k + 1 →
    peel k (allTop (k + 1) (neg s)) (allBounds φs (neg t)) = some (φs, s, t)
  | 0, [φ], _ => rfl
  | k + 1, φ :: φs, hl => by
    have := peel_spec s t k φs (by simpa using hl)
    simp only [allTop, allBounds] at this ⊢
    simp [peel, this]

private theorem freshList_spec' [DecidableEq Var] [HasFresh Var] : ∀ (k : ℕ) (s : Finset Var),
    (freshList k s).length = k ∧ (freshList k s).Nodup ∧ ∀ X ∈ freshList k s, X ∉ s
  | 0, _ => by simp [freshList]
  | k + 1, s => by
    obtain ⟨h1, h2, h3⟩ := freshList_spec' k (insert (HasFresh.fresh s) s)
    refine ⟨by simp [freshList, h1], ?_, ?_⟩
    · simp only [freshList, List.nodup_cons]
      exact ⟨fun hm => h3 _ hm (Finset.mem_insert_self _ _), h2⟩
    · intro X hX
      simp only [freshList, List.mem_cons] at hX
      rcases hX with rfl | hX
      · exact HasFresh.fresh_notMem s
      · exact fun hm => h3 X hX (Finset.mem_insert_of_mem hm)

private theorem elabStep_top [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var} {σ : Ty Var}
    : elabStep n Γ σ top = none := rfl

private theorem elabStep_var [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var} {X : Var}
    {φs : List (Ty Var)} {t : Ty Var} :
    elabStep n Γ (fvar X) (allBounds φs (neg t)) = (match Γ.dlookup X with
      | some (Binding.sub B) => some (Γ, B, allBounds φs (neg t))
      | _ => none) := by
  obtain ⟨a, b, hab⟩ := allBounds_neg_isAll φs t
  rw [hab]; rfl

private theorem elabStep_block [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var}
    {s t : Ty Var} {φs : List (Ty Var)}
    (hlen : φs.length = n + 1) :
    elabStep n Γ (allTop (n + 1) (neg s)) (allBounds φs (neg t)) =
      some (extendBlock (freshList (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
          (allBounds φs (neg t)).fv)) φs Γ,
        openBlock (freshList (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
          (allBounds φs (neg t)).fv)) t,
        openBlock (freshList (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
          (allBounds φs (neg t)).fv)) s) := by
  have hp := peel_spec s t n φs hlen
  obtain ⟨a, b, hab⟩ := allBounds_neg_isAll φs t
  rw [hab] at hp ⊢
  simp only [allTop] at hp ⊢
  unfold elabStep
  simp only [hp]

/-- **The elaboration step.** On a fragment statement in a well-formed context, a derivation of
height `h+1` is a derivation of height `h` of the elaborated statement. -/
theorem D.succ_iff_elabStep [DecidableEq Var] [HasFresh Var] {n : ℕ} {Γ : Env Var}
    {σ τ : Ty Var} {h : ℕ} (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) :
    D n Γ (h + 1) σ τ ↔ ∃ J, elabStep n Γ σ τ = some J ∧ D n J.1 h J.2.1 J.2.2 := by
  rcases frag_true_inv hs.2.2 with rfl | ⟨φs, t, Lt, rfl, hlen, hφs, -⟩
  · simp [D_top_iff, elabStep_top]
  · have hτ : allBounds φs (neg t) ≠ top := allBounds_neg_ne_top _ _
    rcases frag_false_inv hs.2.1 with ⟨X, rfl⟩ | ⟨s, Ls, rfl, -⟩
    · rw [D_var_iff hτ, elabStep_var]
      constructor
      · rintro ⟨h', B, hh, hB, hd⟩
        rw [Option.mem_def.mp hB]
        exact ⟨_, rfl, by rwa [Nat.succ_injective hh]⟩
      · rintro ⟨J, hJ, hd⟩
        split at hJ
        · rename_i B hB
          cases hJ
          exact ⟨h, B, rfl, hB, hd⟩
        · cases hJ
    · rw [D_all_neg_iff hlen, elabStep_block n hlen]
      set Ys := freshList (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
        (allBounds φs (neg t)).fv) with hYs
      obtain ⟨hYl, hYnd, hYfr⟩ := freshList_spec' (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
        (allBounds φs (neg t)).fv)
      rw [← hYs] at hYl hYnd hYfr
      let S := Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪ (allBounds φs (neg t)).fv
      have hSΓ : envFv Γ ⊆ S := (wf_envFv hΓ).trans (fun x hx => by
        simp only [S, Finset.mem_union]; exact .inl (.inl hx))
      have hSs : s.fv ⊆ S := fun x hx => by
        simp only [S, Finset.mem_union, fv_allTop, fv_neg]; tauto
      have hSt : t.fv ⊆ S := fun x hx => by
        have := fv_allBounds_body (neg t) φs (by rwa [fv_neg])
        simp only [S, Finset.mem_union]; tauto
      have hSφ : ∀ φ ∈ φs, φ.fv ⊆ S := fun φ hφ x hx => by
        have := fv_allBounds_bound (neg t) φs φ hφ hx
        simp only [S, Finset.mem_union]; tauto
      constructor
      · rintro ⟨h', L, hh, hD⟩
        obtain rfl := Nat.succ_injective hh
        obtain ⟨Zs, hZl, hZnd, hZfr⟩ := exists_fresh_list (n + 1) (L ∪ S ∪ Ys.toFinset)
        have hZ := hD Zs hZl hZnd (fun Z hZ hm => hZfr Z hZ (by simp [hm]))
        refine ⟨_, rfl, ?_⟩
        have hnd2 : ([] ++ Zs ++ Ys).Nodup := by
          rw [List.nil_append]
          exact List.Nodup.append hZnd hYnd
            (List.disjoint_left.mpr fun a ha hb => hZfr a ha (by simp [hb]))
        have := D_rename_block n S hSΓ hSs hSt hSφ Zs Ys [] (by rw [hZl, hYl]) hnd2
          (fun Z hZ' => by
            rcases List.mem_append.mp hZ' with hZ' | hZ'
            · exact fun hm => hZfr Z hZ' (by simp [hm])
            · exact hYfr Z hZ') (by simpa using hZ)
        simpa using this
      · rintro ⟨J, hJ, hd⟩
        cases hJ
        refine ⟨h, S ∪ Ys.toFinset, rfl, fun Xs hXl hXnd hXfr => ?_⟩
        have hnd2 : ([] ++ Ys ++ Xs).Nodup := by
          rw [List.nil_append]
          exact List.Nodup.append hYnd hXnd
            (List.disjoint_left.mpr fun a ha hb => hXfr a hb (by simp [ha]))
        have := D_rename_block n S hSΓ hSs hSt hSφ Ys Xs [] (by rw [hXl, hYl]) hnd2
          (fun Z hZ' => by
            rcases List.mem_append.mp hZ' with hZ' | hZ'
            · exact hYfr Z hZ'
            · exact fun hm => hXfr Z hZ' (by simp [hm])) (by simpa using hd)
        simpa using this

/-- **Height zero.** Exactly the statements `Γ ⊢ σ ≤ ⊤` hold at height 0. -/
theorem D.zero_iff [DecidableEq Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var} :
    D n Γ 0 σ τ ↔ τ = top := by
  constructor
  · intro hd
    generalize hz : (0 : ℕ) = z at hd
    cases hd with
    | dtop => rfl
    | dvar _ _ _ => omega
    | dall_neg _ _ _ => omega
  · rintro rfl; exact .dtop

private theorem elabRun_top [DecidableEq Var] [HasFresh Var] (n : ℕ) {k : ℕ} {Γ : Env Var}
    {σ : Ty Var} : elabRun n k Γ σ top = true := by
  cases k <;> rfl

private theorem elabRun_zero [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var} {σ τ : Ty Var}
    (hτ : τ ≠ top) : elabRun n 0 Γ σ τ = false := by
  cases τ with
  | top => exact absurd rfl hτ
  | _ => rfl

private theorem elabRun_succ [DecidableEq Var] [HasFresh Var] (n : ℕ) {k : ℕ} {Γ : Env Var}
    {σ τ : Ty Var} (hτ : τ ≠ top) :
    elabRun n (k + 1) Γ σ τ = (match elabStep n Γ σ τ with
      | some J => elabRun n k J.1 J.2.1 J.2.2
      | none => false) := by
  cases τ with
  | top => exact absurd rfl hτ
  | _ => rfl

private theorem elabStep_spec [DecidableEq Var] [HasFresh Var] (n : ℕ) {Γ : Env Var}
    {σ τ : Ty Var} {J : Env Var × Ty Var × Ty Var}
    (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) (hσ : σ.Wf Γ) (hτ : τ.Wf Γ)
    (hJ : elabStep n Γ σ τ = some J) :
    IsStmt n J.1 J.2.1 J.2.2 ∧ J.1.Wf ∧ J.2.1.Wf J.1 ∧ J.2.2.Wf J.1 := by
  rcases frag_true_inv hs.2.2 with rfl | ⟨φs, t, Lt, rfl, hlen, hφs, -⟩
  · rw [elabStep_top] at hJ; cases hJ
  · rcases frag_false_inv hs.2.1 with ⟨X, rfl⟩ | ⟨s, Ls, rfl, -⟩
    · rw [elabStep_var] at hJ
      split at hJ
      · rename_i B hB
        cases hJ
        exact ⟨stmt_var_premise n hs hB, hΓ, wf_lookup hΓ hB, hτ⟩
      · cases hJ
    · rw [elabStep_block n hlen] at hJ
      cases hJ
      obtain ⟨hYl, hYnd, hYfr⟩ := freshList_spec' (n + 1) (Γ.dom ∪ (allTop (n + 1) (neg s)).fv ∪
        (allBounds φs (neg t)).fv)
      have hc : ∀ φ ∈ φs, Closed φ := fun φ hφ => frag_closed (hφs φ hφ)
      obtain ⟨h1, h2, h3⟩ := wf_block_open φs hΓ (by rwa [hlen]) hτ hc (by rw [hYl, hlen]) hYnd
        (fun Y hY hm => hYfr Y hY (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
      exact ⟨stmt_premise_all n hs _ hYl, h1, h2, h3⟩

private theorem run_of_D [DecidableEq Var] [HasFresh Var] (n : ℕ) : ∀ (h : ℕ) {Γ : Env Var}
    {σ τ : Ty Var}, IsStmt n Γ σ τ → Γ.Wf → σ.Wf Γ →
    τ.Wf Γ → D n Γ h σ τ → elabRun n h Γ σ τ = true
  | 0, Γ, σ, τ, _, _, _, _, hd => by
    rw [D.zero_iff.mp hd]; exact elabRun_top n
  | h + 1, Γ, σ, τ, hs, hΓ, hσ, hτ, hd => by
    by_cases hτt : τ = top
    · subst hτt; exact elabRun_top n
    · obtain ⟨J, hJ, hdJ⟩ := (D.succ_iff_elabStep hs hΓ).mp hd
      rw [elabRun_succ n hτt, hJ]
      obtain ⟨hsJ, hΓJ, hσJ, hτJ⟩ := elabStep_spec n hs hΓ hσ hτ hJ
      exact run_of_D n h hsJ hΓJ hσJ hτJ hdJ

private theorem D_of_run [DecidableEq Var] [HasFresh Var] (n : ℕ) : ∀ (k : ℕ) {Γ : Env Var}
    {σ τ : Ty Var}, IsStmt n Γ σ τ → Γ.Wf → σ.Wf Γ →
    τ.Wf Γ → elabRun n k Γ σ τ = true → ∃ h, D n Γ h σ τ
  | k, Γ, σ, τ, hs, hΓ, hσ, hτ, hrun => by
    by_cases hτt : τ = top
    · subst hτt; exact ⟨0, .dtop⟩
    · cases k with
      | zero => rw [elabRun_zero n hτt] at hrun; cases hrun
      | succ k =>
        rw [elabRun_succ n hτt] at hrun
        split at hrun
        · rename_i J hJ
          obtain ⟨hsJ, hΓJ, hσJ, hτJ⟩ := elabStep_spec n hs hΓ hσ hτ hJ
          obtain ⟨h, hdJ⟩ := D_of_run n k hsJ hΓJ hσJ hτJ hrun
          exact ⟨h + 1, (D.succ_iff_elabStep hs hΓ).mpr ⟨J, hJ, hdJ⟩⟩
        · cases hrun

/-- **The algorithm.** On well-formed fragment statements, full F-sub subtyping holds exactly when
iterating the elaboration reaches a statement whose right side is `⊤`: on the fragment, the full
subtyping algorithm is the iteration of one partial function. -/
theorem sub_iff_elabRun [DecidableEq Var] [HasFresh Var] {n : ℕ} {Γ : Env Var} {σ τ : Ty Var}
    (hs : IsStmt n Γ σ τ) (hΓ : Γ.Wf) (hσ : σ.Wf Γ) (hτ : τ.Wf Γ) :
    Sub Γ σ τ ↔ ∃ k, elabRun n k Γ σ τ = true := by
  constructor
  · intro hsub
    obtain ⟨h, hd⟩ := (D_of_sub n hsub).1 hs
    exact ⟨h, run_of_D n h hs hΓ hσ hτ hd⟩
  · rintro ⟨k, hrun⟩
    obtain ⟨h, hd⟩ := D_of_run n k hs hΓ hσ hτ hrun
    exact sub_of_D n hd hs hΓ hσ hτ

end Cslib.LambdaCalculus.LocallyNameless.Fsub.Deterministic
