/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Action logic and infinitary action logic

The three calculi share ordered, possibly empty antecedents, not the nonempty antecedents of
Lambek's original calculus. Only ACT has primitive cut; the countably branching left-star rule
of ACTω belongs to an inductive proof system, so its proofs are well-founded. The `false` index
of `Formula` excludes star from MALC's language, even from its identity axiom.

Reference: S. Kuznetsov, “Action Logic is Undecidable”, *ACM Transactions on Computational Logic*
22 (2021), doi:10.1145/3445810; [author's version](https://arxiv.org/abs/1912.11273v1), §§1.1–1.2.
-/

namespace MathlibExt.ActionLogic

universe u v

/-- The star-free system, its finitary extension with cut, and its infinitary extension. -/
inductive System where | malc | act | omega
  deriving DecidableEq

/-- Only the two action logics have a star connective. -/
abbrev System.hasStar : System → Bool
  | .malc => false
  | .act | .omega => true

/-- Formulas on variables `V`, indexed by whether the language includes Kleene star. -/
inductive Formula (V : Type u) : Bool → Type u where
  | var {s} (x : V) : Formula V s
  | zero {s} : Formula V s
  | one {s} : Formula V s
  | mul {s} (a b : Formula V s) : Formula V s
  | under {s} (a b : Formula V s) : Formula V s
  | over {s} (b a : Formula V s) : Formula V s
  | meet {s} (a b : Formula V s) : Formula V s
  | join {s} (a b : Formula V s) : Formula V s
  | star (a : Formula V true) : Formula V true

variable {V : Type u} {s : System}

/-- The sequent calculi of Kuznetsov §1.2. `under a b` is `a ∖ b`, and `over b a` is `b / a`.
The right ω-system rule takes an ordered list of blocks, including the empty list; the left rule
requires the premise for *every* natural number, including zero. There are no structural rules
permuting, weakening or contracting the antecedent. -/
inductive Derives : (s : System) → List (Formula V s.hasStar) → Formula V s.hasStar → Prop where
  | ax {s : System} (a) : Derives s [a] a
  | zeroL {s : System} {Γ Δ c} : Derives s (Γ ++ .zero :: Δ) c
  | oneR {s : System} : Derives s [] .one
  | oneL {s : System} {Γ Δ c} : Derives s (Γ ++ Δ) c → Derives s (Γ ++ .one :: Δ) c
  | mulL {s : System} {Γ Δ a b c} :
      Derives s (Γ ++ a :: b :: Δ) c → Derives s (Γ ++ .mul a b :: Δ) c
  | mulR {s : System} {Γ Δ a b} : Derives s Γ a → Derives s Δ b → Derives s (Γ ++ Δ) (.mul a b)
  | underL {s : System} {Γ Δ P a b c} : Derives s P a → Derives s (Γ ++ b :: Δ) c →
      Derives s (Γ ++ P ++ .under a b :: Δ) c
  | underR {s : System} {P a b} : Derives s (a :: P) b → Derives s P (.under a b)
  | overL {s : System} {Γ Δ P a b c} : Derives s P a → Derives s (Γ ++ b :: Δ) c →
      Derives s (Γ ++ [.over b a] ++ P ++ Δ) c
  | overR {s : System} {P a b} : Derives s (P ++ [a]) b → Derives s P (.over b a)
  | meetL₁ {s : System} {Γ Δ a b c} :
      Derives s (Γ ++ a :: Δ) c → Derives s (Γ ++ .meet a b :: Δ) c
  | meetL₂ {s : System} {Γ Δ a b c} :
      Derives s (Γ ++ b :: Δ) c → Derives s (Γ ++ .meet a b :: Δ) c
  | meetR {s : System} {Γ a b} : Derives s Γ a → Derives s Γ b → Derives s Γ (.meet a b)
  | joinL {s : System} {Γ Δ a b c} : Derives s (Γ ++ a :: Δ) c → Derives s (Γ ++ b :: Δ) c →
      Derives s (Γ ++ .join a b :: Δ) c
  | joinR₁ {s : System} {Γ a b} : Derives s Γ a → Derives s Γ (.join a b)
  | joinR₂ {s : System} {Γ a b} : Derives s Γ b → Derives s Γ (.join a b)
  | cut {Γ Δ P a c} : Derives .act P a → Derives .act (Γ ++ a :: Δ) c →
      Derives .act (Γ ++ P ++ Δ) c
  | starL {a b} : Derives .act [] b → Derives .act [a, b] b → Derives .act [a.star] b
  | starR₀ {a : Formula V true} : Derives .act [] a.star
  | starR {P Δ a} : Derives .act P a → Derives .act Δ a.star → Derives .act (P ++ Δ) a.star
  | omegaL {Γ Δ a c} : (∀ n : ℕ, Derives .omega (Γ ++ List.replicate n a ++ Δ) c) →
      Derives .omega (Γ ++ a.star :: Δ) c
  | omegaR {blocks : List (List (Formula V true))} {a} :
      (∀ P ∈ blocks, Derives .omega P a) → Derives .omega blocks.flatten a.star

/-- A logic between ACT and ACTω is just a set of sequents between their derivability sets. -/
def Between (L : Set (List (Formula V true) × Formula V true)) : Prop :=
  {q | Derives .act q.1 q.2} ⊆ L ∧ L ⊆ {q | Derives .omega q.1 q.2}

/-! ## Algebraic semantics (Kuznetsov §1.1, Definitions 1 and 2) -/

/-- Left and right residuals of a not necessarily commutative monoid product. No arbitrary
suprema or lattice distributivity are assumed. -/
class Residuation (A : Type v) [Monoid A] [PartialOrder A] where
  /-- Left division `a ∖ c`. -/
  under : A → A → A
  /-- Right division `c / b`. -/
  over : A → A → A
  /-- Left multiplication by `a` is left adjoint to `under a`. -/
  under_iff (a b c : A) : a * b ≤ c ↔ b ≤ under a c
  /-- Right multiplication by `b` is left adjoint to division by `b`. -/
  over_iff (a b c : A) : a * b ≤ c ↔ a ≤ over c b

variable {A : Type v}

/-- An action lattice equips a residuated lattice with `k` selecting the least solution
of `1 ⊔ a * b ≤ b`, not just an arbitrary pre-fixed point. -/
def IsActionStar [Monoid A] [PartialOrder A] (k : A → A) : Prop :=
  ∀ a, IsLeast {b | 1 ≤ b ∧ a * b ≤ b} (k a)

/-- Star continuity requires only the indicated suprema to exist, not a complete lattice. -/
def StarContinuous [Monoid A] [PartialOrder A] (k : A → A) : Prop :=
  ∀ a, IsLUB (Set.range fun n : ℕ ↦ a ^ n) (k a)

/-- For the star-free language no star operation is required. -/
abbrev StarOp (A : Type v) : Bool → Type v
  | false => PUnit
  | true => A → A

variable [Monoid A] [Lattice A] [OrderBot A] [Residuation A]

/-- Interpretation of formulas in a residuated lattice, with star interpreted when present. -/
def Formula.eval (ρ : V → A) : {i : Bool} → Formula V i → StarOp A i → A
  | _, .var x, _ => ρ x
  | _, .zero, _ => ⊥
  | _, .one, _ => 1
  | _, .mul a b, k => a.eval ρ k * b.eval ρ k
  | _, .under a b, k => Residuation.under (a.eval ρ k) (b.eval ρ k)
  | _, .over b a, k => Residuation.over (b.eval ρ k) (a.eval ρ k)
  | _, .meet a b, k => a.eval ρ k ⊓ b.eval ρ k
  | _, .join a b, k => a.eval ρ k ⊔ b.eval ρ k
  | _, .star a, k => k (a.eval ρ k)

/-- Interpret an antecedent in order; the empty product is the monoid unit. -/
def contextValue {i : Bool} (ρ : V → A) (k : StarOp A i) (Γ : List (Formula V i)) : A :=
  (Γ.map (fun a ↦ a.eval ρ k)).prod

/-- The algebraic conditions on an interpretation of the star in each system. -/
def System.models : (s : System) → StarOp A s.hasStar → Prop
  | .malc, _ => True
  | .act, k => IsActionStar k
  | .omega, k => IsActionStar k ∧ StarContinuous k

/-- Algebraic validity: under every valuation and in every algebra of this system, the ordered
product of the antecedent lies below the value of the succedent. The universe of carriers is an
explicit universe parameter of this predicate. -/
def Valid (s : System) (Γ : List (Formula V s.hasStar)) (c : Formula V s.hasStar) : Prop :=
  ∀ (B : Type v) [Monoid B] [Lattice B] [OrderBot B] [Residuation B]
    (k : StarOp B s.hasStar), s.models k → ∀ ρ : V → B, contextValue ρ k Γ ≤ c.eval ρ k

section

omit [OrderBot A]

private theorem leftGC (a : A) : GaloisConnection (a * ·) (Residuation.under a) :=
  fun b c ↦ Residuation.under_iff a b c

private theorem rightGC (b : A) : GaloisConnection (· * b) (fun c ↦ Residuation.over c b) :=
  fun a c ↦ Residuation.over_iff a b c

private theorem prodMono {a b c d : A} (h : a ≤ b) (j : c ≤ d) : a * c ≤ b * d :=
  ((rightGC c).monotone_l h).trans ((leftGC b).monotone_l j)

/-- Removing the surrounding products by residuation turns a contextual inequality into an
upper bound on the formula in the hole. The order of the two residuals matters. -/
theorem context_le_iff (g x d c : A) : g * x * d ≤ c ↔ x ≤ Residuation.under g
    (Residuation.over c d) := (Residuation.over_iff ..).trans (Residuation.under_iff ..)

/-- In a residuated monoid bare star continuity implies the contextual supremum law. -/
theorem StarContinuous.contextual {k : A → A} (h : StarContinuous k) (g a d : A) :
    IsLUB (Set.range fun n : ℕ ↦ g * a ^ n * d) (g * k a * d) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact prodMono (prodMono le_rfl ((h a).1 ⟨n, rfl⟩)) le_rfl
  · intro c hc
    apply (context_le_iff ..).2 <| (h a).2 ?_
    rintro _ ⟨n, rfl⟩
    exact (context_le_iff ..).1 (hc ⟨n, rfl⟩)

end

/-- A standard Mathlib Kleene star has the least pre-fixed-point property of Definition 1. -/
theorem isActionStar_kstar {B : Type v} [KleeneAlgebra B] :
    IsActionStar (KStar.kstar : B → B) := fun _ ↦
  ⟨⟨one_le_kstar, mul_kstar_le_kstar⟩, fun _ h ↦ kstar_le_of_mul_le_right h.1 h.2⟩

private theorem context_nil {i : Bool} (ρ : V → A) (k : StarOp A i) : contextValue ρ k [] = 1 := rfl

private theorem context_cons {i : Bool} (ρ : V → A) (k : StarOp A i) (p : Formula V i) (Γ) :
    contextValue ρ k (p :: Γ) = p.eval ρ k * contextValue ρ k Γ := rfl

private theorem context_append {i : Bool} (ρ : V → A) (k : StarOp A i) (Γ Δ) :
    contextValue ρ k (Γ ++ Δ) = contextValue ρ k Γ * contextValue ρ k Δ := by
  simp [contextValue]

private theorem context_replicate {i : Bool} (ρ : V → A) (k : StarOp A i) (p : Formula V i) (n) :
    contextValue ρ k (List.replicate n p) = p.eval ρ k ^ n := by simp [contextValue]

private theorem finiteStar {ρ : V → A} {k : A → A} (hk : IsActionStar k)
    (blocks : List (List (Formula V true))) (a : Formula V true)
    (h : ∀ P ∈ blocks, contextValue (i := true) ρ k P ≤ a.eval ρ k) :
    contextValue (i := true) ρ k blocks.flatten ≤ k (a.eval ρ k) := by
  induction blocks with
  | nil => exact (hk _).1.1
  | cons P ps ih =>
    rw [List.flatten_cons, context_append]
    exact (prodMono (h P (by simp)) (ih (fun Q hQ ↦ h Q (by simp [hQ])))).trans (hk _).1.2

/-- Every derivation is sound. For the ω-rule, residuation carries the supremum of the powers
through the two surrounding contexts. No completeness or cut-admissibility claim is used. -/
theorem Derives.sound {Γ : List (Formula V s.hasStar)} {c} (d : Derives s Γ c) :
    Valid.{u, v} s Γ c := by
  intro B _ _ _ _
  induction d with
  | ax => intros; simp [contextValue]
  | zeroL =>
    intro k _ ρ
    simp only [context_append, context_cons, Formula.eval, ← mul_assoc]
    exact (context_le_iff ..).2 bot_le
  | oneR => intros; exact le_rfl
  | oneL _ ih => intros k hk ρ; simpa [context_append, context_cons, Formula.eval] using ih k hk ρ
  | mulL _ ih =>
    intros k hk ρ
    simpa [context_append, context_cons, Formula.eval, mul_assoc] using ih k hk ρ
  | mulR _ _ ih ij =>
    intros k hk ρ
    exact (context_append ..).le.trans (prodMono (ih k hk ρ) (ij k hk ρ))
  | @underL s Γ Δ P a b c _ _ ih ij =>
    intro k hk ρ
    have he := (Residuation.under_iff (a.eval ρ k) _ (b.eval ρ k)).2 le_rfl
    have h := (prodMono (ih k hk ρ) le_rfl).trans he
    simpa [context_append, context_cons, Formula.eval, mul_assoc] using
      (prodMono le_rfl (prodMono h (le_refl (contextValue ρ k Δ)))).trans
        (show contextValue ρ k Γ * (b.eval ρ k * contextValue ρ k Δ) ≤ c.eval ρ k from
          by simpa [context_append, context_cons] using ij k hk ρ)
  | underR _ ih => intro k hk ρ; exact (Residuation.under_iff ..).1 (ih k hk ρ)
  | @overL s Γ Δ P a b c _ _ ih ij =>
    intro k hk ρ
    have he := (Residuation.over_iff _ (a.eval ρ k) (b.eval ρ k)).2 le_rfl
    have h := (prodMono le_rfl (ih k hk ρ)).trans he
    simpa [context_append, context_cons, context_nil, Formula.eval, mul_assoc] using
      (prodMono le_rfl (prodMono h (le_refl (contextValue ρ k Δ)))).trans
        (show contextValue ρ k Γ * (b.eval ρ k * contextValue ρ k Δ) ≤ c.eval ρ k from
          by simpa [context_append, context_cons] using ij k hk ρ)
  | overR _ ih =>
    intro k hk ρ
    apply (Residuation.over_iff ..).1
    simpa [context_append, context_cons, context_nil] using ih k hk ρ
  | meetL₁ _ ih =>
    intro k hk ρ
    simp only [context_append, context_cons, Formula.eval] at *
    exact (prodMono le_rfl (prodMono inf_le_left le_rfl)).trans (ih k hk ρ)
  | meetL₂ _ ih =>
    intro k hk ρ
    simp only [context_append, context_cons, Formula.eval] at *
    exact (prodMono le_rfl (prodMono inf_le_right le_rfl)).trans (ih k hk ρ)
  | meetR _ _ ih ij => intro k hk ρ; exact le_inf (ih k hk ρ) (ij k hk ρ)
  | joinL _ _ ih ij =>
    intro k hk ρ
    have h := ih k hk ρ
    have j := ij k hk ρ
    simp only [context_append, context_cons, Formula.eval, ← mul_assoc, context_le_iff] at h j ⊢
    exact sup_le h j
  | joinR₁ _ ih => intro k hk ρ; exact (ih k hk ρ).trans le_sup_left
  | joinR₂ _ ih => intro k hk ρ; exact (ih k hk ρ).trans le_sup_right
  | cut _ _ ih ij =>
    intro k hk ρ
    have j := ij k hk ρ
    simp only [context_append, context_cons, ← mul_assoc, context_le_iff] at j ⊢
    exact (ih k hk ρ).trans j
  | starL _ _ ih ij =>
    intro k hk ρ
    simp only [context_cons, context_nil, mul_one, Formula.eval]
    apply (hk _).2
    exact ⟨ih k hk ρ, by simpa [context_cons, context_nil] using ij k hk ρ⟩
  | starR₀ => intro k hk ρ; exact (hk _).1.1
  | starR _ _ ih ij =>
    intro k hk ρ
    rw [context_append]
    exact (prodMono (ih k hk ρ) (ij k hk ρ)).trans (hk _).1.2
  | omegaL hall ih =>
    intro k hk ρ
    simp only [context_append, context_cons, ← mul_assoc, Formula.eval]
    apply (hk.2.contextual ..).2
    rintro _ ⟨n, rfl⟩
    simpa [context_append, context_replicate, mul_assoc] using ih n k hk ρ
  | omegaR _ ih => intro k hk ρ; exact finiteStar hk.1 _ _ (fun P hP ↦ ih P hP k hk ρ)

/-- The inequational theory of all action lattices is contained in that of the star-continuous
ones, simply by restriction of the model class. -/
theorem Valid.omega_of_act {Γ : List (Formula V true)} {a} (h : Valid.{u, v} .act Γ a) :
    Valid.{u, v} .omega Γ a := fun B _ _ _ _ k hk ↦ h B k hk.1

end MathlibExt.ActionLogic
