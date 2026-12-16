/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-order nilpotent minimum logic over NM-chains

The operations of nilpotent minimum are built from an order-reversing involution on a
bounded linear order. `Chain.residuation` is the defining adjunction; the monoid,
prelinearity, involution, and weak nilpotent minimum laws are verified below.

`Model.Eval` gives the truth value at an assignment when the needed quantifier bounds
exist. `Model.Safe` is existence at every assignment and formula, and
`Model.safe_of_completeLattice` shows that complete chains automatically give safe models.
`Tautology` and `MonadicTautology` describe validity over the chosen chain and signature.
No completeness, decidability, or comparison of the tautology sets of different chains is asserted.

## References

- [M. Bianchi, *First-order nilpotent minimum logics: first steps*
  (§§2.1–2.3, §3, §3.1.1)][bianchi2013first].
-/

@[expose] public section

namespace Cslib.Logic.FOL.NilpotentMinimum

universe u v w

/-- **NM-chain given by its strong negation.** A bounded linear order $A$, with bottom $0$ and
top $1$, together with a strong negation $n : A \to A$: an order-reversing map ($x \le y$ implies
$n(y) \le n(x)$) with $n(n(x)) = x$ for every $x \in A$. The chain's strong conjunction $\ast$
and residual implication $\Rightarrow$ are the nilpotent minimum operations defined from $n$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, p. 5)][bianchi2013first]. -/
structure Chain (A : Type u) [LinearOrder A] [BoundedOrder A] where
  /-- Strong negation. -/
  neg : A → A
  /-- Strong negation reverses the order. -/
  antitone_neg : Antitone neg
  /-- Double strong negation is the identity. -/
  neg_neg : Function.Involutive neg

/-- The standard NM-chain $[0,1]_{\mathrm{NM}}$: the real unit interval $[0,1]$ with its usual
order and the strong negation $n(x) = 1 - x$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, pp. 5–6)][bianchi2013first]. -/
noncomputable def standardChain : Chain unitInterval where
  neg := unitInterval.symm
  antitone_neg := unitInterval.strictAnti_symm.antitone
  neg_neg := unitInterval.symm_involutive

/-- A *subchain* of an NM-chain $A$ with strong negation $n$: a subset $S \subseteq A$ that
contains $0$ and $1$ and is closed under $n$.

Source: derived here (generalizing the subalgebras of $[0,1]_{\mathrm{NM}}$ in
[M. Bianchi, *First-order nilpotent minimum logics: first steps* (§2.2, p. 6; §3, Proposition 1,
p. 9)][bianchi2013first]). -/
structure Subchain {A : Type u} [LinearOrder A] [BoundedOrder A] (N : Chain A) where
  /-- Elements of the subchain. -/
  carrier : Set A
  /-- The bottom element belongs to the subchain. -/
  bot_mem : (⊥ : A) ∈ carrier
  /-- The top element belongs to the subchain. -/
  top_mem : (⊤ : A) ∈ carrier
  /-- The subchain is closed under strong negation. -/
  neg_mem {x : A} : x ∈ carrier → N.neg x ∈ carrier

namespace Subchain

variable {A : Type u} [LinearOrder A] [BoundedOrder A] {N : Chain A}

instance (S : Subchain N) : BoundedOrder S.carrier :=
  Subtype.boundedOrder S.bot_mem S.top_mem

/-- The NM-chain on a subchain $S$ of $A$: the set $S$ with the order, bottom and top of $A$, and
the restriction of $n$ to $S$ as its strong negation.

Source: derived here (generalizing the subalgebras of $[0,1]_{\mathrm{NM}}$ in
[M. Bianchi, *First-order nilpotent minimum logics: first steps* (§2.2, p. 6; §3, Proposition 1,
p. 9)][bianchi2013first]). -/
def induced (S : Subchain N) : Chain S.carrier where
  neg x := ⟨N.neg x.val, S.neg_mem x.property⟩
  antitone_neg := fun _ _ h ↦ N.antitone_neg h
  neg_neg x := Subtype.ext (N.neg_neg x.val)

end Subchain

/-- For $n \in \mathbb{N}$, the point $1/(n+1)$ of the unit interval $[0,1]$.

Source: derived here. -/
noncomputable def reciprocal (n : ℕ) : unitInterval := by
  have h : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := zero_lt_one.trans_le h
  exact ⟨1 / ((n : ℝ) + 1), div_nonneg zero_le_one hp.le, (div_le_one hp).mpr h⟩

@[simp] theorem reciprocal_zero : reciprocal 0 = ⊤ := by
  apply Subtype.ext
  change (1 : ℝ) / ((0 : ℕ) + 1) = 1
  norm_num

/-- The midpoint $1/2$ of the real unit interval $[0,1]$.

Source: derived here. -/
noncomputable def midpoint : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem standardChain_neg_midpoint : standardChain.neg midpoint = midpoint := by
  apply Subtype.ext
  change (1 : ℝ) - 1 / 2 = 1 / 2
  norm_num

/-- For a sequence $(f(n))_{n \in \mathbb{N}}$ in $[0,1]$, the set
$\{f(n) : n \in \mathbb{N}\} \cup \{1 - f(n) : n \in \mathbb{N}\}$.

Source: derived here. -/
noncomputable def reflectedRange (f : ℕ → unitInterval) : Set unitInterval :=
  Set.range f ∪ Set.range (fun n ↦ standardChain.neg (f n))

theorem neg_mem_reflectedRange (f : ℕ → unitInterval) {x : unitInterval}
    (h : x ∈ reflectedRange f) : standardChain.neg x ∈ reflectedRange f := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact Or.inr ⟨n, rfl⟩
  · exact Or.inl ⟨n, (standardChain.neg_neg _).symm⟩

/-- The subchain $NM_\infty = \{1/n : n \ge 1\} \cup \{1 - 1/n : n \ge 1\}$ of the standard
NM-chain.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, pp. 5–6)][bianchi2013first]. -/
noncomputable def nmInfinity : Subchain standardChain where
  carrier := reflectedRange reciprocal
  bot_mem := Or.inr ⟨0, by
    change standardChain.neg (reciprocal 0) = ⊥
    rw [reciprocal_zero]
    exact unitInterval.symm_one⟩
  top_mem := Or.inl ⟨0, reciprocal_zero⟩
  neg_mem := neg_mem_reflectedRange reciprocal

/-- The subchain $NM_\infty^- = NM_\infty \setminus \{1/2\}$ of the standard NM-chain.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, pp. 5–6)][bianchi2013first]. -/
noncomputable def nmInfinityMinus : Subchain standardChain where
  carrier := {x | x ∈ nmInfinity.carrier ∧ x ≠ midpoint}
  bot_mem := ⟨nmInfinity.bot_mem, by
    intro h
    have h' : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
    norm_num at h'⟩
  top_mem := ⟨nmInfinity.top_mem, by
    intro h
    have h' : (1 : ℝ) = 1 / 2 := congrArg Subtype.val h
    norm_num at h'⟩
  neg_mem := by
    intro x hx
    refine ⟨nmInfinity.neg_mem hx.1, ?_⟩
    intro h
    have he := congrArg standardChain.neg h
    rw [standardChain.neg_neg, standardChain_neg_midpoint] at he
    exact hx.2 he

/-- For $n \in \mathbb{N}$, the point $1/2 - 1/(2(n+1))$ of the unit interval $[0,1]$.

Source: derived here. -/
noncomputable def lowerApproach (n : ℕ) : unitInterval := by
  let r : ℝ := reciprocal n
  have h₀ : 0 ≤ r := (reciprocal n).property.1
  have h₁ : r ≤ 1 := (reciprocal n).property.2
  have h₂ : (0 : ℝ) < 2 := by norm_num
  refine ⟨1 / 2 - r / 2, sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ h₂.le), ?_⟩
  exact (sub_le_self _ (div_nonneg h₀ h₂.le)).trans (by norm_num)

@[simp] theorem lowerApproach_zero : lowerApproach 0 = ⊥ := by
  apply Subtype.ext
  change (1 : ℝ) / 2 - (reciprocal 0 : ℝ) / 2 = 0
  rw [reciprocal_zero]
  change (1 : ℝ) / 2 - 1 / 2 = 0
  exact sub_self _

-- For every n, 1 - (1/2 - 1/(2(n+1))) = 1/2 + 1/(2(n+1)).
theorem coe_neg_lowerApproach (n : ℕ) :
    (standardChain.neg (lowerApproach n) : ℝ) = 1 / 2 + 1 / (2 * ((n : ℝ) + 1)) := by
  change 1 - (1 / 2 - (1 / ((n : ℝ) + 1)) / 2) = _
  rw [div_div, mul_comm ((n : ℝ) + 1) 2]
  ring

/-- The subchain
$NM'_\infty = \{1/2 - 1/(2n) : n \ge 1\} \cup \{1/2 + 1/(2n) : n \ge 1\} \cup \{1/2\}$ of the
standard NM-chain.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, pp. 5–6)][bianchi2013first]. -/
noncomputable def nmInfinityPrime : Subchain standardChain where
  carrier := reflectedRange lowerApproach ∪ {midpoint}
  bot_mem := Or.inl (Or.inl ⟨0, lowerApproach_zero⟩)
  top_mem := Or.inl (Or.inr ⟨0, by
    change standardChain.neg (lowerApproach 0) = ⊤
    rw [lowerApproach_zero]
    exact unitInterval.symm_zero⟩)
  neg_mem := by
    rintro x (h | h)
    · exact Or.inl (neg_mem_reflectedRange _ h)
    · have he : x = midpoint := h
      subst x
      exact Or.inr standardChain_neg_midpoint

namespace Chain

variable {A : Type u} [LinearOrder A] [BoundedOrder A] (N : Chain A)

/-- **Strong conjunction of an NM-chain.** For $x, y \in A$, $x \ast y = 0$ if $x \le n(y)$, and
$x \ast y = \min(x, y)$ otherwise.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, p. 5)][bianchi2013first]. -/
def tensor (x y : A) : A :=
  if x ≤ N.neg y then ⊥ else min x y

/-- **Residual implication of an NM-chain.** For $x, y \in A$, $x \Rightarrow y = 1$ if $x \le y$,
and $x \Rightarrow y = \max(n(x), y)$ otherwise.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.2, p. 5)][bianchi2013first]. -/
def impl (x y : A) : A :=
  if x ≤ y then ⊤ else max (N.neg x) y

/-- In an NM-chain, for all $x, y$: $x \le n(y)$ if and only if $y \le n(x)$. -/
theorem le_neg_iff (x y : A) : x ≤ N.neg y ↔ y ≤ N.neg x := by
  constructor <;> intro h
  · simpa only [N.neg_neg y] using N.antitone_neg h
  · simpa only [N.neg_neg x] using N.antitone_neg h

@[simp] theorem neg_bot : N.neg ⊥ = ⊤ := by
  apply top_unique
  simpa only [N.neg_neg ⊤] using N.antitone_neg (bot_le : ⊥ ≤ N.neg ⊤)

@[simp] theorem neg_top : N.neg ⊤ = ⊥ := by
  rw [← N.neg_bot, N.neg_neg]

@[simp] theorem bot_tensor (x : A) : N.tensor ⊥ x = ⊥ := by simp [tensor]

@[simp] theorem tensor_bot (x : A) : N.tensor x ⊥ = ⊥ := by simp [tensor]

private theorem tensor_of_le {x y : A} (h : x ≤ N.neg y) : N.tensor x y = ⊥ := by
  simp [tensor, h]

private theorem tensor_of_not_le {x y : A} (h : ¬ x ≤ N.neg y) : N.tensor x y = min x y := by
  simp [tensor, h]

theorem tensor_comm (x y : A) : N.tensor x y = N.tensor y x := by
  by_cases h : x ≤ N.neg y
  · rw [N.tensor_of_le h, N.tensor_of_le ((N.le_neg_iff x y).mp h)]
  · rw [N.tensor_of_not_le h, N.tensor_of_not_le (fun hh ↦ h ((N.le_neg_iff x y).mpr hh)), min_comm]

@[simp] theorem tensor_top (x : A) : N.tensor x ⊤ = x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · have h : ¬ x ≤ (⊥ : A) := fun hh ↦ hx (le_bot_iff.mp hh)
    simp [tensor, h]

@[simp] theorem top_tensor (x : A) : N.tensor ⊤ x = x := by
  rw [N.tensor_comm, N.tensor_top]

private theorem neg_min (x y : A) : N.neg (min x y) = max (N.neg x) (N.neg y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (N.antitone_neg h)]
  · rw [min_eq_right h, max_eq_right (N.antitone_neg h)]

/-- In an NM-chain, strong conjunction is associative: $(x \ast y) \ast z = x \ast (y \ast z)$
for all $x, y, z$. -/
theorem tensor_assoc (x y z : A) : N.tensor (N.tensor x y) z = N.tensor x (N.tensor y z) := by
  by_cases hxy : x ≤ N.neg y
  · rw [N.tensor_of_le hxy, N.bot_tensor]
    by_cases hyz : y ≤ N.neg z
    · rw [N.tensor_of_le hyz, N.tensor_bot]
    · rw [N.tensor_of_not_le hyz, N.tensor_of_le (hxy.trans (N.antitone_neg (min_le_left y z)))]
  · rw [N.tensor_of_not_le hxy]
    by_cases hyz : y ≤ N.neg z
    · rw [N.tensor_of_le hyz, N.tensor_bot, N.tensor_of_le ((min_le_right x y).trans hyz)]
    · rw [N.tensor_of_not_le hyz]
      by_cases hxz : x ≤ N.neg z
      · rw [N.tensor_of_le ((min_le_left x y).trans hxz),
          N.tensor_of_le (hxz.trans (N.antitone_neg (min_le_right y z)))]
      · have h₁ : ¬ min x y ≤ N.neg z := not_le_of_gt (lt_min (lt_of_not_ge hxz) (lt_of_not_ge hyz))
        have h₂ : ¬ x ≤ N.neg (min y z) := by
          rw [N.neg_min]
          exact not_le_of_gt (max_lt (lt_of_not_ge hxy) (lt_of_not_ge hxz))
        rw [N.tensor_of_not_le h₁, N.tensor_of_not_le h₂, min_assoc]

/-- In an NM-chain, strong conjunction and implication form a residuated pair: for all
$x, y, z$, $z \ast x \le y$ if and only if $z \le (x \Rightarrow y)$. -/
theorem residuation (z x y : A) : N.tensor z x ≤ y ↔ z ≤ N.impl x y := by
  by_cases h : x ≤ y
  · refine iff_of_true ?_ (by simp [impl, h])
    by_cases hz : z ≤ N.neg x
    · rw [N.tensor_of_le hz]
      exact bot_le
    · rw [N.tensor_of_not_le hz]
      exact (min_le_right z x).trans h
  · have hi : N.impl x y = max (N.neg x) y := by simp [impl, h]
    rw [hi]
    by_cases hz : z ≤ N.neg x
    · rw [N.tensor_of_le hz]
      exact iff_of_true bot_le (hz.trans (le_max_left _ _))
    · rw [N.tensor_of_not_le hz]
      constructor
      · intro hm
        exact ((min_le_iff.mp hm).resolve_right h).trans (le_max_right _ _)
      · intro hm
        exact (min_le_left z x).trans ((le_max_iff.mp hm).resolve_left hz)

@[simp] theorem impl_self (x : A) : N.impl x x = ⊤ := by simp [impl]

@[simp] theorem impl_bot (x : A) : N.impl x ⊥ = N.neg x := by
  by_cases h : x = ⊥
  · simp [h]
  · simp [impl, show ¬ x ≤ (⊥ : A) from fun hx ↦ h (le_bot_iff.mp hx)]

/-- **Prelinearity.** In an NM-chain, $\max(x \Rightarrow y,\ y \Rightarrow x) = 1$ for all
$x, y$. -/
theorem prelinear (x y : A) : max (N.impl x y) (N.impl y x) = ⊤ := by
  rcases le_total x y with h | h
  · simp [impl, h]
  · simp [impl, h]

/-- **Weak nilpotent minimum law.** In an NM-chain,
$\max\bigl(n(x \ast y),\ \min(x, y) \Rightarrow (x \ast y)\bigr) = 1$ for all $x, y$. -/
theorem weak_nilpotent (x y : A) :
    max (N.neg (N.tensor x y)) (N.impl (min x y) (N.tensor x y)) = ⊤ := by
  by_cases h : x ≤ N.neg y <;> simp [tensor, h]

/-- If the negation has a fixed point, it is unique. -/
theorem neg_fixed_unique {x y : A} (hx : N.neg x = x) (hy : N.neg y = y) : x = y := by
  have h (a b : A) (ha : N.neg a = a) (hb : N.neg b = b) (hab : a ≤ b) : b ≤ a := by
    simpa only [ha, hb] using N.antitone_neg hab
  rcases le_total x y with hxy | hyx
  · exact le_antisymm hxy (h x y hx hy hxy)
  · exact le_antisymm (h y x hy hx hyx) hyx

end Chain

namespace Subchain

variable {A : Type u} [LinearOrder A] [BoundedOrder A] {N : Chain A}

/-- Strong negation on a subchain restricts strong negation on the ambient chain. -/
@[simp] theorem coe_induced_neg (S : Subchain N) (x : S.carrier) :
    ((S.induced.neg x : S.carrier) : A) = N.neg x.val := rfl

/-- Strong conjunction on a subchain restricts strong conjunction on the ambient chain. -/
@[simp] theorem coe_induced_tensor (S : Subchain N) (x y : S.carrier) :
    ((S.induced.tensor x y : S.carrier) : A) = N.tensor x.val y.val := by
  by_cases h : x.val ≤ N.neg y.val
  · have h' : x ≤ S.induced.neg y := h
    simp [Chain.tensor, h, h']
    rfl
  · have h' : ¬ x ≤ S.induced.neg y := h
    simp [Chain.tensor, h, h']
    rfl

/-- Residual implication on a subchain restricts implication on the ambient chain. -/
@[simp] theorem coe_induced_impl (S : Subchain N) (x y : S.carrier) :
    ((S.induced.impl x y : S.carrier) : A) = N.impl x.val y.val := by
  by_cases h : x.val ≤ y.val
  · have h' : x ≤ y := h
    simp [Chain.impl, h, h']
    rfl
  · have h' : ¬ x ≤ y := h
    simp [Chain.impl, h, h']
    rfl

/-- A subchain is closed under strong conjunction. -/
theorem tensor_mem (S : Subchain N) {x y : A} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    N.tensor x y ∈ S.carrier := by
  rw [← S.coe_induced_tensor ⟨x, hx⟩ ⟨y, hy⟩]
  exact (S.induced.tensor ⟨x, hx⟩ ⟨y, hy⟩).property

/-- A subchain is closed under residual implication. -/
theorem impl_mem (S : Subchain N) {x y : A} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    N.impl x y ∈ S.carrier := by
  rw [← S.coe_induced_impl ⟨x, hx⟩ ⟨y, hy⟩]
  exact (S.induced.impl ⟨x, hx⟩ ⟨y, hy⟩).property

end Subchain

/-- A countable signature of constants and arity-indexed predicate symbols. Predicates of
arity zero are allowed. No positive-arity function symbols or logical equality are added.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 7)][bianchi2013first]. -/
structure Signature where
  /-- Constant symbols. -/
  Constants : Type u
  /-- Predicate symbols of each arity. -/
  Predicates : ℕ → Type v
  /-- Countability of the full signature. -/
  countable : Countable (Constants ⊕ (Σ n, Predicates n))

/-- The terms are variables (numbered by naturals) and constants.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 7)][bianchi2013first]. -/
inductive Term (L : Signature.{u, v}) : Type u
  | var (name : ℕ)
  | const (symbol : L.Constants)

/-- First-order formulas with the primitive NM connectives. The number in a quantifier
names the bound variable; a nested quantifier may bind the same name again.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps* (§2.1, p. 3; §2.3,
p. 7)][bianchi2013first]. -/
inductive Formula (L : Signature.{u, v}) : Type (max u v)
  | atom {n : ℕ} (symbol : L.Predicates n) (args : Fin n → Term L)
  | bot
  | tensor (left right : Formula L)
  | meet (left right : Formula L)
  | impl (antecedent consequent : Formula L)
  | all (name : ℕ) (body : Formula L)
  | ex (name : ℕ) (body : Formula L)

namespace Formula

variable {L : Signature.{u, v}}

/-- Strong negation as implication into bottom: $\neg \varphi := \varphi \to \bot$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.1, p. 3)][bianchi2013first]. -/
def neg (φ : Formula L) : Formula L := .impl φ .bot

/-- The formula $\top := \bot \to \bot$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.1, p. 3)][bianchi2013first]. -/
def top : Formula L := .impl .bot .bot

/-- Monadic formulas use only unary predicates and no constant terms. Unused symbols in
the ambient signature do not affect membership in this fragment.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§3.1.1, p. 20)][bianchi2013first]. -/
def IsMonadic : Formula L → Prop
  | .atom (n := n) _ ts => n = 1 ∧ ∀ i, ∃ x, ts i = .var x
  | .bot => True
  | .tensor φ ψ | .meet φ ψ | .impl φ ψ => IsMonadic φ ∧ IsMonadic ψ
  | .all _ φ | .ex _ φ => IsMonadic φ

end Formula

/-- **$A$-model.** For a signature $L$ and a set $A$ of truth values: a nonempty domain $M$, an
element $m_c \in M$ for each constant symbol $c$, and for each $n$-ary predicate symbol $P$ a map
$r_P : M^n \to A$ (for $n = 0$, a single truth value).

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 8)][bianchi2013first]. -/
structure Model (L : Signature.{u, v}) (A : Type*) (M : Type w) where
  /-- The domain is nonempty. -/
  nonempty : Nonempty M
  /-- The interpretation of constants. -/
  constant : L.Constants → M
  /-- The truth value of an instance of a predicate. -/
  predicate {n : ℕ} : L.Predicates n → (Fin n → M) → A

namespace Model

variable {L : Signature.{u, v}} {A : Type*} {M : Type w} (𝓜 : Model L A M)
variable [LinearOrder A] [BoundedOrder A] (N : Chain A)

/-- Interpret a variable using the assignment, or a constant using the model.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 8)][bianchi2013first]. -/
def evalTerm (s : ℕ → M) : Term L → M
  | .var x => s x
  | .const c => 𝓜.constant c

/-- **Truth value of a formula at an assignment.** For an $A$-model over an NM-chain $A$, a
formula $\varphi$, an assignment $s$ of domain elements to the variables and $a \in A$, the
relation '$\varphi$ has value $a$ at $s$' is defined by recursion on $\varphi$: an atom
$P(t_1, \dots, t_n)$ has the value of $r_P$ at the interpretations of $t_1, \dots, t_n$; $\bot$
has value $0$; if $\varphi$ and $\psi$ have values $b$ and $c$, then $\varphi \,\&\, \psi$,
$\varphi \wedge \psi$ and $\varphi \to \psi$ have values $b \ast c$, $\min(b, c)$ and
$b \Rightarrow c$; $(\forall x)\varphi$ (resp. $(\exists x)\varphi$) has value $a$ when $\varphi$
has a value at every assignment that differs from $s$ at most at $x$ and $a$ is the greatest lower
bound (resp. least upper bound) of these values in $A$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 8)][bianchi2013first]. -/
def Eval : Formula L → (ℕ → M) → A → Prop
  | .atom p ts, s, a => a = 𝓜.predicate p (fun i ↦ 𝓜.evalTerm s (ts i))
  | .bot, _, a => a = ⊥
  | .tensor φ ψ, s, a => ∃ b c, Eval φ s b ∧ Eval ψ s c ∧ a = N.tensor b c
  | .meet φ ψ, s, a => ∃ b c, Eval φ s b ∧ Eval ψ s c ∧ a = min b c
  | .impl φ ψ, s, a => ∃ b c, Eval φ s b ∧ Eval ψ s c ∧ a = N.impl b c
  | .all x φ, s, a => ∃ f : M → A, (∀ m, Eval φ (Function.update s x m) (f m)) ∧
      IsGLB (Set.range f) a
  | .ex x φ, s, a => ∃ f : M → A, (∀ m, Eval φ (Function.update s x m) (f m)) ∧
      IsLUB (Set.range f) a

/-- Whenever two assignments of a truth value to a formula exist at the same variable
assignment, their values are equal. -/
theorem eval_unique (φ : Formula L) (s : ℕ → M) {a b : A}
    (ha : 𝓜.Eval N φ s a) (hb : 𝓜.Eval N φ s b) : a = b := by
  induction φ generalizing s a b with
  | atom | bot => exact ha.trans hb.symm
  | tensor φ ψ ihφ ihψ | meet φ ψ ihφ ihψ | impl φ ψ ihφ ihψ =>
      obtain ⟨x, y, hx, hy, rfl⟩ := ha
      obtain ⟨x', y', hx', hy', rfl⟩ := hb
      rw [ihφ s hx hx', ihψ s hy hy']
  | all x φ ih =>
      obtain ⟨f, hf, ha⟩ := ha
      obtain ⟨g, hg, hb⟩ := hb
      have he : f = g := funext fun m ↦ ih _ (hf m) (hg m)
      subst g
      exact ha.unique hb
  | ex x φ ih =>
      obtain ⟨f, hf, ha⟩ := ha
      obtain ⟨g, hg, hb⟩ := hb
      have he : f = g := funext fun m ↦ ih _ (hf m) (hg m)
      subst g
      exact ha.unique hb

/-- A model is safe when all formulas have values at all assignments.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 8)][bianchi2013first]. -/
def Safe : Prop := ∀ (φ : Formula L) (s : ℕ → M), ∃ a, 𝓜.Eval N φ s a

/-- Sufficient local rules for safety: every domain-indexed family has an infimum and a
supremum in the truth-value chain. No global completeness is postulated here. -/
theorem safe_of_bounds
    (glb : ∀ f : M → A, ∃ a, IsGLB (Set.range f) a)
    (lub : ∀ f : M → A, ∃ a, IsLUB (Set.range f) a) : 𝓜.Safe N := by
  intro φ
  induction φ with
  | atom p ts => exact fun s ↦ ⟨𝓜.predicate p (fun i ↦ 𝓜.evalTerm s (ts i)), rfl⟩
  | bot => exact fun _ ↦ ⟨⊥, rfl⟩
  | tensor φ ψ ihφ ihψ | meet φ ψ ihφ ihψ | impl φ ψ ihφ ihψ =>
      intro s
      obtain ⟨b, hb⟩ := ihφ s
      obtain ⟨c, hc⟩ := ihψ s
      exact ⟨_, b, c, hb, hc, rfl⟩
  | all x φ ih =>
      intro s
      choose f hf using fun m ↦ ih (Function.update s x m)
      obtain ⟨a, ha⟩ := glb f
      exact ⟨a, f, hf, ha⟩
  | ex x φ ih =>
      intro s
      choose f hf using fun m ↦ ih (Function.update s x m)
      obtain ⟨a, ha⟩ := lub f
      exact ⟨a, f, hf, ha⟩

/-- A complete linear order on the truth values makes every model safe. The infima and
suprema use the same order as the truth-value chain. -/
theorem safe_of_completeLattice {B : Type*} [CompleteLinearOrder B]
    (𝓜 : Model L B M) (N : Chain B) : 𝓜.Safe N :=
  𝓜.safe_of_bounds N (fun f ↦ ⟨⨅ m, f m, isGLB_iInf⟩) (fun f ↦ ⟨⨆ m, f m, isLUB_iSup⟩)

/-- The whole-model value of a formula is the greatest lower bound of its values at all
assignments. This requires a value at every assignment, as well as the bound itself.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§2.3, p. 8)][bianchi2013first]. -/
def Value (φ : Formula L) (a : A) : Prop :=
  (∀ s, ∃ b, 𝓜.Eval N φ s b) ∧ IsGLB {b | ∃ s, 𝓜.Eval N φ s b} a

/-- A formula undefined at even one assignment has no whole-model value. -/
theorem not_value_of_undefined (φ : Formula L) (s : ℕ → M)
    (h : ¬ ∃ b, 𝓜.Eval N φ s b) (a : A) : ¬ 𝓜.Value N φ a :=
  fun hv ↦ h (hv.1 s)

/-- In a safe model, value top is equivalent to pointwise truth at every assignment. -/
theorem value_top_iff (h : 𝓜.Safe N) (φ : Formula L) :
    𝓜.Value N φ ⊤ ↔ ∀ s, 𝓜.Eval N φ s ⊤ := by
  constructor
  · intro hv s
    obtain ⟨b, hb⟩ := h φ s
    have he : b = ⊤ := top_unique (hv.2.1 ⟨s, hb⟩)
    simpa only [he] using hb
  · intro hv
    refine ⟨fun s ↦ ⟨⊤, hv s⟩, ?_, fun _ _ ↦ le_top⟩
    rintro b ⟨s, hb⟩
    exact (𝓜.eval_unique N φ s hb (hv s)).ge

end Model

/-- A formula $\varphi$ is a first-order tautology of the NM-chain $A$ if its whole-model value is
$1$ in every safe $A$-model of the fixed signature whose domain is a type in this declaration's
universe $w$.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps* (§2.3, p. 9; §3,
p. 9)][bianchi2013first]. -/
def Tautology {L : Signature.{u, v}} {A : Type*} [LinearOrder A] [BoundedOrder A]
    (N : Chain A) (φ : Formula L) : Prop :=
  ∀ {M : Type w} (𝓜 : Model L A M), 𝓜.Safe N → 𝓜.Value N φ ⊤

/-- The restriction of the chain's first-order tautologies to the monadic fragment.

Source: [M. Bianchi, *First-order nilpotent minimum logics: first steps*
(§3.1.1, p. 20)][bianchi2013first]. -/
def MonadicTautology {L : Signature.{u, v}} {A : Type*} [LinearOrder A] [BoundedOrder A]
    (N : Chain A) (φ : Formula L) : Prop :=
  φ.IsMonadic ∧ Tautology.{u, v, w} N φ

end Cslib.Logic.FOL.NilpotentMinimum
