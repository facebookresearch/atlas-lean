/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic

/-!
# Regular expressions with binding on data words

The input is a finite word of letter–datum pairs. A binding consumes one letter and saves its
*datum* for the body of the binding. The same outside valuation is used on both sides of a
concatenation and on every factor of a star. Thus a binding in one factor does not change the
valuation of its siblings. Natural-number names allow each finite expression its own finite
variable alphabet, without imposing a common bound on the number of names across expressions.

M. Praveen and B. Srivathsan, *Nesting Depth of Operators in Graph Database Queries:
Expressiveness vs. Evaluation Complexity*, ICALP 2016, doi:10.4230/LIPIcs.ICALP.2016.117.
Numbering of <https://arxiv.org/abs/1603.00658v2>: Definitions 2.1–2.3 (pp. 2–3),
§3 grammar and Definition 3.1 (p. 4). Their data domain is countably infinite and the letter
alphabet finite; the definitions themselves do not require these cardinality hypotheses.
-/

@[expose] public section

namespace Cslib.Databases.REWB

open scoped Computability

variable {α D V : Type*}

/-- Boolean conditions on the current datum and the values of named variables:
$c ::= x^{=} \mid x^{\neq} \mid \neg c \mid c \wedge c \mid c \vee c$ for names $x \in \mathbb{N}$,
as the constructors `equal`, `unequal`, `neg`, `conj` and `disj`. -/
inductive Condition where
  | equal (x : ℕ)
  | unequal (x : ℕ)
  | neg (c : Condition)
  | conj (c d : Condition)
  | disj (c d : Condition)

/-- Variables read by a test, for a name $x$ and tests $c$, $d$:
$\mathrm{vars}(x^{=}) = \mathrm{vars}(x^{\neq}) = \{x\}$, $\mathrm{vars}(\neg c) = \mathrm{vars}(c)$
and $\mathrm{vars}(c \wedge d) = \mathrm{vars}(c \vee d) = \mathrm{vars}(c) \cup
\mathrm{vars}(d)$. -/
def Condition.vars : Condition → Finset ℕ
  | .equal x | .unequal x => {x}
  | .neg c => c.vars
  | .conj c d | .disj c d => c.vars ∪ d.vars

/-- Satisfaction $d, \nu \models c$ of a test by the current datum $d$ under a partial valuation
$\nu$: for a name $x$, $x^{=}$ holds when $\nu(x)$ is defined and equals $d$, $x^{\neq}$ holds
otherwise, and $\neg$, $\wedge$ and $\vee$ are read classically. It is used with all test variables
defined; for a variable $x$ that $\nu$ leaves undefined, $x^{=}$ is false and $x^{\neq}$ is true. -/
def Condition.Holds (ν : ℕ → Option D) (d : D) : Condition → Prop
  | .equal x => ν x = some d
  | .unequal x => ν x ≠ some d
  | .neg c => ¬ c.Holds ν d
  | .conj c e => c.Holds ν d ∧ e.Holds ν d
  | .disj c e => c.Holds ν d ∨ e.Holds ν d

/-- Regular expressions with binding (Definition 2.1):
$r ::= \varepsilon \mid a \mid a[c] \mid r+r \mid r\cdot r \mid r^* \mid a{\downarrow_x}(r)$ for
letters $a$, conditions $c$ and names $x$, as the constructors `epsilon`, `letter`, `guard`, `alt`,
`seq`, `star` and `bind`. A guard $a[c]$ inspects the datum of one letter; $a{\downarrow_x}(r)$
consumes a letter $a$ and binds its datum to $x$ only inside $r$. -/
inductive Expr (α : Type*) where
  | epsilon
  | letter (a : α)
  | guard (a : α) (c : Condition)
  | alt (r s : Expr α)
  | seq (r s : Expr α)
  | star (r : Expr α)
  | bind (a : α) (x : ℕ) (r : Expr α)

/-- The names on which the initial valuation must be defined, for letters $a$, conditions $c$, names
$x$ and expressions $r$, $s$: $\mathrm{fv}(\varepsilon) = \mathrm{fv}(a) = \emptyset$,
$\mathrm{fv}(a[c]) = \mathrm{vars}(c)$,
$\mathrm{fv}(r+s) = \mathrm{fv}(r \cdot s) = \mathrm{fv}(r) \cup \mathrm{fv}(s)$,
$\mathrm{fv}(r^*) = \mathrm{fv}(r)$ and
$\mathrm{fv}(a{\downarrow_x}(r)) = \mathrm{fv}(r) \setminus \{x\}$. -/
def Expr.freeVars : Expr α → Finset ℕ
  | .epsilon | .letter _ => ∅
  | .guard _ c => c.vars
  | .alt r s | .seq r s => r.freeVars ∪ s.freeVars
  | .star r => r.freeVars
  | .bind _ x r => r.freeVars.erase x

/-- A partial valuation is compatible when it defines every free name. -/
def Expr.Compatible (r : Expr α) (ν : ℕ → Option D) : Prop :=
  ∀ x ∈ r.freeVars, ∃ d, ν x = some d

/-- Valuation-relative denotation $L(r, \nu)$ of an expression $r$ under a partial valuation $\nu$,
from Definition 2.2, for an expression $s$, letters $a$, conditions $c$, names $x$ and data values
$d$ in the data domain $D$: $L(\varepsilon, \nu) = \{\varepsilon\}$,
$L(a, \nu) = \{(a, d) \mid d \in D\}$, $L(a[c], \nu) = \{(a, d) \mid d, \nu \models c\}$,
$L(r+s, \nu) = L(r, \nu) \cup L(s, \nu)$, $L(r \cdot s, \nu) = L(r, \nu) \cdot L(s, \nu)$,
$L(r^*, \nu) = L(r, \nu)^*$ and
$L(a{\downarrow_x}(r), \nu) = \bigcup_{d \in D} \{(a, d)\} \cdot L(r, \nu[x \mapsto d])$. The
equations are totalized to all valuations; the language of an expression uses only compatible
ones. -/
def Expr.denote : Expr α → (ℕ → Option D) → Language (α × D)
  | .epsilon, _ => 1
  | .letter a, _ => {w | ∃ d, w = [(a, d)]}
  | .guard a c, ν => {w | ∃ d, w = [(a, d)] ∧ c.Holds ν d}
  | .alt r s, ν => r.denote ν + s.denote ν
  | .seq r s, ν => r.denote ν * s.denote ν
  | .star r, ν => (r.denote ν)∗
  | .bind a x r, ν => {w | ∃ d v, w = (a, d) :: v ∧ v ∈ r.denote (Function.update ν x (some d))}

/-- The data language of an open expression is the union over *one* compatible initial
valuation for the entire input word, not independent choices per subexpression. -/
def Expr.language (D : Type*) (r : Expr α) : Language (α × D) :=
  {w | ∃ ν, r.Compatible ν ∧ w ∈ r.denote ν}

private theorem holds_congr (c : Condition) (ν μ : ℕ → Option D) (d : D)
    (h : ∀ x ∈ c.vars, ν x = μ x) : c.Holds ν d ↔ c.Holds μ d := by
  induction c with
  | equal x => simp [Condition.Holds, h x (by simp [Condition.vars])]
  | unequal x => simp [Condition.Holds, h x (by simp [Condition.vars])]
  | neg c ih => exact not_congr (ih h)
  | conj c e hc he =>
    exact and_congr (hc fun x hx => h x (Finset.mem_union_left _ hx))
      (he fun x hx => h x (Finset.mem_union_right _ hx))
  | disj c e hc he =>
    exact or_congr (hc fun x hx => h x (Finset.mem_union_left _ hx))
      (he fun x hx => h x (Finset.mem_union_right _ hx))

/-- Only free variables can affect the denotation. In particular, locally bound occurrences
cannot observe the previous value of the variable they shadow. -/
theorem Expr.denote_congr (r : Expr α) (ν μ : ℕ → Option D)
    (h : ∀ x ∈ r.freeVars, ν x = μ x) : r.denote ν = r.denote μ := by
  induction r generalizing ν μ with
  | epsilon | letter => rfl
  | guard a c =>
    ext w
    exact exists_congr fun d => and_congr_right' (holds_congr c ν μ d h)
  | alt r s hr hs =>
    exact congrArg₂ (· + ·) (hr _ _ fun x hx => h x (Finset.mem_union_left _ hx))
      (hs _ _ fun x hx => h x (Finset.mem_union_right _ hx))
  | seq r s hr hs =>
    exact congrArg₂ (· * ·) (hr _ _ fun x hx => h x (Finset.mem_union_left _ hx))
      (hs _ _ fun x hx => h x (Finset.mem_union_right _ hx))
  | star r hr => exact congrArg (fun l : Language (α × D) => l∗) (hr _ _ h)
  | bind a x r hr =>
    ext w
    apply exists_congr
    intro d
    apply exists_congr
    intro v
    apply and_congr_right'
    rw [hr (Function.update ν x (some d)) (Function.update μ x (some d)) (by
      intro y hy
      by_cases heq : y = x
      · simp [heq]
      · simpa [Function.update_of_ne heq] using h y (Finset.mem_erase.mpr ⟨heq, hy⟩))]

/-- For a closed expression the choice of initial valuation in Definition 2.2 is immaterial. -/
theorem Expr.language_of_closed (r : Expr α) (hc : r.freeVars = ∅) (ν : ℕ → Option D) :
    r.language D = r.denote ν := by
  ext w
  constructor
  · rintro ⟨μ, _, hμ⟩
    rwa [r.denote_congr μ ν (by simp [hc])] at hμ
  · intro hw
    exact ⟨ν, by simp [Compatible, hc], hw⟩

/-- With a single fixed valuation, a repeated guarded letter reads exactly the words all
of whose positions pass that guard. The valuation is not chosen afresh for each factor. -/
theorem Expr.mem_star_guard {ν : ℕ → Option D} {a : α} {c : Condition} {w : List (α × D)} :
    w ∈ (star (guard a c)).denote ν ↔ ∀ p ∈ w, p.1 = a ∧ c.Holds ν p.2 := by
  constructor
  · intro hw p hp
    obtain ⟨chunks, rfl, hc⟩ := Language.mem_kstar.mp hw
    obtain ⟨chunk, hchunk, hmem⟩ := List.mem_flatten.mp hp
    obtain ⟨d, rfl, hd⟩ := hc chunk hchunk
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨rfl, hd⟩
  · intro h
    apply Language.mem_kstar.mpr
    have flatten_singletons (v : List (α × D)) : (v.map (fun p => [p])).flatten = v := by
      induction v with
      | nil => rfl
      | cons p _ ih => exact congrArg (List.cons p) ih
    refine ⟨w.map (fun p => [p]), (flatten_singletons w).symm, ?_⟩
    intro chunk hc
    obtain ⟨⟨b, d⟩, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨rfl, hd⟩ := h _ hm
    exact ⟨d, rfl, hd⟩

/-- A walk in a data graph whose edge labels, in order, form the given data word. -/
inductive LabeledPath (edge : V → α × D → V → Prop) : V → List (α × D) → V → Prop where
  | nil (u : V) : LabeledPath edge u [] u
  | cons {u v z l w} : edge u l v → LabeledPath edge v w z → LabeledPath edge u (l :: w) z

/-- Evaluation of a data-path query (Definition 2.3): existence of a path spelling a word
in the expression's language. In a database the vertex set is finite. -/
def Expr.query (r : Expr α) (edge : V → α × D → V → Prop) (u v : V) : Prop :=
  ∃ w ∈ r.language D, LabeledPath edge u w v

/-- Names for the two rows of the source grammar. `f i` is Fᵢ; `e k` is Eₖ₊₁,
so there is no spurious E₀. -/
inductive Tier where
  | f (i : ℕ)
  | e (k : ℕ)

/-- The alternating grammar of §3. At F₀ there are no binders. Eₖ₊₁ closes Fₖ under
union, concatenation and binding; Fₖ₊₁ closes Eₖ₊₁ under union, concatenation and star. -/
inductive InLevel : Tier → Expr α → Prop where
  | epsilon : InLevel (.f 0) .epsilon
  | letter (a : α) : InLevel (.f 0) (.letter a)
  | guard (a : α) (c : Condition) : InLevel (.f 0) (.guard a c)
  | alt {t r s} : InLevel t r → InLevel t s → InLevel t (.alt r s)
  | seq {t r s} : InLevel t r → InLevel t s → InLevel t (.seq r s)
  | star {i r} : InLevel (.f i) r → InLevel (.f i) (.star r)
  | bind {k r} (a : α) (x : ℕ) : InLevel (.e k) r → InLevel (.e k) (.bind a x r)
  | ofF {k r} : InLevel (.f k) r → InLevel (.e k) r
  | ofE {k r} : InLevel (.e k) r → InLevel (.f (k + 1)) r

/-- The F-levels include all lower F-levels. -/
theorem InLevel.mono_f {r : Expr α} {i j : ℕ} (h : InLevel (.f i) r) (hij : i ≤ j) :
    InLevel (.f j) r := by
  induction hij with
  | refl => exact h
  | step _ ih => exact .ofE (.ofF ih)

/-- Every REWB belongs to a finite level of the grammar. -/
theorem Expr.exists_level (r : Expr α) : ∃ i, InLevel (.f i) r := by
  induction r with
  | epsilon => exact ⟨0, .epsilon⟩
  | letter a => exact ⟨0, .letter a⟩
  | guard a c => exact ⟨0, .guard a c⟩
  | alt r s hr hs =>
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    exact ⟨max i j, .alt (hi.mono_f (Nat.le_max_left ..)) (hj.mono_f (Nat.le_max_right ..))⟩
  | seq r s hr hs =>
    obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    exact ⟨max i j, .seq (hi.mono_f (Nat.le_max_left ..)) (hj.mono_f (Nat.le_max_right ..))⟩
  | star r hr => obtain ⟨i, hi⟩ := hr; exact ⟨i, .star hi⟩
  | bind a x r hr => obtain ⟨i, hi⟩ := hr; exact ⟨i + 1, .ofE (.bind a x (.ofF hi))⟩

/-- Definition 3.1, with zero-based letters and names: for letter sequences $a$ and $b$, the witness
$W_k$ at index $k$ is the source's $r_{k+1}$, given by
$W_0 = (a_0{\downarrow_{x_0}}(b_0[x_0^{=}]))^*$ and
$W_{k+1} = (a_{k+1}{\downarrow_{x_{k+1}}}(W_k \cdot b_{k+1}[x_{k+1}^{=}]))^*$, where the name $x_j$
is the number $j$. The $k$th pair of letters opens a binding and closes it with an equality test,
around the entire previous witness. -/
def witness (a b : ℕ → α) : ℕ → Expr α
  | 0 => .star (.bind (a 0) 0 (.guard (b 0) (.equal 0)))
  | k + 1 => .star (.bind (a (k + 1)) (k + 1)
      (.seq (witness a b k) (.guard (b (k + 1)) (.equal (k + 1)))))

/-- The witness belongs to the claimed F-level. This is syntactic membership, not the
assertion that its language is undefinable at the lower level. -/
theorem witness_inLevel (a b : ℕ → α) (k : ℕ) : InLevel (.f (k + 1)) (witness a b k) := by
  induction k with
  | zero => exact .star (.ofE (.bind _ _ (.ofF (.guard _ _))))
  | succ k ih =>
    have hg := (InLevel.guard (b (k + 1)) (.equal (k + 1))).mono_f (Nat.zero_le (k + 1))
    exact .star (.ofE (.bind _ _ (.seq (.ofF ih) (.ofF hg))))

/-- The separating expressions do not need an initial assignment of data to variables. -/
@[simp] theorem witness_freeVars (a b : ℕ → α) (k : ℕ) : (witness a b k).freeVars = ∅ := by
  induction k with
  | zero => simp [witness, Expr.freeVars, Condition.vars]
  | succ k ih => simp [witness, Expr.freeVars, Condition.vars, ih]

end Cslib.Databases.REWB
