/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Computability.DFA
import Mathlib.Tactic.Ring

/-!
# Conjunctive grammars

A rule chooses a nonempty conjunction of sentential forms. Rules for the same nonterminal are
alternatives, but the conjuncts inside a chosen rule must all derive the very same terminal word.
We model a derivation by contextual rewriting and relate it to the least solution of the language
equations. The separate terminal-word concatenation step makes explicit the normalization of a
concatenation of terminal words to a single terminal word.

## References

* A. Jeż and A. Okhotin, [Conjunctive grammars over a unary alphabet: undecidability and
  unbounded growth](https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf#page=3),
  Theory of Computing Systems 46 (2010), 27–58, §2, Definitions 1–3 and Example 2.
-/

@[expose] public section

namespace Cslib.Language.ConjunctiveGrammar

open Relation

/-- A term is a terminal word, a nonterminal, a concatenation, or a binary conjunction.
The empty terminal word represents the empty concatenation. -/
inductive Term (T N : Type*) where
  /-- A word containing only terminal symbols, possibly empty. -/
  | word : List T → Term T N
  /-- One nonterminal symbol. -/
  | nonterminal : N → Term T N
  /-- The two subterms generate successive parts of the result. -/
  | cat : Term T N → Term T N → Term T N
  /-- The two subterms generate the same result. -/
  | conj : Term T N → Term T N → Term T N

/-- One grammar symbol as a term: a terminal becomes a singleton word. -/
def Term.ofSymbol {T N : Type*} : Symbol T N → Term T N
  | .terminal a => .word [a]
  | .nonterminal A => .nonterminal A

/-- A sentential form as a right-associated concatenation ending in the empty word. -/
def Term.ofForm {T N : Type*} : List (Symbol T N) → Term T N
  | [] => .word []
  | s :: u => .cat (ofSymbol s) (ofForm u)

/-- A rewrite rule with one distinguished first body and zero or more further conjuncts.
An individual body may be the empty string, but the conjunction itself is never empty. -/
structure Rule (T N : Type*) where
  /-- The nonterminal rewritten by this rule. -/
  input : N
  /-- The first sentential form in the conjunction. -/
  first : List (Symbol T N)
  /-- The remaining sentential forms, each a conjunct. -/
  rest : List (List (Symbol T N))
  deriving DecidableEq

/-- The right-hand side as a left-associated conjunction of the rule's sentential forms. -/
def Rule.rhs {T N : Type*} (r : Rule T N) : Term T N :=
  r.rest.foldl (fun t u => .conj t (Term.ofForm u)) (Term.ofForm r.first)

/-- A conjunctive grammar over finite terminal and nonterminal carriers, distinguished by
`Symbol`. Its terminal carrier is nonempty, and its start symbol inhabits the nonterminal
carrier. The productions form a finite set. -/
structure Grammar (T N : Type*) where
  /-- The terminal alphabet is finite. -/
  finiteTerminals : Finite T
  /-- At least one terminal symbol exists. -/
  nonemptyTerminals : Nonempty T
  /-- The nonterminal alphabet is finite. -/
  finiteNonterminals : Finite N
  /-- The start nonterminal. -/
  start : N
  /-- The finite set of allowed rules. -/
  rules : Finset (Rule T N)

variable {T N : Type*}

/-- A contextual rewrite applies a production, joins two terminal words, or contracts
conjuncts that are identical terminal words. It can occur under either operand of a
concatenation or of a conjunction. -/
inductive Step (G : Grammar T N) : Term T N → Term T N → Prop where
  /-- Apply an allowed rule to its left-hand nonterminal. -/
  | rule (r : Rule T N) (hr : r ∈ G.rules) : Step G (.nonterminal r.input) r.rhs
  /-- Normalize a concatenation of terminal words to the appended terminal word. -/
  | join (u v : List T) : Step G (.cat (.word u) (.word v)) (.word (u ++ v))
  /-- Contract two copies of the same terminal word; unequal words do not contract. -/
  | contract (w : List T) : Step G (.conj (.word w) (.word w)) (.word w)
  /-- Rewrite within the left concatenand. -/
  | catLeft {s t : Term T N} (h : Step G s t) (u : Term T N) :
      Step G (.cat s u) (.cat t u)
  /-- Rewrite within the right concatenand. -/
  | catRight (u : Term T N) {s t : Term T N} (h : Step G s t) :
      Step G (.cat u s) (.cat u t)
  /-- Rewrite within the left conjunct. -/
  | conjLeft {s t : Term T N} (h : Step G s t) (u : Term T N) :
      Step G (.conj s u) (.conj t u)
  /-- Rewrite within the right conjunct. -/
  | conjRight (u : Term T N) {s t : Term T N} (h : Step G s t) :
      Step G (.conj u s) (.conj u t)

/-- A derivation is a finite sequence of zero or more contextual rewrites. -/
abbrev Derives (G : Grammar T N) := ReflTransGen (Step G)

/-- The language of a term consists of the terminal words reachable by a derivation. -/
def termLanguage (G : Grammar T N) (t : Term T N) : Language T :=
  {w | Derives G t (.word w)}

/-- The language of the grammar is the language derived from its start nonterminal. -/
def language (G : Grammar T N) : Language T := termLanguage G (.nonterminal G.start)

/-- Interpret a term under a language assignment at the nonterminals, using language
concatenation for concatenation and language intersection for conjunction. -/
def eval (V : N → Language T) : Term T N → Language T
  | .word w => {w}
  | .nonterminal A => V A
  | .cat t u => eval V t * eval V u
  | .conj t u => eval V t ⊓ eval V u

private theorem cat_mono {L L' M M' : Language T} (hL : L ≤ L') (hM : M ≤ M') :
    L * M ≤ L' * M' := by
  intro w hw
  obtain ⟨u, hu, v, hv, huv⟩ := Language.mem_mul.mp hw
  exact Language.mem_mul.mpr ⟨u, hL hu, v, hM hv, huv⟩

private theorem eval_mono {V W : N → Language T} (h : V ≤ W) (t : Term T N) :
    eval V t ≤ eval W t := by
  induction t with
  | word => exact le_rfl
  | nonterminal A => exact h A
  | cat _ _ ht hu => exact cat_mono ht hu
  | conj _ _ ht hu => exact inf_le_inf ht hu

/-- The language-equation operator takes, at each nonterminal, the union of the interpreted
right-hand sides of its rules. Each such right-hand side interprets its bodies by intersection. -/
def equations (G : Grammar T N) : (N → Language T) →o (N → Language T) where
  toFun V A := {w | ∃ r ∈ G.rules, r.input = A ∧ w ∈ eval V r.rhs}
  monotone' := by
    intro V W h A w hw
    obtain ⟨r, hr, hA, hwr⟩ := hw
    exact ⟨r, hr, hA, eval_mono h r.rhs hwr⟩

private theorem eval_le_of_step {G : Grammar T N} {V : N → Language T}
    (hV : equations G V ≤ V) {s t : Term T N} (h : Step G s t) : eval V t ≤ eval V s := by
  induction h with
  | rule r hr => exact fun w hw => hV r.input (show w ∈ equations G V r.input from
      ⟨r, hr, rfl, hw⟩)
  | join u v =>
      intro w hw
      have he : w = u ++ v := hw
      subst w
      exact Language.append_mem_mul (Set.mem_singleton u) (Set.mem_singleton v)
  | contract w => exact le_inf le_rfl le_rfl
  | catLeft _ _ ih => exact cat_mono ih le_rfl
  | catRight _ _ ih => exact cat_mono le_rfl ih
  | conjLeft _ _ ih => exact inf_le_inf ih le_rfl
  | conjRight _ _ ih => exact inf_le_inf le_rfl ih

private theorem eval_le_of_derives {G : Grammar T N} {V : N → Language T}
    (hV : equations G V ≤ V) {s t : Term T N} (h : Derives G s t) : eval V t ≤ eval V s := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (eval_le_of_step hV hs).trans ih

private theorem termLanguage_le_eval {G : Grammar T N} {V : N → Language T}
    (hV : equations G V ≤ V) (s : Term T N) : termLanguage G s ≤ eval V s := by
  intro w hw
  exact eval_le_of_derives hV hw (show w ∈ eval V (.word w) from Set.mem_singleton w)

private theorem eval_termLanguage_le {G : Grammar T N} (s : Term T N) :
    eval (fun A => termLanguage G (.nonterminal A)) s ≤ termLanguage G s := by
  induction s with
  | word u =>
      intro w hw
      have he : w = u := hw
      subst w
      exact ReflTransGen.refl
  | nonterminal A => exact le_rfl
  | cat t u ht hu =>
      intro w hw
      obtain ⟨a, ha, b, hb, hab⟩ := Language.mem_mul.mp hw
      subst w
      have hl := ReflTransGen.lift (r := Step G) (p := Step G) (fun x => Term.cat x u)
        (fun _ _ h => Step.catLeft h u) _ _ (ht ha)
      have hr := ReflTransGen.lift (r := Step G) (p := Step G) (Term.cat (.word a))
        (fun _ _ h => Step.catRight (.word a) h) _ _ (hu hb)
      exact (hl.trans hr).tail (Step.join a b)
  | conj t u ht hu =>
      intro w hw
      obtain ⟨hl, hr⟩ := Language.mem_inf.mp hw
      have dl := ReflTransGen.lift (r := Step G) (p := Step G) (fun x => Term.conj x u)
        (fun _ _ h => Step.conjLeft h u) _ _ (ht hl)
      have dr := ReflTransGen.lift (r := Step G) (p := Step G) (Term.conj (.word w))
        (fun _ _ h => Step.conjRight (.word w) h) _ _ (hu hr)
      exact (dl.trans dr).tail (Step.contract w)

private theorem derives_preFixed (G : Grammar T N) :
    equations G (fun A => termLanguage G (.nonterminal A)) ≤
      (fun A => termLanguage G (.nonterminal A)) := by
  intro A w hw
  obtain ⟨r, hr, hA, hwr⟩ := hw
  subst A
  exact (ReflTransGen.single (Step.rule r hr)).trans (eval_termLanguage_le r.rhs hwr)

/-- The assignment of derivable terminal words to each nonterminal is the least fixed point
of the grammar's language-equation operator, ordered by inclusion at every nonterminal. -/
theorem nonterminalLanguages_eq_lfp (G : Grammar T N) :
    (fun A => termLanguage G (.nonterminal A)) = (equations G).lfp := by
  have hfix : equations G (equations G).lfp ≤ (equations G).lfp :=
    le_of_eq (OrderHom.map_lfp (equations G))
  exact le_antisymm (fun A => termLanguage_le_eval hfix (.nonterminal A))
    (OrderHom.lfp_le _ (derives_preFixed G))

/-- For every term, its language of derivable terminal words equals its interpretation under
 the least assignment solving the language equations. -/
theorem termLanguage_eq_eval_lfp (G : Grammar T N) (s : Term T N) :
    termLanguage G s = eval (equations G).lfp s := by
  apply le_antisymm
  · exact termLanguage_le_eval (le_of_eq (OrderHom.map_lfp (equations G))) s
  · rw [← nonterminalLanguages_eq_lfp G]
    exact eval_termLanguage_le s

private theorem eval_ofForm (V : N → Language T) (u : List (Symbol T N)) :
    eval V (Term.ofForm u) = Cslib.Language.evalForm V u := by
  induction u with
  | nil => rfl
  | cons s u ih =>
      rw [Term.ofForm, eval, Cslib.Language.evalForm_cons, ih]
      cases s <;> rfl

private theorem mem_eval_formsFold (V : N → Language T) (w : List T) (t : Term T N)
    (us : List (List (Symbol T N))) :
    w ∈ eval V (us.foldl (fun e u => .conj e (Term.ofForm u)) t) ↔
      w ∈ eval V t ∧ ∀ u ∈ us, w ∈ Cslib.Language.evalForm V u := by
  induction us generalizing t with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons, ih, eval, Language.mem_inf, eval_ofForm]
    constructor
    · rintro ⟨⟨ht, hz⟩, hzs⟩
      exact ⟨ht, fun u hu => (List.mem_cons.mp hu).elim (fun he => he ▸ hz) (hzs u)⟩
    · rintro ⟨ht, h⟩
      exact ⟨⟨ht, h z (List.mem_cons_self ..)⟩, fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- A word belongs to the interpretation of a rule's right-hand side if and only if it
belongs to the interpretations of the first sentential form and every remaining conjunct. -/
theorem mem_eval_rhs_iff (V : N → Language T) (w : List T) (r : Rule T N) :
    w ∈ eval V r.rhs ↔ w ∈ Cslib.Language.evalForm V r.first ∧
      ∀ u ∈ r.rest, w ∈ Cslib.Language.evalForm V u := by
  rw [Rule.rhs, mem_eval_formsFold, eval_ofForm]

/-- A word is in the equation's right-hand side at `A` if and only if some allowed rule
with input `A` has every conjunct interpreted as a language containing that word. -/
theorem mem_equations_iff (G : Grammar T N) (V : N → Language T) (A : N) (w : List T) :
    w ∈ equations G V A ↔ ∃ r ∈ G.rules, r.input = A ∧
      w ∈ Cslib.Language.evalForm V r.first ∧
      ∀ u ∈ r.rest, w ∈ Cslib.Language.evalForm V u := by
  change (∃ r ∈ G.rules, r.input = A ∧ w ∈ eval V r.rhs) ↔ _
  simp only [mem_eval_rhs_iff]

/-- Turn a context-free production into a conjunctive production with exactly one conjunct. -/
def singletonRule (T N : Type*) : ContextFreeRule T N ↪ Rule T N where
  toFun r := ⟨r.input, r.output, []⟩
  inj' := by
    intro r s h
    cases r
    cases s
    simp_all [Rule.mk.injEq]

/-- Embed a context-free grammar with finite terminal and nonterminal alphabets and at least
one terminal by keeping all its productions as one-conjunct rules. -/
def ofContextFree (g : ContextFreeGrammar T) (ht : Finite T) (he : Nonempty T) (hn : Finite g.NT) :
    Grammar T g.NT := ⟨ht, he, hn, g.initial, g.rules.map (singletonRule T g.NT)⟩

private theorem preFixed_ofContextFree_iff (g : ContextFreeGrammar T) (ht : Finite T)
    (he : Nonempty T) (hn : Finite g.NT) (V : g.NT → Language T) :
    equations (ofContextFree g ht he hn) V ≤ V ↔ Cslib.Language.IsValuation g V := by
  constructor
  · intro h r hr w hw
    apply h r.input
    refine ⟨singletonRule T g.NT r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, rfl, ?_⟩
    change w ∈ eval V (Term.ofForm r.output)
    rw [eval_ofForm]
    exact hw
  · intro h A w hw
    obtain ⟨r, hr, hA, hwr⟩ := hw
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
    subst A
    apply h r₀ hr₀
    change w ∈ eval V (Term.ofForm r₀.output) at hwr
    rw [eval_ofForm] at hwr
    exact hwr

/-- Turning every production of a finite context-free grammar into a single conjunct
preserves its language over the same terminal alphabet. -/
theorem language_ofContextFree (g : ContextFreeGrammar T) (ht : Finite T) (he : Nonempty T)
    (hn : Finite g.NT) : language (ofContextFree g ht he hn) = g.language := by
  let G := ofContextFree g ht he hn
  change termLanguage G (.nonterminal g.initial) = _
  rw [termLanguage_eq_eval_lfp, eval]
  apply le_antisymm
  · have h := (preFixed_ofContextFree_iff g ht he hn _).mpr
      Cslib.Language.isValuation_languageFrom
    exact (OrderHom.lfp_le _ h) g.initial
  · exact Cslib.Language.language_le_of_valuation
      ((preFixed_ofContextFree_iff g ht he hn _).mp (le_of_eq (OrderHom.map_lfp (equations G))))

/-- The equivalence identifying words over a singleton alphabet with their lengths. -/
def unaryWordEquiv (a : T) (h : ∀ b : T, b = a) : List T ≃ ℕ where
  toFun := List.length
  invFun n := List.replicate n a
  left_inv w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change List.replicate w.length a = w at ih
      change List.replicate (w.length + 1) a = b :: w
      rw [List.replicate_succ, ih, h b]
  right_inv n := List.length_replicate

private def powerMultiple (a n : ℕ) : Prop := ∃ k : ℕ, n = a * 4 ^ k

private def powerSum (a b n : ℕ) : Prop := ∃ i j : ℕ, n = a * 4 ^ i + b * 4 ^ j

-- Normalize a two-term sum by factoring the smaller power. The gap is at least one.
private theorem powerSum_forms {a b n : ℕ} (h : powerSum a b n) :
    (∃ i : ℕ, n = (a + b) * 4 ^ i) ∨
      (∃ i j : ℕ, n = (a + b * 4 ^ (j + 1)) * 4 ^ i) ∨
      (∃ i j : ℕ, n = (b + a * 4 ^ (j + 1)) * 4 ^ i) := by
  obtain ⟨i, j, rfl⟩ := h
  rcases lt_trichotomy i j with hij | rfl | hji
  · let k := j - i - 1
    have hj : j = i + (k + 1) := by dsimp [k]; omega
    exact Or.inr (Or.inl ⟨i, k, by rw [hj, pow_add]; ring⟩)
  · exact Or.inl ⟨i, by rw [Nat.add_mul]⟩
  · let k := i - j - 1
    have hi : i = j + (k + 1) := by dsimp [k]; omega
    exact Or.inr (Or.inr ⟨j, k, by rw [hi, pow_add]; ring⟩)

private theorem powerSum_forms_same {a n : ℕ} (h : powerSum a a n) :
    (∃ i : ℕ, n = (a + a) * 4 ^ i) ∨
      (∃ i j : ℕ, n = (a + a * 4 ^ (j + 1)) * 4 ^ i) := by
  rcases powerSum_forms h with he | hu | hu
  · exact Or.inl he
  · exact Or.inr hu
  · exact Or.inr hu

private theorem add_pow_mod (a b k : ℕ) : (a + b * 4 ^ (k + 1)) % 4 = a % 4 := by
  rw [pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

private theorem scaled_ne_of_lt {a b i j : ℕ} (ha : a % 4 ≠ 0) (hij : i < j) :
    a * 4 ^ i ≠ b * 4 ^ j := by
  intro h
  let k := j - i - 1
  have hj : j = i + (k + 1) := by dsimp [k]; omega
  have hcancel : a * 4 ^ i = (b * 4 ^ (k + 1)) * 4 ^ i := by
    rw [hj, pow_add] at h
    exact h.trans (by ac_rfl)
  have he := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 4)) hcancel
  apply ha
  rw [he, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]

private theorem scaled_coeff_eq {a b i j : ℕ} (ha : a % 4 ≠ 0) (hb : b % 4 ≠ 0)
    (h : a * 4 ^ i = b * 4 ^ j) : a = b := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (scaled_ne_of_lt ha hij h).elim
  · exact Nat.mul_right_cancel (Nat.pow_pos (by decide : 0 < 4)) h
  · exact (scaled_ne_of_lt hb hji h.symm).elim

private theorem different_low_digits {a b c d i j k l : ℕ}
    (ha : a % 4 ≠ 0) (hc : c % 4 ≠ 0) (hac : a % 4 ≠ c % 4) :
    (a + b * 4 ^ (k + 1)) * 4 ^ i ≠ (c + d * 4 ^ (l + 1)) * 4 ^ j := by
  intro h
  have he := scaled_coeff_eq (by rwa [add_pow_mod]) (by rwa [add_pow_mod]) h
  have hm : (a + b * 4 ^ (k + 1)) % 4 = (c + d * 4 ^ (l + 1)) % 4 :=
    congrArg (fun v : ℕ => v % 4) he
  rw [add_pow_mod, add_pow_mod] at hm
  exact hac hm

private theorem pow4_of_22_13 {n : ℕ} (h22 : powerSum 2 2 n) (h13 : powerSum 1 3 n) :
    powerMultiple 1 n := by
  rcases powerSum_forms_same h22 with ⟨i, h⟩ | ⟨i, k, h⟩
  · exact ⟨i + 1, by rw [h, pow_succ]; omega⟩
  rcases powerSum_forms h13 with ⟨j, e⟩ | ⟨j, l, e⟩ | ⟨j, l, e⟩
  · exact ⟨j + 1, by rw [e, pow_succ]; omega⟩
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim

private theorem pow4_of_62_11 {n : ℕ} (h62 : powerSum 6 2 n) (h11 : powerSum 1 1 n) :
    powerMultiple 2 n := by
  rcases powerSum_forms_same h11 with ⟨j, e⟩ | ⟨j, l, e⟩
  · exact ⟨j, e⟩
  rcases powerSum_forms h62 with ⟨i, h⟩ | ⟨i, k, h⟩ | ⟨i, k, h⟩
  · exact ⟨i + 1, by rw [h, pow_succ]; omega⟩
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim

private theorem unequal_66_21 (k l : ℕ) : 6 + 6 * 4 ^ (k + 1) ≠ 2 + 4 ^ (l + 1) := by
  intro h
  rw [pow_succ, pow_succ] at h
  have he : 1 + 6 * 4 ^ k = 4 ^ l := by omega
  cases l with
  | zero =>
    have hp : 0 < 4 ^ k := Nat.pow_pos (by decide)
    rw [pow_zero] at he
    omega
  | succ l =>
    have hm : (1 + 6 * 4 ^ k) % 4 = 0 := by rw [he, pow_succ, Nat.mul_mod_left]
    cases k with
    | zero => exact (of_decide_eq_true (rfl : decide ((1 + 6 * 4 ^ (0 : ℕ)) % 4 ≠ 0) = true)) hm
    | succ k =>
      rw [add_pow_mod] at hm
      exact (by decide : (1 : ℕ) % 4 ≠ 0) hm

private theorem pow4_of_66_12 {n : ℕ} (h66 : powerSum 6 6 n) (h12 : powerSum 1 2 n) :
    powerMultiple 3 n := by
  rcases powerSum_forms_same h66 with ⟨i, h⟩ | ⟨i, k, h⟩
  · exact ⟨i + 1, by rw [h, pow_succ]; omega⟩
  rcases powerSum_forms h12 with ⟨j, e⟩ | ⟨j, l, e⟩ | ⟨j, l, e⟩
  · exact ⟨j, e⟩
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim
  · have he := scaled_coeff_eq (by rw [add_pow_mod]; decide) (by rw [add_pow_mod]; decide)
      (h.symm.trans e)
    exact (unequal_66_21 k l (by simpa only [one_mul] using he)).elim

private theorem pow4_of_33_12 {n : ℕ} (h33 : powerSum 3 3 n) (h12 : powerSum 1 2 n) :
    powerMultiple 6 n := by
  rcases powerSum_forms_same h33 with ⟨i, h⟩ | ⟨i, k, h⟩
  · exact ⟨i, h⟩
  rcases powerSum_forms h12 with ⟨j, e⟩ | ⟨j, l, e⟩ | ⟨j, l, e⟩
  · have he := scaled_coeff_eq (by rw [add_pow_mod]; decide) (by decide) (h.symm.trans e)
    have hp : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
    omega
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim
  · exact (different_low_digits (by decide) (by decide) (by decide) (h.symm.trans e)).elim

/-- Jeż's unary conjunctive grammar from Example 2 of Jeż–Okhotin. Its nonterminals
`0`, `1`, `2`, and `3` represent the base-four strings `1`, `2`, `3`, and `12` followed
by zeros, respectively. The start nonterminal is `0`. -/
def powersOfFourGrammar : Grammar Unit (Fin 4) where
  finiteTerminals := inferInstance
  nonemptyTerminals := inferInstance
  finiteNonterminals := inferInstance
  start := 0
  rules := {
    ⟨0, [.nonterminal 1, .nonterminal 1], [[.nonterminal 0, .nonterminal 2]]⟩,
    ⟨0, [.terminal ()], []⟩,
    ⟨1, [.nonterminal 3, .nonterminal 1], [[.nonterminal 0, .nonterminal 0]]⟩,
    ⟨1, [.terminal (), .terminal ()], []⟩,
    ⟨2, [.nonterminal 3, .nonterminal 3], [[.nonterminal 0, .nonterminal 1]]⟩,
    ⟨2, [.terminal (), .terminal (), .terminal ()], []⟩,
    ⟨3, [.nonterminal 2, .nonterminal 2], [[.nonterminal 0, .nonterminal 1]]⟩}

private def digit (A : Fin 4) : ℕ :=
  match A.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 6

private def digitLanguage (A : Fin 4) : Language Unit := {w | powerMultiple (digit A) w.length}

private theorem length_injective : Function.Injective (List.length : List Unit → ℕ) :=
  (unaryWordEquiv () (fun a => Subsingleton.elim a ())).injective

private theorem eval_pair (V : Fin 4 → Language Unit) (A B : Fin 4) (w : List Unit) :
    w ∈ Cslib.Language.evalForm V [.nonterminal A, .nonterminal B] ↔ w ∈ V A * V B := by
  simp only [Cslib.Language.evalForm_cons, Cslib.Language.evalForm_nil,
    Cslib.Language.evalSymbol_nonterminal, mul_one]

private theorem eval_pair_digits (A B : Fin 4) (w : List Unit) :
    w ∈ Cslib.Language.evalForm digitLanguage [.nonterminal A, .nonterminal B] ↔
      powerSum (digit A) (digit B) w.length := by
  rw [eval_pair, Language.mem_mul]
  constructor
  · rintro ⟨u, ⟨i, hi⟩, v, ⟨j, hj⟩, rfl⟩
    exact ⟨i, j, by rw [List.length_append, hi, hj]⟩
  · rintro ⟨i, j, hij⟩
    refine ⟨List.replicate (digit A * 4 ^ i) (), ⟨i, List.length_replicate⟩,
      List.replicate (digit B * 4 ^ j) (), ⟨j, List.length_replicate⟩, ?_⟩
    apply length_injective
    simp only [List.length_append, List.length_replicate, hij]

private theorem eval_terminal_length (V : Fin 4 → Language Unit) (n : ℕ) (w : List Unit) :
    w ∈ Cslib.Language.evalForm V (List.replicate n (.terminal ())) ↔ w.length = n := by
  have h : (List.replicate n ()).map (Symbol.terminal (N := Fin 4)) =
      List.replicate n (.terminal ()) := List.map_replicate
  rw [← h, Cslib.Language.evalForm_map_terminal]
  change w = List.replicate n () ↔ w.length = n
  constructor
  · rintro rfl
    exact List.length_replicate
  · intro he
    exact length_injective (he.trans List.length_replicate.symm)

private theorem digits_preFixed : equations powersOfFourGrammar digitLanguage ≤ digitLanguage := by
  intro A w hw
  obtain ⟨r, hr, rfl, hfirst, hrest⟩ := (mem_equations_iff powersOfFourGrammar _ A w).mp hw
  simp only [powersOfFourGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pow4_of_22_13 ((eval_pair_digits 1 1 _).mp hfirst)
      ((eval_pair_digits 0 2 _).mp (hrest _ List.mem_cons_self))
  · exact ⟨0, (eval_terminal_length _ 1 _).mp hfirst⟩
  · exact pow4_of_62_11 ((eval_pair_digits 3 1 _).mp hfirst)
      ((eval_pair_digits 0 0 _).mp (hrest _ List.mem_cons_self))
  · exact ⟨0, (eval_terminal_length _ 2 _).mp hfirst⟩
  · exact pow4_of_66_12 ((eval_pair_digits 3 3 _).mp hfirst)
      ((eval_pair_digits 0 1 _).mp (hrest _ List.mem_cons_self))
  · exact ⟨0, (eval_terminal_length _ 3 _).mp hfirst⟩
  · exact pow4_of_33_12 ((eval_pair_digits 2 2 _).mp hfirst)
      ((eval_pair_digits 0 1 _).mp (hrest _ List.mem_cons_self))

private abbrev unaryWord (n : ℕ) : List Unit := List.replicate n ()

private abbrev powerSolution : Fin 4 → Language Unit := (equations powersOfFourGrammar).lfp

private theorem apply_powerRule (r : Rule Unit (Fin 4)) (hr : r ∈ powersOfFourGrammar.rules)
    (w : List Unit) (h₁ : w ∈ Cslib.Language.evalForm powerSolution r.first)
    (hs : ∀ u ∈ r.rest, w ∈ Cslib.Language.evalForm powerSolution u) :
    w ∈ powerSolution r.input := by
  change w ∈ (equations powersOfFourGrammar).lfp r.input
  rw [← OrderHom.map_lfp (equations powersOfFourGrammar)]
  exact (mem_equations_iff _ _ _ _).mpr ⟨r, hr, rfl, h₁, hs⟩

private theorem powerPair_mem {A B : Fin 4} {i j n : ℕ} (hi : unaryWord i ∈ powerSolution A)
    (hj : unaryWord j ∈ powerSolution B) (hn : n = i + j) :
    unaryWord n ∈ Cslib.Language.evalForm powerSolution [.nonterminal A, .nonterminal B] := by
  apply (eval_pair _ _ _ _).mpr
  refine Language.mem_mul.mpr ⟨_, hi, _, hj, ?_⟩
  apply length_injective
  simp only [List.length_append, List.length_replicate, hn]

private theorem powerRule_pairs {A P Q R S : Fin 4} {p q r s n : ℕ}
    (hr : (⟨A, [.nonterminal P, .nonterminal Q], [[.nonterminal R, .nonterminal S]]⟩ :
      Rule Unit (Fin 4)) ∈ powersOfFourGrammar.rules)
    (hp : unaryWord p ∈ powerSolution P) (hq : unaryWord q ∈ powerSolution Q)
    (hR : unaryWord r ∈ powerSolution R) (hS : unaryWord s ∈ powerSolution S)
    (hpq : n = p + q) (hrs : n = r + s) : unaryWord n ∈ powerSolution A := by
  apply apply_powerRule _ hr
  · exact powerPair_mem hp hq hpq
  · intro u hu
    have he : u = [.nonterminal R, .nonterminal S] := List.mem_singleton.mp hu
    subst u
    exact powerPair_mem hR hS hrs

private theorem powerRule_seed (A : Fin 4) (n : ℕ)
    (hr : (⟨A, List.replicate n (.terminal ()), []⟩ : Rule Unit (Fin 4)) ∈
      powersOfFourGrammar.rules) : unaryWord n ∈ powerSolution A := by
  apply apply_powerRule _ hr
  · exact (eval_terminal_length _ n _).mpr List.length_replicate
  · intro u hu
    exact (List.not_mem_nil hu).elim

private theorem powerSix {k : ℕ} (h2 : unaryWord (2 * 4 ^ k) ∈ powerSolution 1)
    (h3 : unaryWord (3 * 4 ^ k) ∈ powerSolution 2)
    (h1' : unaryWord (4 ^ (k + 1)) ∈ powerSolution 0) :
    unaryWord (6 * 4 ^ k) ∈ powerSolution 3 :=
  powerRule_pairs (by decide) h3 h3 h1' h2 (by omega) (by rw [pow_succ]; omega)

private theorem powerLevels (k : ℕ) : (unaryWord (4 ^ k) ∈ powerSolution 0) ∧
    (unaryWord (2 * 4 ^ k) ∈ powerSolution 1) ∧ (unaryWord (3 * 4 ^ k) ∈ powerSolution 2) := by
  induction k with
  | zero =>
    exact ⟨powerRule_seed 0 1 (by decide), powerRule_seed 1 2 (by decide),
      powerRule_seed 2 3 (by decide)⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h1' : unaryWord (4 ^ (k + 1)) ∈ powerSolution 0 :=
      powerRule_pairs (by decide) h2 h2 h1 h3 (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    have h6 := powerSix h2 h3 h1'
    have h2' : unaryWord (2 * 4 ^ (k + 1)) ∈ powerSolution 1 :=
      powerRule_pairs (by decide) h6 h2 h1' h1' (by rw [pow_succ]; omega) (by omega)
    have h3' : unaryWord (3 * 4 ^ (k + 1)) ∈ powerSolution 2 :=
      powerRule_pairs (by decide) h6 h6 h1' h2' (by rw [pow_succ]; omega) (by omega)
    exact ⟨h1', h2', h3'⟩

private theorem digits_solution : powerSolution = digitLanguage := by
  apply le_antisymm (OrderHom.lfp_le _ digits_preFixed)
  intro A w hw
  obtain ⟨k, hk⟩ : powerMultiple (digit A) w.length := hw
  have he : unaryWord (digit A * 4 ^ k) = w :=
    length_injective (List.length_replicate.trans hk.symm)
  rw [← he]
  have hc : ∀ A : Fin 4, A = 0 ∨ A = 1 ∨ A = 2 ∨ A = 3 := by decide
  obtain h | h | h | h := hc A <;> subst A
  · change unaryWord (1 * 4 ^ k) ∈ powerSolution 0
    rw [one_mul]
    exact (powerLevels k).1
  · exact (powerLevels k).2.1
  · exact (powerLevels k).2.2
  · exact powerSix (powerLevels k).2.1 (powerLevels k).2.2 (powerLevels (k + 1)).1

/-- A word over the singleton alphabet belongs to the language of Jeż's grammar if and
only if its length is a nonnegative integral power of four, including length one. -/
theorem mem_language_powersOfFour_iff (w : List Unit) :
    w ∈ language powersOfFourGrammar ↔ ∃ k : ℕ, w.length = 4 ^ k := by
  change w ∈ termLanguage powersOfFourGrammar (.nonterminal 0) ↔ _
  rw [termLanguage_eq_eval_lfp, eval]
  change w ∈ powerSolution 0 ↔ _
  rw [digits_solution]
  change (∃ k : ℕ, w.length = 1 * 4 ^ k) ↔ _
  simp only [one_mul]

/-- The unary language of Jeż's power-of-four grammar is not regular: pumping a nonempty
part of a sufficiently long accepted word just once gives a length strictly between
successive powers of four. -/
theorem language_powersOfFour_not_regular : ¬(language powersOfFourGrammar).IsRegular := by
  rintro ⟨σ, inst, M, hM⟩
  let _ : Fintype σ := inst
  let k := Fintype.card σ
  have bound (n : ℕ) : n ≤ 4 ^ n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hp : 0 < 4 ^ n := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  let x := unaryWord (4 ^ k)
  have hx : x ∈ M.accepts := by
    rw [hM, mem_language_powersOfFour_iff]
    exact ⟨k, List.length_replicate⟩
  have hxlen : x.length = 4 ^ k := List.length_replicate
  obtain ⟨u, v, w, hsplit, hsize, hv, hsub⟩ := M.pumping_lemma hx (hxlen ▸ bound k)
  have hvv : v ++ v ∈ KStar.kstar ({v} : Language Unit) := by
    apply Language.mem_kstar.mpr
    refine ⟨[v, v], by simp, ?_⟩
    intro s hs
    have he : s = v := by simpa using hs
    exact he ▸ Set.mem_singleton v
  have hnew : u ++ (v ++ v) ++ w ∈ language powersOfFourGrammar := by
    rw [← hM]
    exact hsub (Language.append_mem_mul
      (Language.append_mem_mul (Set.mem_singleton u) hvv) (Set.mem_singleton w))
  obtain ⟨j, hj⟩ := (mem_language_powersOfFour_iff _).mp hnew
  have hvpos : 0 < v.length := by
    cases v with
    | nil => exact (hv rfl).elim
    | cons a l => simp
  have he : 4 ^ k = u.length + v.length + w.length := by
    rw [← hxlen, hsplit]
    simp only [List.length_append]
  simp only [List.length_append] at hj
  have hij : k < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 4) h
    omega
  have hn := Nat.pow_le_pow_right (by decide : 0 < 4) (show k + 1 ≤ j by omega)
  rw [pow_succ] at hn
  have hk := bound k
  omega

end Cslib.Language.ConjunctiveGrammar
