/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import CSLibExt.Bioinformatics.RNA.Nussinov
public import Mathlib.Data.Set.Defs

/-!
# Algebraic dynamic programming (prototype)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.ADP

universe u v w x

/-- The sort of an argument of a function symbol. -/
inductive Slot where
  /-- A terminal argument: a word of the input. -/
  | term
  /-- An answer argument: a subtree, evaluated to an answer. -/
  | ans
  deriving DecidableEq

/-- A signature over an alphabet. -/
structure Signature (A : Type u) where
  /-- The function symbols. -/
  Sym : Type v
  /-- The argument sorts of each function symbol, in order. -/
  slots : Sym → List Slot

/-- Trees over a signature. -/
inductive Tree (Sym : Type v) (A : Type u) : Type (max u v) where
  /-- A node: a function symbol, its terminal arguments and its subtrees. -/
  | node (f : Sym) (terms : List (List A)) (kids : List (Tree Sym A))

-- Decidable equality of trees, written by hand: the derive handler does not apply to this nested
-- inductive type.
mutual
def Tree.decEq {Sym : Type v} {A : Type u} [DecidableEq Sym] [DecidableEq A] :
    (t t' : Tree Sym A) → Decidable (t = t')
  | .node f ws ts, .node f' ws' ts' =>
    if hf : f = f' then
      if hw : ws = ws' then
        match Tree.decEqList ts ts' with
        | isTrue h => isTrue (by rw [hf, hw, h])
        | isFalse h => isFalse fun e => h (Tree.node.inj e).2.2
      else isFalse fun e => hw (Tree.node.inj e).2.1
    else isFalse fun e => hf (Tree.node.inj e).1
def Tree.decEqList {Sym : Type v} {A : Type u} [DecidableEq Sym] [DecidableEq A] :
    (ts ts' : List (Tree Sym A)) → Decidable (ts = ts')
  | [], [] => isTrue rfl
  | t :: ts, t' :: ts' =>
    match Tree.decEq t t', Tree.decEqList ts ts' with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse fun e => h1 (List.cons.inj e).1
    | _, isFalse h2 => isFalse fun e => h2 (List.cons.inj e).2
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
end

instance {Sym : Type v} {A : Type u} [DecidableEq Sym] [DecidableEq A] :
    DecidableEq (Tree Sym A) :=
  Tree.decEq

variable {A : Type u}

/-- The pieces of a node's yield: its terminal words and the yields of its subtrees, merged in
the order of the argument sorts `s`. -/
def interleave : List Slot → List (List A) → List (List A) → List (List A)
  | [], _, _ => []
  | .term :: s, y :: ws, ys => y :: interleave s ws ys
  | .ans :: s, ws, y :: ys => y :: interleave s ws ys
  | .term :: s, [], ys => interleave s [] ys
  | .ans :: s, ws, [] => interleave s ws []

namespace Tree

variable (S : Signature A)

mutual
/-- The yield of a tree. -/
def yield : Tree S.Sym A → List A
  | node f ws ts => (interleave (S.slots f) ws (yields ts)).flatten
/-- The yields of a list of trees. -/
def yields : List (Tree S.Sym A) → List (List A)
  | [] => []
  | t :: ts => yield t :: yields ts
end

theorem yields_eq_map (ts : List (Tree S.Sym A)) : yields S ts = ts.map (yield S) := by
  induction ts with
  | nil => simp [yields]
  | cons t ts ih => simp [yields, ih]

theorem yield_node (f : S.Sym) (ws : List (List A)) (ts : List (Tree S.Sym A)) :
    (node f ws ts).yield S = (interleave (S.slots f) ws (ts.map (yield S))).flatten := by
  rw [yield, yields_eq_map]

end Tree

/-- The list comprehension `[[x₁, …, x_k] | x₁ ← z₁, …, x_k ← z_k]`. -/
def cart {B : Type w} : List (List B) → List (List B)
  | [] => [[]]
  | z :: zs => z.flatMap fun x => (cart zs).map (x :: ·)

theorem cart_map_map {B : Type w} {C : Type x} (g : B → C) (zs : List (List B)) :
    (cart zs).map (List.map g) = cart (zs.map (List.map g)) := by
  induction zs with
  | nil => simp [cart]
  | cons z zs ih =>
    simp only [cart, List.map_flatMap, List.map_map, List.map_cons, List.flatMap_map]
    congr 1
    funext b
    rw [← ih, List.map_map]
    rfl

theorem mem_cart {B : Type w} {zs : List (List B)} {bs : List B} :
    bs ∈ cart zs ↔ List.Forall₂ (· ∈ ·) bs zs := by
  induction zs generalizing bs with
  | nil => cases bs <;> simp [cart, List.forall₂_nil_right_iff]
  | cons z zs ih =>
    cases bs with
    | nil => simp [cart, List.forall₂_nil_left_iff]
    | cons b bs => simp [cart, ih]

theorem nodup_cart {B : Type w} {zs : List (List B)} (h : ∀ z ∈ zs, z.Nodup) :
    (cart zs).Nodup := by
  induction zs with
  | nil => simp [cart]
  | cons z zs ih =>
    rw [cart, List.nodup_flatMap]
    refine ⟨fun x _ => (ih fun z' hz' => h z' (by simp [hz'])).map List.cons_injective, ?_⟩
    refine (h z (by simp)).imp fun {x y} hxy => ?_
    intro l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨a, _, rfl⟩ := hl
    obtain ⟨b, _, hb⟩ := hl'
    exact hxy (List.cons.inj hb).1.symm

theorem cart_eq_nil_iff {B : Type x} {zs : List (List B)} : cart zs = [] ↔ [] ∈ zs := by
  induction zs with
  | nil => simp [cart]
  | cons z zs ih =>
    simp only [cart, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, ih, List.mem_cons]
    constructor
    · intro h
      by_cases hz : z = []
      · exact Or.inl hz.symm
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil z hz
        exact Or.inr (h x hx)
    · rintro (rfl | h) x hx
      · simp at hx
      · exact h

theorem cart_map_singleton {B : Type x} (bs : List B) :
    cart (bs.map fun b => [b]) = [bs] := by
  induction bs with
  | nil => simp [cart]
  | cons b bs ih => simp [cart, ih]

private theorem sum_map_mul (a : ℕ) (l : List ℕ) : (l.map (a * ·)).sum = a * l.sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih, mul_add]

theorem sum_map_prod_cart (zs : List (List ℕ)) :
    ((cart zs).map List.prod).sum = (zs.map List.sum).prod := by
  induction zs with
  | nil => simp [cart]
  | cons z zs ih =>
    simp only [cart, List.map_flatMap, List.map_map, List.map_cons, List.prod_cons]
    induction z with
    | nil => simp
    | cons x z ihz =>
      simp only [List.flatMap_cons, List.sum_append, ihz, List.sum_cons, add_mul]
      congr 1
      rw [← ih, ← sum_map_mul]
      simp [Function.comp_def]

/-- An evaluation algebra over a signature. -/
structure EvalAlgebra (S : Signature A) (Ans : Type w) where
  /-- The interpretation of each function symbol. -/
  interp : S.Sym → List (List A) → List Ans → Ans
  /-- The objective function. -/
  h : List Ans → List Ans

namespace EvalAlgebra

variable {S : Signature A} {Ans : Type w} (alg : EvalAlgebra S Ans)

mutual
/-- The value of a tree in the algebra. -/
def eval : Tree S.Sym A → Ans
  | .node f ws ts => alg.interp f ws (evals ts)
/-- The values of a list of trees. -/
def evals : List (Tree S.Sym A) → List Ans
  | [] => []
  | t :: ts => eval t :: evals ts
end

theorem evals_eq_map (ts : List (Tree S.Sym A)) : alg.evals ts = ts.map alg.eval := by
  induction ts with
  | nil => simp [evals]
  | cons t ts ih => simp [evals, ih]

/-- Bellman's principle. -/
def SatisfiesBellman : Prop :=
  (∀ (f : S.Sym) (ws : List (List A)) (zs : List (List Ans)),
      ws.length = (S.slots f).count .term → zs.length = (S.slots f).count .ans →
      alg.h ((cart zs).map (alg.interp f ws)) =
        alg.h ((cart (zs.map alg.h)).map (alg.interp f ws))) ∧
    ∀ z z' : List Ans, alg.h (z ++ z') = alg.h (alg.h z ++ alg.h z')

theorem SatisfiesBellman.h_append_congr {alg : EvalAlgebra S Ans} (hb : alg.SatisfiesBellman)
    {a a' b b' : List Ans} (ha : alg.h a = alg.h a') (hb' : alg.h b = alg.h b') :
    alg.h (a ++ b) = alg.h (a' ++ b') := by
  rw [hb.2, ha, hb', ← hb.2]

theorem SatisfiesBellman.h_flatMap_congr {alg : EvalAlgebra S Ans} (hb : alg.SatisfiesBellman)
    {ι : Type x}
    (l : List ι) (F G : ι → List Ans) (hFG : ∀ i ∈ l, alg.h (F i) = alg.h (G i)) :
    alg.h (l.flatMap F) = alg.h (l.flatMap G) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons]
    exact hb.h_append_congr (hFG i (by simp)) (ih fun j hj => hFG j (by simp [hj]))

end EvalAlgebra

/-- An item of a production. -/
inductive Item (V : Type w) (A : Type u) where
  /-- A terminal parser. -/
  | term (accepts : List A → Bool)
  /-- A nonterminal. -/
  | nt (v : V)

/-- The argument sort an item fills. -/
def Item.slot {V : Type w} : Item V A → Slot
  | .term _ => .term
  | .nt _ => .ans

/-- A production. -/
structure Production (S : Signature A) (V : Type w) where
  /-- The function symbol at the root. -/
  sym : S.Sym
  /-- The items filling its arguments. -/
  items : List (Item V A)
  /-- The syntactic predicate, on the pieces of the yield (the terminal words and the yields of
  the subtrees, in order). -/
  guard : List (List A) → Bool
  /-- Items fill the argument sorts of the symbol. -/
  sorts : items.map Item.slot = S.slots sym

/-- A tree grammar. -/
structure TreeGrammar (S : Signature A) where
  /-- The nonterminals. -/
  V : Type w
  /-- The axiom. -/
  start : V
  /-- The productions of each nonterminal. -/
  prods : V → List (Production S V)

namespace TreeGrammar

variable {S : Signature A} (G : TreeGrammar S)

mutual
/-- Derivations. -/
inductive Derives : G.V → Tree S.Sym A → Prop
  | node (v : G.V) (p : Production S G.V) (hp : p ∈ G.prods v) (ws : List (List A))
      (ts : List (Tree S.Sym A)) (hargs : DerivesArgs p.items ws ts)
      (hguard : p.guard (interleave (S.slots p.sym) ws (ts.map (Tree.yield S))) = true) :
      Derives v (.node p.sym ws ts)
/-- Arguments derived from items. -/
inductive DerivesArgs : List (Item G.V A) → List (List A) → List (Tree S.Sym A) → Prop
  | nil : DerivesArgs [] [] []
  | term (acc : List A → Bool) (y : List A) {items : List (Item G.V A)}
      {ws : List (List A)} {ts : List (Tree S.Sym A)} (hy : acc y = true)
      (h : DerivesArgs items ws ts) : DerivesArgs (.term acc :: items) (y :: ws) ts
  | nt (v : G.V) (t : Tree S.Sym A) {items : List (Item G.V A)}
      {ws : List (List A)} {ts : List (Tree S.Sym A)} (ht : Derives v t)
      (h : DerivesArgs items ws ts) : DerivesArgs (.nt v :: items) ws (t :: ts)
end

/-- The search space. -/
def searchSpace (w : List A) : Set (Tree S.Sym A) :=
  {t | G.Derives G.start t ∧ t.yield S = w}

/-- All ways to cut a word into `k` consecutive pieces. -/
def cuts : ℕ → List A → List (List (List A))
  | 0, u => if u.isEmpty then [[]] else []
  | k + 1, u => (List.range (u.length + 1)).flatMap fun i => (cuts k (u.drop i)).map (u.take i :: ·)

/-- Match items with pieces. -/
def matchArgs {B : Type x} (rec : G.V → List A → List B) :
    List (Item G.V A) → List (List A) → List (List (List A) × List B)
  | [], [] => [([], [])]
  | .term acc :: items, y :: ys =>
      if acc y then (matchArgs rec items ys).map fun r => (y :: r.1, r.2) else []
  | .nt v :: items, y :: ys =>
      (rec v y).flatMap fun b => (matchArgs rec items ys).map fun r => (r.1, b :: r.2)
  | [], _ :: _ => []
  | _ :: _, [] => []

/-- The candidates. -/
def candidates : ℕ → G.V → List A → List (Tree S.Sym A)
  | 0, _, _ => []
  | n + 1, v, u => (G.prods v).flatMap fun p => (cuts p.items.length u).flatMap fun ys =>
      if p.guard ys then
        (G.matchArgs (candidates n) p.items ys).map fun r => .node p.sym r.1 r.2
      else []

/-- The yield parser with the objective applied to every list of alternatives. -/
def solve {Ans : Type x} (alg : EvalAlgebra S Ans) : ℕ → G.V → List A → List Ans
  | 0, _, _ => alg.h []
  | n + 1, v, u => alg.h ((G.prods v).flatMap fun p => (cuts p.items.length u).flatMap fun ys =>
      if p.guard ys then
        (G.matchArgs (solve alg n) p.items ys).map fun r => alg.interp p.sym r.1 r.2
      else [])


/-- The terminal words of a cut, if every terminal item accepts its piece. -/
def termWords : List (Item G.V A) → List (List A) → Option (List (List A))
  | [], [] => some []
  | .term acc :: items, y :: ys => if acc y then (termWords items ys).map (y :: ·) else none
  | .nt _ :: items, _ :: ys => termWords items ys
  | [], _ :: _ => none
  | _ :: _, [] => none

/-- The results of `rec` on the nonterminal items of a cut. -/
def ntCalls {B : Type x} (rec : G.V → List A → B) :
    List (Item G.V A) → List (List A) → List B
  | .term _ :: items, _ :: ys => ntCalls rec items ys
  | .nt v :: items, y :: ys => rec v y :: ntCalls rec items ys
  | [], _ => []
  | _ :: _, [] => []

theorem matchArgs_eq {B : Type x} (rec : G.V → List A → List B) (items : List (Item G.V A))
    (ys : List (List A)) :
    G.matchArgs rec items ys = ((G.termWords items ys).map fun ws =>
      (cart (G.ntCalls rec items ys)).map fun bs => (ws, bs)).getD [] := by
  induction items generalizing ys with
  | nil => cases ys <;> simp [matchArgs, termWords, ntCalls, cart]
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [matchArgs, termWords]
    | cons y ys =>
      cases i with
      | term acc =>
        by_cases hy : acc y = true
        · simp only [matchArgs, termWords, ntCalls, hy, ↓reduceIte, ih]
          cases G.termWords items ys <;> simp
        · simp [matchArgs, termWords, hy]
      | nt v =>
        simp only [matchArgs, termWords, ntCalls, ih, cart]
        cases G.termWords items ys with
        | none => simp
        | some ws =>
          simp only [Option.map_some, Option.getD_some, List.map_map, List.map_flatMap]
          rfl

theorem ntCalls_comp {B : Type x} {C : Type*} (rec : G.V → List A → B) (k : B → C)
    (items : List (Item G.V A)) (ys : List (List A)) :
    G.ntCalls (fun v y => k (rec v y)) items ys = (G.ntCalls rec items ys).map k := by
  induction items generalizing ys with
  | nil => simp [ntCalls]
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [ntCalls]
    | cons y ys => cases i <;> simp [ntCalls, ih]

theorem length_of_termWords {B : Type x} (rec : G.V → List A → B) {items : List (Item G.V A)}
    {ys : List (List A)} {ws : List (List A)} (h : G.termWords items ys = some ws) :
    ws.length = (items.map Item.slot).count .term ∧
      (G.ntCalls rec items ys).length = (items.map Item.slot).count .ans := by
  induction items generalizing ys ws with
  | nil => cases ys <;> simp_all [termWords, ntCalls]
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [termWords] at h
    | cons y ys =>
      cases i with
      | term acc =>
        by_cases hy : acc y = true
        · simp only [termWords, hy, ↓reduceIte] at h
          obtain ⟨ws', h', rfl⟩ := Option.map_eq_some_iff.mp h
          have := ih h'
          simp [ntCalls, Item.slot, this]
        · simp [termWords, hy] at h
      | nt v =>
        simp only [termWords] at h
        have := ih h
        simp [ntCalls, Item.slot, this]

/-- **Yield parsing under Bellman's principle.** -/
theorem solve_eq {Ans : Type x} {alg : EvalAlgebra S Ans} (hb : alg.SatisfiesBellman) (n : ℕ)
    (v : G.V)
    (u : List A) : G.solve alg n v u = alg.h ((G.candidates n v u).map alg.eval) := by
  induction n generalizing v u with
  | zero => simp [solve, candidates]
  | succ n ih =>
    simp only [solve, candidates, List.map_flatMap]
    apply hb.h_flatMap_congr
    intro p _
    apply hb.h_flatMap_congr
    intro ys _
    split_ifs with hg
    · rw [matchArgs_eq, matchArgs_eq]
      cases hw : G.termWords p.items ys with
      | none => simp
      | some ws =>
        simp only [Option.map_some, Option.getD_some, List.map_map]
        have hlen := G.length_of_termWords (fun v y => (G.candidates n v y).map alg.eval) hw
        rw [p.sorts] at hlen
        have h1 : (cart (G.ntCalls (G.candidates n) p.items ys)).map
            ((fun r => alg.eval r) ∘ (fun r : List (List A) × List (Tree S.Sym A) =>
              Tree.node p.sym r.1 r.2) ∘ fun bs => (ws, bs)) =
            (cart (G.ntCalls (fun v y => (G.candidates n v y).map alg.eval) p.items ys)).map
              (alg.interp p.sym ws) := by
          rw [G.ntCalls_comp, ← cart_map_map, List.map_map]
          congr 1
          funext ts
          simp [EvalAlgebra.eval, alg.evals_eq_map]
        have h2 : G.ntCalls (G.solve alg n) p.items ys =
            (G.ntCalls (fun v y => (G.candidates n v y).map alg.eval) p.items ys).map alg.h := by
          rw [← G.ntCalls_comp]
          congr 1
          funext v y
          exact ih v y
        rw [h1, h2]
        exact (hb.1 p.sym ws _ hlen.1 hlen.2).symm
    · simp


/-- In every derivable tree, each subtree at the root has a shorter yield than the tree. -/
def Productive : Prop :=
  ∀ v f ws ts, G.Derives v (.node f ws ts) →
    ∀ t ∈ ts, (t.yield S).length < ((Tree.node f ws ts).yield S).length

/-- Every production with a nonterminal item also has a terminal item that rejects the empty
word. -/
def Consuming : Prop :=
  ∀ v, ∀ p ∈ G.prods v, (∃ w, Item.nt w ∈ p.items) →
    ∃ acc, Item.term acc ∈ p.items ∧ acc [] = false

private theorem forall₂_imp_mem {α : Type*} {β : Type*} {R R' : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (H : ∀ a b, b ∈ l₂ → R a b → R' a b) :
    List.Forall₂ R' l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (H _ _ (by simp) hab) (ih fun a b hb => H a b (by simp [hb]))

private theorem map_eq_of_forall₂ {α : Type*} {β : Type*} {γ : Type*} {f : α → γ} {g : β → γ}
    {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ (fun a b => R a b ∧ f a = g b) l₁ l₂) : l₁.map f = l₂.map g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hab.2, ih]

theorem mem_items_of_mem_ntCalls {items : List (Item G.V A)} {ys : List (List A)}
    {q : G.V × List A} (hq : q ∈ G.ntCalls Prod.mk items ys) : Item.nt q.1 ∈ items := by
  induction items generalizing ys with
  | nil => simp [ntCalls] at hq
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [ntCalls] at hq
    | cons y ys =>
      cases i with
      | term acc => exact List.mem_cons_of_mem _ (ih (by simpa [ntCalls] using hq))
      | nt v =>
        simp only [ntCalls, List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp
        · exact List.mem_cons_of_mem _ (ih hq)

theorem mem_cuts {k : ℕ} {u : List A} {ys : List (List A)} :
    ys ∈ cuts k u ↔ ys.length = k ∧ ys.flatten = u := by
  induction k generalizing u ys with
  | zero =>
    cases ys with
    | nil => cases u <;> simp [cuts]
    | cons y ys => cases u <;> simp [cuts]
  | succ k ih =>
    cases ys with
    | nil => simp [cuts]
    | cons y ys =>
      simp only [cuts, List.mem_flatMap, List.mem_range, List.mem_map, ih, List.length_cons,
        List.flatten_cons, Nat.add_right_cancel_iff, List.cons.injEq]
      constructor
      · rintro ⟨i, -, ys', ⟨hl, hf⟩, rfl, rfl⟩
        exact ⟨hl, by rw [hf, List.take_append_drop]⟩
      · rintro ⟨hl, rfl⟩
        exact ⟨y.length, by simp, ys, ⟨hl, by simp⟩, by simp, rfl⟩

theorem ntCalls_eq_map {B : Type x} (rec : G.V → List A → B) (items : List (Item G.V A))
    (ys : List (List A)) :
    G.ntCalls rec items ys = (G.ntCalls Prod.mk items ys).map fun q => rec q.1 q.2 :=
  G.ntCalls_comp Prod.mk (fun q => rec q.1 q.2) items ys

theorem interleave_termWords {items : List (Item G.V A)} {ys ws : List (List A)}
    (h : G.termWords items ys = some ws) :
    interleave (items.map Item.slot) ws ((G.ntCalls Prod.mk items ys).map Prod.snd) = ys := by
  induction items generalizing ys ws with
  | nil => cases ys <;> simp_all [termWords, interleave]
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [termWords] at h
    | cons y ys =>
      cases i with
      | term acc =>
        by_cases hy : acc y = true
        · simp only [termWords, hy, ↓reduceIte] at h
          obtain ⟨ws', h', rfl⟩ := Option.map_eq_some_iff.mp h
          simp [Item.slot, interleave, ntCalls, ih h']
        · simp [termWords, hy] at h
      | nt v =>
        simp only [termWords] at h
        simp [Item.slot, interleave, ntCalls, ih h]

theorem length_termWords {items : List (Item G.V A)} {ys ws : List (List A)}
    (h : G.termWords items ys = some ws) : ys.length = items.length := by
  induction items generalizing ys ws with
  | nil => cases ys <;> simp_all [termWords]
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [termWords] at h
    | cons y ys =>
      cases i with
      | term acc =>
        by_cases hy : acc y = true
        · simp only [termWords, hy, ↓reduceIte] at h
          obtain ⟨ws', h', rfl⟩ := Option.map_eq_some_iff.mp h
          simp [ih h']
        · simp [termWords, hy] at h
      | nt v =>
        simp only [termWords] at h
        simp [ih h]

theorem derivesArgs_of {items : List (Item G.V A)} {ys ws : List (List A)}
    {ts : List (Tree S.Sym A)} (h : G.termWords items ys = some ws)
    (hts : List.Forall₂ (fun t q => G.Derives q.1 t) ts (G.ntCalls Prod.mk items ys)) :
    G.DerivesArgs items ws ts := by
  induction items generalizing ys ws ts with
  | nil =>
    cases ys with
    | nil =>
      simp only [termWords, Option.some.injEq] at h
      subst h
      simp only [ntCalls, List.forall₂_nil_right_iff] at hts
      subst hts
      exact .nil
    | cons y ys => simp [termWords] at h
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [termWords] at h
    | cons y ys =>
      cases i with
      | term acc =>
        by_cases hy : acc y = true
        · simp only [termWords, hy, ↓reduceIte] at h
          obtain ⟨ws', h', rfl⟩ := Option.map_eq_some_iff.mp h
          exact .term acc y hy (ih h' (by simpa [ntCalls] using hts))
        · simp [termWords, hy] at h
      | nt v =>
        simp only [termWords] at h
        simp only [ntCalls] at hts
        obtain ⟨t, ts', ht, hts', rfl⟩ := List.forall₂_cons_right_iff.mp hts
        exact .nt v t ht (ih h hts')

theorem of_derivesArgs {items : List (Item G.V A)} {ws : List (List A)}
    {ts : List (Tree S.Sym A)} (h : G.DerivesArgs items ws ts) :
    G.termWords items (interleave (items.map Item.slot) ws (ts.map (Tree.yield S))) = some ws ∧
      List.Forall₂ (fun t q => G.Derives q.1 t ∧ t.yield S = q.2) ts
        (G.ntCalls Prod.mk items
          (interleave (items.map Item.slot) ws (ts.map (Tree.yield S)))) := by
  induction items generalizing ws ts with
  | nil =>
    cases h
    simp [termWords, interleave, ntCalls]
  | cons i items ih =>
    cases h with
    | term acc y hy h' =>
      obtain ⟨h1, h2⟩ := ih h'
      simp [Item.slot, interleave, termWords, hy, h1, ntCalls, h2]
    | nt v t ht h' =>
      obtain ⟨h1, h2⟩ := ih h'
      simp only [List.map_cons, Item.slot, interleave, termWords, h1, ntCalls, true_and]
      exact List.Forall₂.cons ⟨ht, rfl⟩ h2

/-- Every candidate is derivable, with the given yield. -/
theorem derives_of_mem_candidates {n : ℕ} {v : G.V} {u : List A} {t : Tree S.Sym A}
    (ht : t ∈ G.candidates n v u) : G.Derives v t ∧ t.yield S = u := by
  induction n generalizing v u t with
  | zero => simp [candidates] at ht
  | succ n ih =>
    simp only [candidates, List.mem_flatMap] at ht
    obtain ⟨p, hp, ys, hys, ht⟩ := ht
    by_cases hg : p.guard ys = true
    swap
    · simp [hg] at ht
    simp only [hg, ↓reduceIte] at ht
    rw [matchArgs_eq] at ht
    cases hw : G.termWords p.items ys with
    | none => simp [hw] at ht
    | some ws =>
      simp only [hw, Option.map_some, Option.getD_some, List.map_map, List.mem_map,
        Function.comp_apply] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      rw [mem_cart, G.ntCalls_eq_map, List.forall₂_map_right_iff] at hts
      have hts' : List.Forall₂ (fun t q => G.Derives q.1 t ∧ t.yield S = q.2) ts
          (G.ntCalls Prod.mk p.items ys) := hts.imp fun t q h => ih h
      have hy : ts.map (Tree.yield S) = (G.ntCalls Prod.mk p.items ys).map Prod.snd :=
        map_eq_of_forall₂ hts'
      have hpieces : interleave (S.slots p.sym) ws (ts.map (Tree.yield S)) = ys := by
        rw [hy, ← p.sorts]
        exact G.interleave_termWords hw
      refine ⟨.node v p hp ws ts (G.derivesArgs_of hw (hts'.imp fun _ _ h => h.1)) ?_, ?_⟩
      · rw [hpieces]
        exact hg
      · rw [Tree.yield_node, hpieces]
        exact (mem_cuts.mp hys).2

theorem length_lt_of_productive {items : List (Item G.V A)} {ys ws : List (List A)}
    (h : G.termWords items ys = some ws)
    (hp : ∃ acc, Item.term acc ∈ items ∧ acc [] = false) :
    ∀ q ∈ G.ntCalls Prod.mk items ys, q.2.length < ys.flatten.length := by
  induction items generalizing ys ws with
  | nil => simp at hp
  | cons i items ih =>
    cases ys with
    | nil => cases i <;> simp [termWords] at h
    | cons y ys =>
      have hle : ∀ {its : List (Item G.V A)} {zs : List (List A)},
          ∀ q ∈ G.ntCalls Prod.mk its zs, q.2.length ≤ zs.flatten.length := by
        intro its zs
        induction its generalizing zs with
        | nil => simp [ntCalls]
        | cons j its ihj =>
          cases zs with
          | nil => cases j <;> simp [ntCalls]
          | cons z zs =>
            cases j with
            | term _ =>
              intro q hq
              have := ihj q (by simpa [ntCalls] using hq)
              simp only [List.flatten_cons, List.length_append]
              omega
            | nt w =>
              intro q hq
              simp only [ntCalls, List.mem_cons] at hq
              rcases hq with rfl | hq
              · simp
              · have := ihj q hq
                simp only [List.flatten_cons, List.length_append]
                omega
      have hne : ∀ {its : List (Item G.V A)} {zs ws' : List (List A)},
          G.termWords its zs = some ws' → (∃ acc, Item.term acc ∈ its ∧ acc [] = false) →
            zs.flatten ≠ [] := by
        intro its zs ws' hw hacc
        induction its generalizing zs ws' with
        | nil => simp at hacc
        | cons j its ihj =>
          cases zs with
          | nil => cases j <;> simp [termWords] at hw
          | cons z zs =>
            cases j with
            | term acc' =>
              by_cases hz : acc' z = true
              · simp only [termWords, hz, ↓reduceIte] at hw
                obtain ⟨ws'', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
                obtain ⟨acc, hmem, hacc⟩ := hacc
                rcases List.mem_cons.mp hmem with he | hmem
                · cases he
                  intro hnil
                  simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
                  rw [hnil.1] at hz
                  simp_all
                · intro hnil
                  simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
                  exact ihj hw' ⟨acc, hmem, hacc⟩ hnil.2
              · simp [termWords, hz] at hw
            | nt w =>
              simp only [termWords] at hw
              obtain ⟨acc, hmem, hacc⟩ := hacc
              rcases List.mem_cons.mp hmem with he | hmem
              · cases he
              · intro hnil
                simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
                exact ihj hw ⟨acc, hmem, hacc⟩ hnil.2
      cases i with
      | term acc' =>
        by_cases hy : acc' y = true
        · simp only [termWords, hy, ↓reduceIte] at h
          obtain ⟨ws', h', rfl⟩ := Option.map_eq_some_iff.mp h
          intro q hq
          simp only [ntCalls] at hq
          obtain ⟨acc, hmem, hacc⟩ := hp
          rcases List.mem_cons.mp hmem with he | hmem
          · cases he
            have hy0 : y ≠ [] := by
              rintro rfl
              simp_all
            have := hle q hq
            have : 0 < y.length := List.length_pos_iff.mpr hy0
            simp only [List.flatten_cons, List.length_append]
            omega
          · have := ih h' ⟨acc, hmem, hacc⟩ q hq
            simp only [List.flatten_cons, List.length_append]
            omega
        · simp [termWords, hy] at h
      | nt w =>
        simp only [termWords] at h
        obtain ⟨acc, hmem, hacc⟩ := hp
        rcases List.mem_cons.mp hmem with he | hmem
        · cases he
        · intro q hq
          simp only [ntCalls, List.mem_cons] at hq
          have hpos : 0 < ys.flatten.length :=
            List.length_pos_iff.mpr (hne h ⟨acc, hmem, hacc⟩)
          rcases hq with rfl | hq
          · simp only [List.flatten_cons, List.length_append]
            omega
          · have := ih h ⟨acc, hmem, hacc⟩ q hq
            simp only [List.flatten_cons, List.length_append]
            omega

private theorem forall₂_imp_mem₂ {α : Type*} {β : Type*} {R R' : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    (H : ∀ a b, a ∈ l₁ → b ∈ l₂ → R a b → R' a b) : List.Forall₂ R' l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (H _ _ (by simp) (by simp) hab)
      (ih fun a b ha hb => H a b (by simp [ha]) (by simp [hb]))

private theorem exists_of_forall₂ {α : Type*} {β : Type*} {R : α → β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, by simp [hb], h⟩

/-- A consuming grammar is productive. -/
theorem productive_of_consuming (hG : G.Consuming) : G.Productive := by
  intro v f ws ts hd t ht
  cases hd with
  | node _ p hp _ _ hargs hguard =>
    obtain ⟨h1, h2⟩ := G.of_derivesArgs hargs
    obtain ⟨q, hq, htq⟩ := exists_of_forall₂ h2 ht
    obtain ⟨acc, hacc, hacc0⟩ := hG v p hp ⟨q.1, G.mem_items_of_mem_ntCalls hq⟩
    have := G.length_lt_of_productive h1 ⟨acc, hacc, hacc0⟩ q hq
    rw [Tree.yield_node, ← p.sorts, htq.2]
    exact this

/-- Every derivable tree with a yield shorter than the fuel is a candidate. -/
theorem mem_candidates_of_derives (hG : G.Productive) {n : ℕ} {v : G.V} {t : Tree S.Sym A}
    (ht : G.Derives v t) (hn : (t.yield S).length < n) : t ∈ G.candidates n v (t.yield S) := by
  induction n generalizing v t with
  | zero => omega
  | succ n ih =>
    cases ht with
    | node _ p hp ws ts hargs hguard =>
      obtain ⟨h1, h2⟩ := G.of_derivesArgs hargs
      rw [p.sorts] at h1 h2
      set ys := interleave (S.slots p.sym) ws (ts.map (Tree.yield S)) with hys
      simp only [candidates, List.mem_flatMap]
      refine ⟨p, hp, ys, ?_, ?_⟩
      · rw [mem_cuts, Tree.yield_node, ← hys]
        exact ⟨G.length_termWords h1, rfl⟩
      · simp only [hguard, ↓reduceIte]
        rw [matchArgs_eq, h1]
        simp only [Option.map_some, Option.getD_some, List.map_map, List.mem_map,
          Function.comp_apply]
        refine ⟨ts, ?_, rfl⟩
        rw [mem_cart, G.ntCalls_eq_map, List.forall₂_map_right_iff]
        refine forall₂_imp_mem₂ h2 fun t q ht _ htq => ?_
        have hlt := hG v p.sym ws ts (.node v p hp ws ts hargs hguard) t ht
        rw [← htq.2]
        exact ih htq.1 (by omega)


theorem mem_candidates_iff (hG : G.Productive) {n : ℕ} {v : G.V} {u : List A} (hn : u.length < n)
    (t : Tree S.Sym A) : t ∈ G.candidates n v u ↔ G.Derives v t ∧ t.yield S = u := by
  refine ⟨G.derives_of_mem_candidates, fun ⟨hd, hy⟩ => ?_⟩
  have := G.mem_candidates_of_derives hG hd (n := n) (by rw [hy]; omega)
  rwa [hy] at this

/-- The productions of each nonterminal have distinct root symbols. -/
def Unambiguous : Prop :=
  ∀ v, ((G.prods v).map Production.sym).Nodup

theorem nodup_cuts (k : ℕ) (u : List A) : (cuts k u).Nodup := by
  induction k generalizing u with
  | zero => cases u <;> simp [cuts]
  | succ k ih =>
    rw [cuts, List.nodup_flatMap]
    refine ⟨fun i _ => (ih _).map List.cons_injective, ?_⟩
    refine List.nodup_range.imp_of_mem fun {i j} hi hj hij => ?_
    intro l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨a, _, rfl⟩ := hl
    obtain ⟨b, _, hb⟩ := hl'
    have := congrArg List.length (List.cons.inj hb).1
    simp only [List.length_take, List.mem_range] at this hi hj
    omega

theorem of_mem_matchArgs {n : ℕ} {items : List (Item G.V A)} {ys ws : List (List A)}
    {ts : List (Tree S.Sym A)} (h : (ws, ts) ∈ G.matchArgs (G.candidates n) items ys) :
    G.termWords items ys = some ws ∧
      List.Forall₂ (fun t q => G.Derives q.1 t ∧ t.yield S = q.2) ts
        (G.ntCalls Prod.mk items ys) := by
  rw [matchArgs_eq] at h
  cases hw : G.termWords items ys with
  | none => simp [hw] at h
  | some ws' =>
    simp only [hw, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨ts', hts, rfl, rfl⟩ := h
    rw [mem_cart, G.ntCalls_eq_map, List.forall₂_map_right_iff] at hts
    exact ⟨rfl, hts.imp fun t q h => G.derives_of_mem_candidates h⟩

theorem interleave_of_mem_matchArgs {n : ℕ} {p : Production S G.V} {ys ws : List (List A)}
    {ts : List (Tree S.Sym A)} (h : (ws, ts) ∈ G.matchArgs (G.candidates n) p.items ys) :
    interleave (S.slots p.sym) ws (ts.map (Tree.yield S)) = ys := by
  obtain ⟨hw, hts⟩ := G.of_mem_matchArgs h
  rw [map_eq_of_forall₂ hts, ← p.sorts]
  exact G.interleave_termWords hw

/-- For an unambiguous grammar, the candidates are distinct. -/
theorem nodup_candidates (hU : G.Unambiguous) (n : ℕ) (v : G.V) (u : List A) :
    (G.candidates n v u).Nodup := by
  induction n generalizing v u with
  | zero => simp [candidates]
  | succ n ih =>
    have hroot : ∀ p ∈ G.prods v, ∀ t ∈ (cuts p.items.length u).flatMap (fun ys =>
        if p.guard ys then (G.matchArgs (G.candidates n) p.items ys).map
          (fun r => Tree.node p.sym r.1 r.2) else []),
        ∃ ws ts, t = Tree.node p.sym ws ts := by
      intro p _ t ht
      simp only [List.mem_flatMap] at ht
      obtain ⟨ys, _, ht⟩ := ht
      split_ifs at ht
      · obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
        exact ⟨r.1, r.2, rfl⟩
      · simp at ht
    rw [candidates, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun ys _ => ?_, ?_⟩
      · split_ifs
        · refine List.Nodup.map (fun r r' hrr' => ?_) ?_
          · obtain ⟨-, h1, h2⟩ := Tree.node.inj hrr'
            exact Prod.ext h1 h2
          · rw [matchArgs_eq]
            cases G.termWords p.items ys with
            | none => simp
            | some ws =>
              simp only [Option.map_some, Option.getD_some]
              refine List.Nodup.map (fun a b hab => (Prod.mk.inj hab).2) (nodup_cart ?_)
              intro z hz
              rw [G.ntCalls_eq_map] at hz
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
              exact ih q.1 q.2
        · simp
      · refine (nodup_cuts _ _).imp fun {ys ys'} hne => ?_
        intro t ht ht'
        dsimp only at ht ht'
        split_ifs at ht ht'
        · obtain ⟨⟨ws, ts⟩, hr, rfl⟩ := List.mem_map.mp ht
          obtain ⟨⟨ws', ts'⟩, hr', he⟩ := List.mem_map.mp ht'
          obtain ⟨-, h1, h2⟩ := Tree.node.inj he
          have e1 := G.interleave_of_mem_matchArgs hr
          have e2 := G.interleave_of_mem_matchArgs hr'
          dsimp only at h1 h2
          subst h1 h2
          exact hne (e1.symm.trans e2)
        all_goals simp_all
    · refine (List.pairwise_map.mp (hU v)).imp_of_mem fun {p p'} hp hp' hne => ?_
      intro t ht ht'
      obtain ⟨ws, ts, rfl⟩ := hroot p hp t ht
      obtain ⟨ws', ts', he⟩ := hroot p' hp' _ ht'
      exact hne (Tree.node.inj he).1

end TreeGrammar

/-- **Algebraic dynamic programming problem.** -/
structure Problem (A : Type u) where
  /-- The signature. -/
  sig : Signature.{u, v} A
  /-- The tree grammar. -/
  grammar : TreeGrammar.{u, w, v} sig
  /-- The answer values. -/
  Ans : Type x
  /-- The evaluation algebra. -/
  alg : EvalAlgebra.{u, x, v} sig Ans

namespace Problem

/-- A solution of an instance. -/
def IsSolution (P : Problem.{u, v, w, x} A) (w : List A) (y : List P.Ans) : Prop :=
  ∃ l : List (Tree P.sig.Sym A), l.Nodup ∧ (∀ t, t ∈ l ↔ t ∈ P.grammar.searchSpace w) ∧
    y = P.alg.h (l.map P.alg.eval)

/-- **The yield parser solves the problem under Bellman's principle.** -/
theorem isSolution_solve (P : Problem.{u, v, w, x} A) (hG : P.grammar.Productive)
    (hU : P.grammar.Unambiguous) (hb : P.alg.SatisfiesBellman) (w : List A) :
    P.IsSolution w (P.grammar.solve P.alg (w.length + 1) P.grammar.start w) := by
  exact ⟨P.grammar.candidates (w.length + 1) P.grammar.start w,
    P.grammar.nodup_candidates hU _ _ _, P.grammar.mem_candidates_iff hG (by omega),
    P.grammar.solve_eq hb _ _ _⟩

end Problem

namespace EvalAlgebra

variable {S : Signature A} {Ans : Type w}

/-- An objective that returns its argument satisfies Bellman's principle. -/
theorem satisfiesBellman_of_h_eq_id (alg : EvalAlgebra S Ans) (hh : ∀ z, alg.h z = z) :
    alg.SatisfiesBellman := by
  have h : alg.h = id := funext hh
  exact ⟨fun f ws zs _ _ => by simp [h], fun z z' => by simp [h]⟩

variable (S) in
/-- **Enumeration algebra.** -/
def enum : EvalAlgebra S (Tree S.Sym A) where
  interp f ws ts := .node f ws ts
  h z := z

mutual
theorem eval_enum : ∀ t : Tree S.Sym A, (enum S).eval t = t
  | .node f ws ts => by
    simp only [eval, evals_enum ts]
    rfl
theorem evals_enum : ∀ ts : List (Tree S.Sym A), (enum S).evals ts = ts
  | [] => rfl
  | t :: ts => by simp only [evals, eval_enum t, evals_enum ts]
end

variable (S) in
/-- **Counting algebra.** -/
def count : EvalAlgebra S ℕ where
  interp _ _ xs := xs.prod
  h z := if z = [] then [] else [z.sum]

mutual
theorem eval_count : ∀ t : Tree S.Sym A, (count S).eval t = 1
  | .node f ws ts => by
    simp only [eval, evals_count ts]
    simp [count]
theorem evals_count : ∀ ts : List (Tree S.Sym A), (count S).evals ts = ts.map fun _ => 1
  | [] => rfl
  | t :: ts => by simp only [evals, eval_count t, evals_count ts, List.map_cons]
end

/-- **The counting algebra satisfies Bellman's principle.** -/
theorem satisfiesBellman_count : (count S).SatisfiesBellman := by
  refine ⟨fun f ws zs _ _ => ?_, fun z z' => ?_⟩
  · simp only [count]
    by_cases hz : [] ∈ zs
    · have h1 : cart zs = [] := cart_eq_nil_iff.mpr hz
      have h2 : cart (zs.map fun z => if z = [] then [] else [z.sum]) = [] :=
        cart_eq_nil_iff.mpr (List.mem_map.mpr ⟨[], hz, by simp⟩)
      simp [h1, h2]
    · have h1 : (zs.map fun z => if z = [] then [] else [z.sum]) =
          (zs.map List.sum).map fun b => [b] := by
        rw [List.map_map]
        refine List.map_congr_left fun z hz' => ?_
        have : z ≠ [] := fun he => hz (he ▸ hz')
        simp [this]
      have h2 : cart zs ≠ [] := fun he => hz (cart_eq_nil_iff.mp he)
      rw [h1, cart_map_singleton]
      simp [h2, sum_map_prod_cart]
  · simp only [count]
    by_cases hz : z = [] <;> by_cases hz' : z' = [] <;> simp [hz, hz']

/-- The counting algebra counts: the objective applied to the values of a list of trees is the
singleton of its length, or the empty list for the empty list. -/
theorem h_count_map (l : List (Tree S.Sym A)) :
    (count S).h (l.map (count S).eval) = if l = [] then [] else [l.length] := by
  have : l.map (count S).eval = l.map fun _ => 1 := List.map_congr_left fun t _ => eval_count t
  rw [this]
  by_cases hl : l = [] <;> simp [count, hl]

/-- **Maximization algebra.** -/
def maximize {Ans : Type w} [LinearOrder Ans] (interp : S.Sym → List (List A) → List Ans → Ans) :
    EvalAlgebra S Ans where
  interp := interp
  h z := z.max?.toList

private theorem exists_maxima {Ans : Type w} [LinearOrder Ans] (zs : List (List Ans))
    (hz : [] ∉ zs) :
    ∃ ms : List Ans, zs.map (fun z => z.max?.toList) = ms.map (fun b => [b]) ∧
      List.Forall₂ (fun m z => z.max? = some m) ms zs := by
  induction zs with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons z zs ih =>
    have hz0 : z.max? ≠ none := by
      rw [Ne, List.max?_eq_none_iff]
      rintro rfl
      exact hz (List.mem_cons_self ..)
    obtain ⟨ms, h1, h2⟩ := ih (fun h => hz (List.mem_cons_of_mem _ h))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hz0
    exact ⟨m :: ms, by simp [hm, h1], .cons hm h2⟩

private theorem forall₂_le_of_max? {Ans : Type w} [LinearOrder Ans] {xs ms : List Ans}
    {zs : List (List Ans)} (h1 : List.Forall₂ (· ∈ ·) xs zs)
    (h2 : List.Forall₂ (fun m z => z.max? = some m) ms zs) : List.Forall₂ (· ≤ ·) xs ms := by
  induction h1 generalizing ms with
  | nil => cases h2; exact .nil
  | cons hx _ ih =>
    cases h2 with
    | cons hm h2' => exact .cons ((List.max?_eq_some_iff.mp hm).2 _ hx) (ih h2')

private theorem forall₂_mem_of_max? {Ans : Type w} [LinearOrder Ans] {ms : List Ans}
    {zs : List (List Ans)} (h : List.Forall₂ (fun m z => z.max? = some m) ms zs) :
    List.Forall₂ (· ∈ ·) ms zs := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (List.max?_mem hm) ih

private theorem max?_append_eq {Ans : Type w} [LinearOrder Ans] (z z' : List Ans) :
    (z ++ z').max? = (z.max?.toList ++ z'.max?.toList).max? := by
  cases hz : z.max? with
  | none =>
    rw [List.max?_eq_none_iff] at hz
    subst hz
    cases hz' : z'.max? with
    | none => simpa using hz'
    | some m' => simpa [List.max?_singleton] using hz'
  | some m =>
    cases hz' : z'.max? with
    | none =>
      rw [List.max?_eq_none_iff] at hz'
      subst hz'
      simpa [List.max?_singleton] using hz
    | some m' =>
      have e : ([m] ++ [m']).max? = some (max m m') := by
        rw [List.max?_eq_some_iff]
        refine ⟨?_, ?_⟩
        · rcases le_total m m' with h | h
          · simp [max_eq_right h]
          · simp [max_eq_left h]
        · intro b hb
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hb
          rcases hb with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
      simp only [Option.toList_some]
      rw [e, List.max?_eq_some_iff]
      obtain ⟨hm1, hm2⟩ := List.max?_eq_some_iff.mp hz
      obtain ⟨hm1', hm2'⟩ := List.max?_eq_some_iff.mp hz'
      refine ⟨?_, fun b hb => ?_⟩
      · rcases le_total m m' with h | h
        · rw [max_eq_right h]
          exact List.mem_append_right _ hm1'
        · rw [max_eq_left h]
          exact List.mem_append_left _ hm1
      · rcases List.mem_append.mp hb with hb | hb
        · exact le_trans (hm2 b hb) (le_max_left _ _)
        · exact le_trans (hm2' b hb) (le_max_right _ _)

/-- **A maximization algebra with monotone functions satisfies Bellman's principle.** -/
theorem satisfiesBellman_maximize {Ans : Type w} [LinearOrder Ans]
    (interp : S.Sym → List (List A) → List Ans → Ans)
    (hmono : ∀ f ws xs ys, List.Forall₂ (· ≤ ·) xs ys → interp f ws xs ≤ interp f ws ys) :
    (maximize interp).SatisfiesBellman := by
  refine ⟨fun f ws zs _ _ => ?_, fun z z' => ?_⟩
  · simp only [maximize]
    by_cases hz : [] ∈ zs
    · have h1 : cart zs = [] := cart_eq_nil_iff.mpr hz
      have h2 : cart (zs.map fun z => z.max?.toList) = [] :=
        cart_eq_nil_iff.mpr (List.mem_map.mpr ⟨[], hz, by simp⟩)
      simp [h1, h2]
    · obtain ⟨ms, h1, h2⟩ := exists_maxima zs hz
      rw [h1, cart_map_singleton]
      have hmem : ms ∈ cart zs := mem_cart.mpr (forall₂_mem_of_max? h2)
      have : ((cart zs).map (interp f ws)).max? = some (interp f ws ms) := by
        rw [List.max?_eq_some_iff]
        refine ⟨List.mem_map_of_mem hmem, fun b hb => ?_⟩
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hb
        exact hmono f ws xs ms (forall₂_le_of_max? (mem_cart.mp hxs) h2)
      simp [this]
  · simp only [maximize]
    rw [max?_append_eq]

end EvalAlgebra

namespace TreeGrammar

variable {S : Signature A}

/-- **The counting algebra returns the size of the search space.** -/
theorem solve_count (G : TreeGrammar S) (hG : G.Productive) (hU : G.Unambiguous) (w : List A) :
    G.solve (EvalAlgebra.count S) (w.length + 1) G.start w =
      if G.searchSpace w = ∅ then [] else [(G.searchSpace w).ncard] := by
  classical
  have hset : G.searchSpace w = ((G.candidates (w.length + 1) G.start w).toFinset : Set _) := by
    ext t
    rw [List.coe_toFinset]
    exact (G.mem_candidates_iff hG (by omega) t).symm
  rw [G.solve_eq EvalAlgebra.satisfiesBellman_count, EvalAlgebra.h_count_map, hset,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup (G.nodup_candidates hU _ _ _)]
  by_cases hl : G.candidates (w.length + 1) G.start w = []
  · simp [hl]
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hl
    have hne : ((G.candidates (w.length + 1) G.start w).toFinset : Set (Tree S.Sym A)) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨t, by simpa using ht⟩
    simp only [hl, hne, ↓reduceIte]

/-- **The enumeration algebra returns the candidates (algebraic dynamic programming).** -/
theorem solve_enum (G : TreeGrammar S) (n : ℕ) (v : G.V) (u : List A) :
    G.solve (EvalAlgebra.enum S) n v u = G.candidates n v u := by
  rw [G.solve_eq (EvalAlgebra.satisfiesBellman_of_h_eq_id _ fun _ => rfl)]
  change (G.candidates n v u).map (EvalAlgebra.enum S).eval = _
  rw [List.map_congr_left fun t _ => EvalAlgebra.eval_enum t, List.map_id']

end TreeGrammar

namespace TreeGrammar

variable {S : Signature A}

theorem mem_alternatives {Ans : Type x} (G : TreeGrammar S) (alg : EvalAlgebra S Ans)
    (rec : G.V → List A → List Ans) (v : G.V) (u : List A) (b : Ans) :
    b ∈ (G.prods v).flatMap (fun p => (cuts p.items.length u).flatMap fun ys =>
      if p.guard ys then (G.matchArgs rec p.items ys).map fun r => alg.interp p.sym r.1 r.2
      else []) ↔
    ∃ p ∈ G.prods v, ∃ ys : List (List A), ys.length = p.items.length ∧ ys.flatten = u ∧
      p.guard ys = true ∧ ∃ ws, G.termWords p.items ys = some ws ∧
        ∃ xs ∈ cart (G.ntCalls rec p.items ys), b = alg.interp p.sym ws xs := by
  simp only [List.mem_flatMap, mem_cuts]
  constructor
  · rintro ⟨p, hp, ys, ⟨hl, hf⟩, hb⟩
    split_ifs at hb with hg
    · rw [matchArgs_eq] at hb
      cases hw : G.termWords p.items ys with
      | none => simp [hw] at hb
      | some ws =>
        simp only [hw, Option.map_some, Option.getD_some, List.map_map, List.mem_map,
          Function.comp_apply] at hb
        obtain ⟨xs, hxs, rfl⟩ := hb
        exact ⟨p, hp, ys, hl, hf, hg, ws, hw, xs, hxs, rfl⟩
    · simp at hb
  · rintro ⟨p, hp, ys, hl, hf, hg, ws, hw, xs, hxs, rfl⟩
    refine ⟨p, hp, ys, ⟨hl, hf⟩, ?_⟩
    simp only [hg, ↓reduceIte]
    rw [matchArgs_eq, hw]
    simp only [Option.map_some, Option.getD_some, List.map_map, List.mem_map,
      Function.comp_apply]
    exact ⟨xs, hxs, rfl⟩

end TreeGrammar

/-! ### The Nussinov recursion as an algebraic dynamic programming problem -/

/-- Function symbols of the Nussinov grammar. -/
inductive NussinovSym where
  /-- The empty structure. -/
  | nil
  /-- An unpaired first base. -/
  | skip
  /-- A first base paired with a later base. -/
  | pair
  deriving DecidableEq

/-- **Signature of the Nussinov recursion (algebraic dynamic programming).** -/
abbrev nussinovSig (B : Type u) : Signature B where
  Sym := NussinovSym
  slots
    | .nil => [.term]
    | .skip => [.term, .ans]
    | .pair => [.term, .ans, .term, .ans]

/-- The terminal parser of one base. -/
def single {B : Type u} (y : List B) : Bool := y.length == 1

/-- The syntactic predicate of `pair`: complementary bases enclosing at least `m` positions. -/
def pairGuard {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    List (List B) → Bool
  | [[a], y, [b], _] => decide (pair a b) && decide (m ≤ y.length)
  | _ => false

/-- **Tree grammar of the Nussinov recursion (algebraic dynamic programming).** -/
def nussinovGrammar {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    TreeGrammar.{u, 0, 0} (nussinovSig B) where
  V := Unit
  start := ()
  prods _ :=
    [⟨NussinovSym.nil, [.term List.isEmpty], fun _ => true, rfl⟩,
     ⟨NussinovSym.skip, [.term single, .nt ()], fun _ => true, rfl⟩,
     ⟨NussinovSym.pair, [.term single, .nt (), .term single, .nt ()], pairGuard pair m, rfl⟩]

/-- **Base-pair maximization algebra (algebraic dynamic programming).** -/
def bpmax (B : Type u) : EvalAlgebra (nussinovSig B) ℕ :=
  EvalAlgebra.maximize fun f _ xs =>
    match f, xs with
    | NussinovSym.nil, _ => 0
    | NussinovSym.skip, [x] => x
    | NussinovSym.pair, [x, y] => 1 + x + y
    | _, _ => 0

section NussinovProof

open Cslib.Bioinformatics.RNA.Nussinov

private theorem le_listMax' (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem listMax_mem' (l : List ℕ) : listMax l = 0 ∨ listMax l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    change max a (listMax l) = 0 ∨ max a (listMax l) ∈ a :: l
    by_cases h : listMax l ≤ a
    · exact Or.inr (by simp [max_eq_left h])
    · rw [max_eq_right (by omega)]
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem mem_nussinov_alternatives {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m n : ℕ) (ih : ∀ u : List B, u.length < n →
      (nussinovGrammar pair m).solve (bpmax B) n () u = [nussinov pair m u])
    (u : List B) (hu : u.length < n + 1) (b : ℕ) :
    b ∈ ((nussinovGrammar pair m).prods ()).flatMap (fun p =>
      (TreeGrammar.cuts p.items.length u).flatMap fun ys =>
        if p.guard ys then
          ((nussinovGrammar pair m).matchArgs ((nussinovGrammar pair m).solve (bpmax B) n)
            p.items ys).map fun r => (bpmax B).interp p.sym r.1 r.2
        else []) ↔
    (u = [] ∧ b = 0) ∨ (∃ a rest, u = a :: rest ∧ b = nussinov pair m rest) ∨
      (∃ a rest, ∃ k : Fin rest.length, u = a :: rest ∧ m ≤ k.val ∧ pair a rest[k] ∧
        b = 1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))) := by
  refine (TreeGrammar.mem_alternatives (nussinovGrammar pair m) (bpmax B)
    ((nussinovGrammar pair m).solve (bpmax B) n) () u b).trans ?_
  constructor
  · rintro ⟨p, hp, ys, hl, hf, hg, ws, hw, xs, hxs, rfl⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y0, rfl⟩ := List.length_eq_one_iff.mp (hl.trans rfl)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      simp only [TreeGrammar.termWords] at hw
      by_cases h0 : y0.isEmpty = true
      · simp only [List.isEmpty_iff] at h0
        subst h0
        exact Or.inl ⟨rfl, rfl⟩
      · simp [h0] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨y0, y1, rfl⟩ := List.length_eq_two.mp (hl.trans rfl)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      by_cases h0 : single y0 = true
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h0)
        simp only [TreeGrammar.termWords, h0, ↓reduceIte, Option.map_some,
          Option.some.injEq] at hw
        subst hw
        have hlen : y1.length < n := by simp at hu; omega
        simp only [TreeGrammar.ntCalls, ih y1 hlen] at hxs
        simp only [cart, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.append_nil, List.mem_singleton] at hxs
        subst hxs
        exact Or.inr (Or.inl ⟨a, y1, rfl, rfl⟩)
      · simp [TreeGrammar.termWords, h0] at hw
    rcases List.mem_cons.mp hp with rfl | hp
    · have hl4 : ys.length = 4 := hl
      obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ y0 y1 y2 y3, ys = [y0, y1, y2, y3] := by
        rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, ys⟩⟩⟩⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hl4 <;> try omega
        exact ⟨y0, y1, y2, y3, rfl⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
      subst hf
      by_cases h0 : single y0 = true
      · by_cases h2 : single y2 = true
        · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h0)
          obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (by simpa [single] using h2)
          simp only [TreeGrammar.termWords, h0, h2, ↓reduceIte, Option.map_some,
            Option.some.injEq] at hw
          subst hw
          simp only [pairGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
          have hlen1 : y1.length < n := by simp at hu; omega
          have hlen3 : y3.length < n := by simp at hu; omega
          simp only [TreeGrammar.ntCalls, ih y1 hlen1, ih y3 hlen3] at hxs
          simp only [cart, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
            List.append_nil, List.mem_singleton] at hxs
          subst hxs
          refine Or.inr (Or.inr ⟨a, y1 ++ c :: y3, ⟨y1.length, by simp⟩, rfl, hg.2, ?_, ?_⟩)
          · simpa using hg.1
          · simp [bpmax, EvalAlgebra.maximize]
        · simp [TreeGrammar.termWords, h0, h2] at hw
      · simp [TreeGrammar.termWords, h0] at hw
    cases hp
  · rintro (⟨rfl, rfl⟩ | ⟨a, rest, rfl, rfl⟩ | ⟨a, rest, k, rfl, hk, hpk, rfl⟩)
    · exact ⟨_, List.mem_cons_self .., [[]], rfl, rfl, rfl, [[]], rfl, [], by simp [cart,
        TreeGrammar.ntCalls], rfl⟩
    · have hlen : rest.length < n := by simp at hu; omega
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), [[a], rest], rfl, by simp, rfl,
        [[a]], by simp [TreeGrammar.termWords, single], [nussinov pair m rest], ?_, rfl⟩
      simp [TreeGrammar.ntCalls, ih rest hlen, cart]
    · have hk' := k.isLt
      have hlen1 : (rest.take k.val).length < n := by simp at hu ⊢; omega
      have hlen3 : (rest.drop (k.val + 1)).length < n := by simp at hu ⊢; omega
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        [[a], rest.take k.val, [rest[k]], rest.drop (k.val + 1)], rfl, ?_, ?_,
        [[a], [rest[k]]], by simp [TreeGrammar.termWords, single],
        [nussinov pair m (rest.take k.val), nussinov pair m (rest.drop (k.val + 1))], ?_, ?_⟩
      · simp
      · have hkl : m ≤ (rest.take k.val).length := by simp; omega
        simp only [pairGuard, hpk, hkl, decide_true, Bool.and_self]
      · simp [TreeGrammar.ntCalls, ih _ hlen1, ih _ hlen3, cart]
      · simp [bpmax, EvalAlgebra.maximize]

theorem solve_nussinov_lt {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (n : ℕ) : ∀ u : List B, u.length < n →
      (nussinovGrammar pair m).solve (bpmax B) n () u = [nussinov pair m u] := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    intro u hu
    have hmem := mem_nussinov_alternatives pair m n ih u hu
    change (List.flatMap _ _).max?.toList = _
    suffices h : (List.flatMap _ _).max? = some (nussinov pair m u) by
      rw [h]
      rfl
    rw [List.max?_eq_some_iff]
    refine ⟨(hmem _).mpr ?_, fun b hb => ?_⟩
    · cases u with
      | nil => exact Or.inl ⟨rfl, by simp [nussinov]⟩
      | cons a rest =>
        rw [nussinov]
        set M := listMax ((List.finRange rest.length).map fun k =>
          if m ≤ k.val ∧ pair a rest[k] then
            1 + nussinov pair m (rest.take k.val) + nussinov pair m (rest.drop (k.val + 1))
          else 0) with hM
        by_cases hle : M ≤ nussinov pair m rest
        · exact Or.inr (Or.inl ⟨a, rest, rfl, by rw [max_eq_left hle]⟩)
        · rcases listMax_mem' _ with h0 | hin
          · rw [← hM] at h0
            omega
          · rw [← hM] at hin
            obtain ⟨k, -, hk⟩ := List.mem_map.mp hin
            by_cases hc : m ≤ k.val ∧ pair a rest[k]
            · simp only [hc, and_self, ↓reduceIte] at hk
              refine Or.inr (Or.inr ⟨a, rest, k, rfl, hc.1, hc.2, ?_⟩)
              rw [max_eq_right (by omega), ← hk]
            · simp only [hc, ↓reduceIte] at hk
              omega
    · rcases (hmem b).mp hb with ⟨rfl, rfl⟩ | ⟨a, rest, rfl, rfl⟩ | ⟨a, rest, k, rfl, hk, hp, rfl⟩
      · exact Nat.zero_le _
      · rw [nussinov]
        exact le_max_left _ _
      · rw [nussinov]
        refine le_trans ?_ (le_max_right _ _)
        apply le_listMax'
        exact List.mem_map.mpr ⟨k, List.mem_finRange k, by simp only [hk, hp, and_self, ↓reduceIte]⟩

/-- **Base-pair maximization on the Nussinov grammar computes the Nussinov recursion.** -/
theorem solve_nussinov {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (w : List B) :
    (nussinovGrammar pair m).solve (bpmax B) (w.length + 1) () w = [nussinov pair m w] :=
  solve_nussinov_lt pair m _ w (by omega)

theorem nussinovGrammar_consuming {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m : ℕ) : (nussinovGrammar pair m).Consuming := by
  intro v p hp hnt
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨w, hw⟩ := hnt
    rcases List.mem_cons.mp hw with h | h
    · cases h
    · cases h
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨single, List.mem_cons_self .., rfl⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨single, List.mem_cons_self .., rfl⟩
  cases hp

theorem nussinovGrammar_unambiguous {B : Type u} (pair : B → B → Prop) [DecidableRel pair]
    (m : ℕ) : (nussinovGrammar pair m).Unambiguous := fun _ => by
  simp [nussinovGrammar]

theorem satisfiesBellman_bpmax (B : Type u) : (bpmax B).SatisfiesBellman := by
  apply EvalAlgebra.satisfiesBellman_maximize
  intro f ws xs ys h
  cases f with
  | nil => exact le_rfl
  | skip =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact h1
      · exact le_rfl
  | pair =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact le_rfl
      · rcases h with _ | ⟨h3, h⟩
        · exact Nat.add_le_add (Nat.add_le_add_left h1 1) h2
        · exact le_rfl

/-- **Base-pair maximization problem of the Nussinov grammar (algebraic dynamic programming).** -/
def nussinovProblem {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ) :
    Problem.{u, 0, 0, 0} B where
  sig := nussinovSig B
  grammar := nussinovGrammar pair m
  Ans := ℕ
  alg := bpmax B

/-- **The Nussinov value solves the base-pair maximization problem (algebraic dynamic
programming).** -/
theorem isSolution_nussinov {B : Type u} (pair : B → B → Prop) [DecidableRel pair] (m : ℕ)
    (w : List B) : (nussinovProblem pair m).IsSolution w ([nussinov pair m w] : List ℕ) := by
  have h := (nussinovProblem pair m).isSolution_solve
    ((nussinovGrammar pair m).productive_of_consuming (nussinovGrammar_consuming pair m))
    (nussinovGrammar_unambiguous pair m) (satisfiesBellman_bpmax B) w
  exact (solve_nussinov pair m w) ▸ h

end NussinovProof

end Cslib.Bioinformatics.ADP
