/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoWayNA.Parikh
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Finite binary descriptions of two-way Parikh automata

Each shared-table entry stores one vector with a sign bit and binary magnitude per coordinate;
edges refer to entries by number. An entry may be unused, and distinct entries may store the
same vector. Complexity statements use the length of this explicit encoding, not a formula in
the number of distinct used vectors. Injectivity does not establish equivalence of size measures.
State flags are explicit and existential variables are listed individually. The terminal test is a
prefix stream of fixed-arity syntax tokens, including a primitive doubling token. Thus grouping
syntax into a deeply nested term does not repeatedly frame or duplicate whole subterms.
List and tuple framing use `MetaMathlibExt.BitstringEncoding` at fixed nesting depths.

Source: Filiot, Guha and Mazzocchi, *Two-Way Parikh Automata*, §2, pp. 4–5 and footnote 5,
<https://arxiv.org/abs/1907.09362v1>.
-/

@[expose] public section

namespace Cslib.Automata.TwoWayParikh

open MetaMathlibExt.BitstringEncoding

/-- A prefix syntax token; the arity of each tag is fixed. Only variable tokens use a payload. -/
abbrev Token := ℕ × ℕ

def Term.tokens : Term → List Token
  | .zero => [(0, 0)]
  | .one => [(1, 0)]
  | .var i => [(2, i)]
  | .add t u => (3, 0) :: t.tokens ++ u.tokens
  | .twice t => (4, 0) :: t.tokens

def Formula.tokens : Formula → List Token
  | .le t u => (5, 0) :: t.tokens ++ u.tokens
  | .neg f => (6, 0) :: f.tokens
  | .conj f g => (7, 0) :: f.tokens ++ g.tokens
  | .disj f g => (8, 0) :: f.tokens ++ g.tokens

/-- The number coding a symbol: `left` has code $0$, `right` has code $1$ and the letter $a$ has
code $a + 2$, so the markers and the ordinary letters get distinct codes. -/
def Symbol.code : Symbol → ℕ
  | .left => 0
  | .right => 1
  | .letter a => a + 2

/-- Sign and binary magnitude payload of a vector entry. -/
def signMagnitude (z : ℤ) : Bool × ℕ := (decide (z < 0), z.natAbs)

/-- The bit string of a machine: `bitEncode` of the tuple of its alphabet size, its states as their
four flags (`readsRight`, `initial`, `halting`, `final`), its dimension in unary (that many copies
of `true`), its weight table with each entry given by its sign and magnitude (`signMagnitude`), its
edges as their `source`, symbol code (`Symbol.code`), `target` and `weight`, its number of witnesses
in unary, and the tokens of its test formula. The unary dimension and witness count keep the arities
from being succinct exponentially large dimensions; all coordinate values remain binary. -/
def Machine.encode (m : Machine) : List Bool :=
  bitEncode (m.alphabet, m.states.map (fun q => (q.readsRight, q.initial, q.halting, q.final)),
    List.replicate m.dimension true, m.weights.map (List.map signMagnitude),
    m.edges.map (fun e => (e.source, e.symbol.code, e.target, e.weight)),
    List.replicate m.witnesses true, m.test.tokens)

/-- Two machine descriptions are framed separately, both using the same code as a single input. -/
def Machine.encodePair (p : Machine × Machine) : List Bool :=
  bitEncode (p.1.encode, p.2.encode)

private theorem tokens_cancel {t u : Term} {x y : List Token}
    (h : t.tokens ++ x = u.tokens ++ y) : t = u ∧ x = y := by
  induction t generalizing u x y with
  | zero => cases u <;> simp_all [Term.tokens]
  | one => cases u <;> simp_all [Term.tokens]
  | var i => cases u <;> simp_all [Term.tokens]
  | twice t ih =>
    cases u <;> try solve | simp [Term.tokens] at h
    rename_i t'
    have h' : t.tokens ++ x = t'.tokens ++ y := by simpa [Term.tokens] using h
    obtain ⟨rfl, rfl⟩ := ih h'
    exact ⟨rfl, rfl⟩
  | add t v ih jh =>
    cases u <;> try solve | simp [Term.tokens] at h
    rename_i t' v'
    have h' : t.tokens ++ (v.tokens ++ x) = t'.tokens ++ (v'.tokens ++ y) := by
      simpa [Term.tokens, List.append_assoc] using h
    obtain ⟨rfl, hrest⟩ := ih h'
    obtain ⟨rfl, rfl⟩ := jh hrest
    exact ⟨rfl, rfl⟩

private theorem formula_cancel {f g : Formula} {x y : List Token}
    (h : f.tokens ++ x = g.tokens ++ y) : f = g ∧ x = y := by
  induction f generalizing g x y with
  | le t v =>
    cases g <;> try solve | simp [Formula.tokens] at h
    rename_i t' v'
    have h' : t.tokens ++ (v.tokens ++ x) = t'.tokens ++ (v'.tokens ++ y) := by
      simpa [Formula.tokens, List.append_assoc] using h
    obtain ⟨rfl, hrest⟩ := tokens_cancel h'
    obtain ⟨rfl, rfl⟩ := tokens_cancel hrest
    exact ⟨rfl, rfl⟩
  | neg f ih =>
    cases g <;> try solve | simp [Formula.tokens] at h
    rename_i f'
    have h' : f.tokens ++ x = f'.tokens ++ y := by simpa [Formula.tokens] using h
    obtain ⟨rfl, rfl⟩ := ih h'
    exact ⟨rfl, rfl⟩
  | conj f₁ f₂ ih jh | disj f₁ f₂ ih jh =>
    cases g <;> try solve | simp [Formula.tokens] at h
    rename_i g₁ g₂
    have h' : f₁.tokens ++ (f₂.tokens ++ x) = g₁.tokens ++ (g₂.tokens ++ y) := by
      simpa [Formula.tokens, List.append_assoc] using h
    obtain ⟨rfl, hrest⟩ := ih h'
    obtain ⟨rfl, rfl⟩ := jh hrest
    exact ⟨rfl, rfl⟩

/-- Prefix syntax tokens uniquely determine the terminal formula. -/
theorem Formula.tokens_injective : Function.Injective Formula.tokens := by
  intro f g h
  exact (formula_cancel (x := []) (y := []) (by simpa using h)).1

private theorem bit_inj {α : Type*} [MetaMathlibExt.BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) := by
  intro a b h
  simpa only [bitDecode_bitEncode, Option.some.injEq] using congrArg (bitDecode (α := α)) h

private theorem map_inj {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨hxy, ht⟩ := List.cons.inj h
      rw [hf hxy, ih ht]

private theorem sign_inj : Function.Injective signMagnitude := by
  rintro (x | x) (y | y) h <;> simp_all [signMagnitude] <;> omega

private theorem symbol_inj : Function.Injective Symbol.code := by
  rintro (⟨⟩ | a | ⟨⟩) (⟨⟩ | b | ⟨⟩) h <;> simp_all [Symbol.code]

/-- Finite descriptions cannot collide under the binary machine encoding. -/
theorem Machine.encode_injective : Function.Injective Machine.encode := by
  rintro ⟨a, s, d, v, es, b, f⟩ ⟨a', s', d', v', es', b', f'⟩ h
  have fields := bit_inj h
  simp only [Prod.mk.injEq] at fields
  obtain ⟨ha, hs, hd, hv, he, hb, hf⟩ := fields
  have hs' : s = s' := map_inj (f := fun q : State => (q.readsRight, q.initial, q.halting, q.final))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simpa using h) hs
  have he' : es = es' := map_inj
    (f := fun e : Edge => (e.source, e.symbol.code, e.target, e.weight))
    (by
      rintro ⟨p, l, q, w⟩ ⟨p', l', q', w'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hl, rfl, rfl⟩ := h
      rw [symbol_inj hl]) he
  have hd' : d = d' := by simpa using congrArg List.length hd
  have hb' : b = b' := by simpa using congrArg List.length hb
  have hv' : v = v' := map_inj (map_inj sign_inj) hv
  cases ha; cases hs'; cases hd'; cases hv'; cases he'; cases hb'; cases Formula.tokens_injective hf
  rfl

/-- A doubling adds one token: the token list of `twice` $t$ has length $n + 1$, where $n$ is the
length of the token list of $t$. -/
theorem Term.tokens_twice_length (t : Term) : (twice t).tokens.length = t.tokens.length + 1 := rfl

end Cslib.Automata.TwoWayParikh
