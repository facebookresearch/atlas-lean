/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.PiCalculus.Basic
public import CSLibExt.Logics.LinearLogic.CLL.SecondOrder
public import Mathlib.Data.Finmap

/-!
# Second-order Classical Processes: syntax and typing

Wadler's full CP calculus, including exponential clients and servers and impredicative
propositional input and output (Figure 1 of *Propositions as Sessions*, JFP 2014).
Unlike the multiplicative-additive syntax in `ClassicalProcesses.Typing`, cut annotations
and communication payloads use the second-order propositions of classical linear logic.

Channel binders are locally nameless: terms use de Bruijn indices for bound channels and
natural numbers for free channels. The named formation operations close a free name over
exactly its scope, so choosing another fresh name to write an inference rule does not change
its binders. The type variable bound by type input is a separate de Bruijn index in every
proposition that occurs under that input. Weakening and contraction are implicit, as in the
source: they change the environment and, in the case of contraction, identify free names,
but do not add a process constructor.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.ClassicalProcesses.SecondOrder

open Cslib.Logic.CLL.SecondOrder (SOProposition)
open PiCalculus (Name)

/-- A CP process. Cut binds a channel in both branches, channel output in its first branch,
and input, server and client bind a channel in their body. Type input binds a type variable
in its body instead. -/
inductive Proc (Atom : Type u) where
  | link (x y : Name)
  | cutBind (a : SOProposition Atom) (p q : Proc Atom)
  | sendBind (x : Name) (p q : Proc Atom)
  | recvBind (x : Name) (p : Proc Atom)
  | selectLeft (x : Name) (p : Proc Atom)
  | selectRight (x : Name) (p : Proc Atom)
  | offer (x : Name) (p q : Proc Atom)
  | serveBind (x : Name) (p : Proc Atom)
  | requestBind (x : Name) (p : Proc Atom)
  | sendType (x : Name) (a : SOProposition Atom) (p : Proc Atom)
  | recvType (x : Name) (p : Proc Atom)
  | sendUnit (x : Name)
  | recvUnit (x : Name) (p : Proc Atom)
  | offerEmpty (x : Name)

namespace Proc

variable {Atom : Type u}

/-- Apply a channel operation at each channel occurrence, passing its binding depth. -/
def mapChannels (f : ℕ → Name → Name) (depth : ℕ) : Proc Atom → Proc Atom
  | .link x y => .link (f depth x) (f depth y)
  | .cutBind a p q => .cutBind a (p.mapChannels f (depth + 1)) (q.mapChannels f (depth + 1))
  | .sendBind x p q => .sendBind (f depth x) (p.mapChannels f (depth + 1)) (q.mapChannels f depth)
  | .recvBind x p => .recvBind (f depth x) (p.mapChannels f (depth + 1))
  | .selectLeft x p => .selectLeft (f depth x) (p.mapChannels f depth)
  | .selectRight x p => .selectRight (f depth x) (p.mapChannels f depth)
  | .offer x p q => .offer (f depth x) (p.mapChannels f depth) (q.mapChannels f depth)
  | .serveBind x p => .serveBind (f depth x) (p.mapChannels f (depth + 1))
  | .requestBind x p => .requestBind (f depth x) (p.mapChannels f (depth + 1))
  | .sendType x a p => .sendType (f depth x) a (p.mapChannels f depth)
  | .recvType x p => .recvType (f depth x) (p.mapChannels f depth)
  | .sendUnit x => .sendUnit (f depth x)
  | .recvUnit x p => .recvUnit (f depth x) (p.mapChannels f depth)
  | .offerEmpty x => .offerEmpty (f depth x)

/-- Bind the free channel `x` at the outside of a body, shifting any indices that already
refer to channels outside the body. -/
def close (x : ℕ) (p : Proc Atom) : Proc Atom :=
  p.mapChannels (fun depth n =>
    if n = .const x then .var depth else PiCalculus.liftName depth n) 0

/-- Simultaneously rename free channels. Existing binders cannot capture the renamed channels. -/
def rename (f : ℕ → ℕ) (p : Proc Atom) : Proc Atom :=
  p.mapChannels (fun _ n => match n with
    | .const x => .const (f x)
    | .var i => .var i) 0

/-- Merge free channels `x₁` and `x₂` into `x`, as in the contraction rule. -/
def merge (x x₁ x₂ : ℕ) (p : Proc Atom) : Proc Atom :=
  p.rename (fun n => if n = x₁ ∨ n = x₂ then x else n)

/-- Cut two processes along `x`, which has type `a` in the left process. -/
def cut (a : SOProposition Atom) (x : ℕ) (p q : Proc Atom) : Proc Atom :=
  .cutBind a (p.close x) (q.close x)

/-- Send a fresh `y` along `x`. The transmitted endpoint is bound only in `p`. -/
def send (x y : ℕ) (p q : Proc Atom) : Proc Atom :=
  .sendBind (.const x) (p.close y) q

/-- Receive and bind `y` along `x`. -/
def recv (x y : ℕ) (p : Proc Atom) : Proc Atom :=
  .recvBind (.const x) (p.close y)

/-- Serve requests along `x`; the session endpoint `y` is bound in the server body. -/
def serve (x y : ℕ) (p : Proc Atom) : Proc Atom :=
  .serveBind (.const x) (p.close y)

/-- Request a session along `x` and bind its endpoint `y`. -/
def request (x y : ℕ) (p : Proc Atom) : Proc Atom :=
  .requestBind (.const x) (p.close y)

/-- Apply a type operation to annotations and transmitted types at their type-binding depth. -/
def mapTypes (f : ℕ → SOProposition Atom → SOProposition Atom) (depth : ℕ) :
    Proc Atom → Proc Atom
  | .link x y => .link x y
  | .cutBind a p q => .cutBind (f depth a) (p.mapTypes f depth) (q.mapTypes f depth)
  | .sendBind x p q => .sendBind x (p.mapTypes f depth) (q.mapTypes f depth)
  | .recvBind x p => .recvBind x (p.mapTypes f depth)
  | .selectLeft x p => .selectLeft x (p.mapTypes f depth)
  | .selectRight x p => .selectRight x (p.mapTypes f depth)
  | .offer x p q => .offer x (p.mapTypes f depth) (q.mapTypes f depth)
  | .serveBind x p => .serveBind x (p.mapTypes f depth)
  | .requestBind x p => .requestBind x (p.mapTypes f depth)
  | .sendType x a p => .sendType x (f depth a) (p.mapTypes f depth)
  | .recvType x p => .recvType x (p.mapTypes f (depth + 1))
  | .sendUnit x => .sendUnit x
  | .recvUnit x p => .recvUnit x (p.mapTypes f depth)
  | .offerEmpty x => .offerEmpty x

/-- Lift free type variables when moving a process into a type-input scope. -/
def liftTypes (p : Proc Atom) : Proc Atom :=
  p.mapTypes (fun depth a => a.liftAt depth) 0

/-- Substitute `a` for the innermost type variable in a continuation of type input. -/
def substType (a : SOProposition Atom) (p : Proc Atom) : Proc Atom :=
  p.mapTypes (fun depth b =>
    b.substAt depth ((fun t : SOProposition Atom => t.liftAt 0)^[depth] a)) 0

end Proc

/-- A finite environment assigning a second-order proposition to each channel. -/
abbrev Context (Atom : Type u) : Type u := Finmap (fun _ : ℕ => SOProposition Atom)

namespace Context

variable {Atom : Type u}

/-- All of the given names are distinct and absent from the environment. -/
def Fresh (xs : List ℕ) (Γ : Context Atom) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∉ Γ

/-- Every entry of `Γ` is a client type `?A`, as required by promotion. -/
def IsClient (Γ : Context Atom) : Prop :=
  ∀ e ∈ Γ.entries, e.2.isQuest = true

/-- Lift all the assigned propositions into the scope of a type input. -/
def liftTypes (Γ : Context Atom) : Context Atom where
  entries := Γ.entries.map (fun e => ⟨e.1, e.2.liftAt 0⟩)
  nodupKeys := by
    rw [← Multiset.nodup_keys]
    simpa [Multiset.keys, Multiset.map_map, Function.comp_def] using Γ.nodupKeys.nodup_keys

end Context

variable {Atom : Type u}

/-- Typing by the rules of Figure 1. Separate environments have disjoint keys; the shared
context in `offer` is used by either branch. Promotion requires a client context, and type
input lifts the ambient context so that the bound type variable does not occur free in it. -/
inductive HasType : Context Atom → Proc Atom → Prop where
  | link {x y : ℕ} {a : SOProposition Atom} (hxy : x ≠ y) :
      HasType ((∅ : Context Atom).insert y a.dual |>.insert x a) (.link (.const x) (.const y))
  | cut {Γ Δ : Context Atom} {x : ℕ} {a : SOProposition Atom} {p q : Proc Atom}
      (hΓΔ : Finmap.Disjoint Γ Δ) (hx : (Γ ∪ Δ).Fresh [x])
      (hp : HasType (Γ.insert x a) p) (hq : HasType (Δ.insert x a.dual) q) :
      HasType (Γ ∪ Δ) (Proc.cut a x p q)
  | send {Γ Δ : Context Atom} {x y : ℕ} {a b : SOProposition Atom} {p q : Proc Atom}
      (hΓΔ : Finmap.Disjoint Γ Δ) (hxy : (Γ ∪ Δ).Fresh [x, y])
      (hp : HasType (Γ.insert y a) p) (hq : HasType (Δ.insert x b) q) :
      HasType ((Γ ∪ Δ).insert x (.tensor a b)) (Proc.send x y p q)
  | recv {Γ : Context Atom} {x y : ℕ} {a b : SOProposition Atom} {p : Proc Atom}
      (hxy : Γ.Fresh [x, y]) (hp : HasType (Γ.insert x b |>.insert y a) p) :
      HasType (Γ.insert x (.parr a b)) (Proc.recv x y p)
  | selectLeft {Γ : Context Atom} {x : ℕ} {a b : SOProposition Atom} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType (Γ.insert x a) p) :
      HasType (Γ.insert x (.oplus a b)) (.selectLeft (.const x) p)
  | selectRight {Γ : Context Atom} {x : ℕ} {a b : SOProposition Atom} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType (Γ.insert x b) p) :
      HasType (Γ.insert x (.oplus a b)) (.selectRight (.const x) p)
  | offer {Γ : Context Atom} {x : ℕ} {a b : SOProposition Atom} {p q : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType (Γ.insert x a) p) (hq : HasType (Γ.insert x b) q) :
      HasType (Γ.insert x (.with a b)) (.offer (.const x) p q)
  | serve {Γ : Context Atom} {x y : ℕ} {a : SOProposition Atom} {p : Proc Atom}
      (hxy : Γ.Fresh [x, y]) (hΓ : Γ.IsClient) (hp : HasType (Γ.insert y a) p) :
      HasType (Γ.insert x (.bang a)) (Proc.serve x y p)
  | request {Γ : Context Atom} {x y : ℕ} {a : SOProposition Atom} {p : Proc Atom}
      (hxy : Γ.Fresh [x, y]) (hp : HasType (Γ.insert y a) p) :
      HasType (Γ.insert x (.quest a)) (Proc.request x y p)
  | weaken {Γ : Context Atom} {x : ℕ} {a : SOProposition Atom} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType Γ p) : HasType (Γ.insert x (.quest a)) p
  | contract {Γ : Context Atom} {x x₁ x₂ : ℕ} {a : SOProposition Atom} {p : Proc Atom}
      (hx : Γ.Fresh [x, x₁, x₂])
      (hp : HasType (Γ.insert x₁ (.quest a) |>.insert x₂ (.quest a)) p) :
      HasType (Γ.insert x (.quest a)) (p.merge x x₁ x₂)
  | sendType {Γ : Context Atom} {x : ℕ} {a b : SOProposition Atom} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType (Γ.insert x (b.subst a)) p) :
      HasType (Γ.insert x (.ex b)) (.sendType (.const x) a p)
  | recvType {Γ : Context Atom} {x : ℕ} {b : SOProposition Atom} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType (Γ.liftTypes.insert x b) p) :
      HasType (Γ.insert x (.all b)) (.recvType (.const x) p)
  | sendUnit (x : ℕ) : HasType ((∅ : Context Atom).insert x .one) (.sendUnit (.const x))
  | recvUnit {Γ : Context Atom} {x : ℕ} {p : Proc Atom}
      (hx : x ∉ Γ) (hp : HasType Γ p) : HasType (Γ.insert x .bot) (.recvUnit (.const x) p)
  | offerEmpty (Γ : Context Atom) {x : ℕ} (hx : x ∉ Γ) :
      HasType (Γ.insert x .top) (.offerEmpty (.const x))

end Cslib.ClassicalProcesses.SecondOrder
