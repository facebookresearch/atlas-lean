/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Free answer patterns when local probes repeat an address -/

@[expose] public section
namespace AnswerFiber

/-- **A local answer string must be constant on probes that read the same proof address.**
The map sends each queried position to its global address. Consistency is required for a
local string to arise from one deterministic proof, independently of the acceptance predicate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.6.2, p. 399 (free bit complexity),
<https://theory.cs.princeton.edu/complexity/book.pdf>. This spells out the repeated-address
condition for the fixed random string. -/
def Consistent {I X : Type*} (addr : I → X) (b : I → Bool) : Prop :=
  ∀ i j, addr i=addr j → b i=b j

/-- **Accepting global proofs split into realizable answers and arbitrary unused bits.**
Fix one seed, its address list (indexed by any type), and a predicate on answer strings.
The global proof induces a consistent accepted answer string and an assignment off the
address image. Conversely these data extend to exactly one proof, without any injectivity
requirement on the addresses. A locally allowed but inconsistent answer has no extension.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.6.2, p. 399 (free bit complexity),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source bounds the number of
accepting local strings. This equivalence makes explicit which of them can actually be read
from a proof and counts their completions. -/
noncomputable def split {I X : Type*} (addr : I → X) (P : (I → Bool) → Prop) :
    {f : X → Bool // P (f ∘ addr)} ≃
      {b : I → Bool // Consistent addr b ∧ P b} × ({x : X // x ∉ Set.range addr} → Bool) := by
  classical
  let glue (b : I → Bool) (rest : {x : X // x ∉ Set.range addr} → Bool) (x : X) :=
    if h : x ∈ Set.range addr then b h.choose else rest ⟨x,h⟩
  have onImage (b : I → Bool) (hb : Consistent addr b) (rest) : glue b rest ∘ addr = b := by
    funext i; have hi : addr i ∈ Set.range addr := ⟨i,rfl⟩
    change (if h : addr i ∈ Set.range addr then b h.choose else _) = _
    split
    · rename_i mem; exact hb mem.choose i mem.choose_spec
    · contradiction
  exact {
    toFun := fun f => (⟨f.1 ∘ addr,fun i j h => congrArg f.1 h,f.2⟩,fun x => f.1 x.1)
    invFun := fun p => ⟨glue p.1.1 p.2,by rw [onImage _ p.1.2.1]; exact p.1.2.2⟩
    left_inv := by
      intro f; apply Subtype.ext; funext x; dsimp [glue]; split
      · rename_i h; exact congrArg f.1 h.choose_spec
      · rfl
    right_inv := by
      rintro ⟨⟨b,hb,hp⟩,rest⟩; apply Prod.ext
      · apply Subtype.ext; exact onImage _ hb _
      · funext x; change glue b rest x.val = rest x
        unfold glue; split
        · rename_i h; exact (x.property h).elim
        · rfl }

/-- **Each realizable local answer contributes the same power of two to the proof count.**
For a finite address space, multiply the count of consistent accepted answer patterns by
$2^u$, where $u$ is the number of unread addresses. This gives the count of all accepted
global Boolean proofs, not merely a bound by the number of possible answer strings.
The formula also covers a verifier that makes no probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §19.6.2, p. 399 (free bit complexity),
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is an exact fixed-seed refinement
of the local counting definition. -/
theorem count {I X : Type*} [Finite X] (addr : I → X) (P : (I → Bool) → Prop) :
    Nat.card {f : X → Bool // P (f ∘ addr)} =
    Nat.card {b : I → Bool // Consistent addr b ∧ P b} *
      2^Nat.card {x : X // x ∉ Set.range addr} := by
  classical
  have eq := Nat.card_congr (split addr P)
  simpa [Nat.card_prod,Nat.card_fun] using eq

end AnswerFiber
