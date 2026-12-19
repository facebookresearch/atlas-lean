/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Load ambiguity from restricted bucket merges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary
addresses and asks about second frequency moments. The inverse problem using allowed bucket merges
is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
variable {I : Type*}

/-- **Gain in squared load after one bucket merger.** Replace two separate loads
by their sum. The change in the sum of squared bucket loads is the merged square minus
the two original squares. Only the allowed pairs are observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary
hashing and asks about a stream's second frequency moment. The merged-bucket observables are
specified here. -/
def gain (x : I → ℝ) (i j : I) := (x i+x j)^2-(x i)^2-(x j)^2

/-- **Routes with an explicit parity bit.** Start at the root with even length.
Traversing one allowed pair swaps even and odd. On an undirected diagnostic network
both orientations are supplied as allowed pairs. The definition also admits directed routes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary
hashing and frequency moments. Route parity here concerns the network of measured bucket pairs. -/
inductive Route (E : I → I → Prop) (root : I) : I → Bool → Prop
  | nil : Route E root root false
  | step {i j b} : Route E root i b → E i j → Route E root j (!b)

/-- **Positive-load ambiguity alternates along measured pairs.** Give every bucket
a strictly positive real load, and suppose each vertex is reachable by an allowed route
from a fixed root. Equal merger gains force the ratio of any two profiles to alternate
between the root ratio and its reciprocal. An odd closed route at the root forces exact
identification. If instead the allowed pairs respect a supplied two-coloring, all and only
indistinguishable positive profiles multiply one color by a common positive factor and
the other by its reciprocal. There is no normalization or total-load observation here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses collisions
and frequency moments. The inverse characterization for a restricted graph of bucket mergers is
proved here. -/
theorem identify (E : I → I → Prop) (root : I) (reach : ∀ j, ∃ b, Route E root j b)
    (x y : I → ℝ) (px : ∀ j, 0 < x j) (py : ∀ j, 0 < y j) :
    let equal := ∀ i j,E i j → gain x i j=gain y i j
    let r := y root/x root
    (equal → ∀ j b,Route E root j b → y j=x j*(if b then r⁻¹ else r)) ∧
      (Route E root root true → (equal ↔ x=y)) ∧
      ∀ c : I → Bool,c root=false → (∀ i j,E i j → c j= !(c i)) →
        (equal ↔ ∃ s:ℝ,0<s ∧ ∀ j,y j=x j*(if c j then s⁻¹ else s)) := by
  intro equal r
  have prop (eq : equal) j b (path : Route E root j b) : y j=x j*(if b then r⁻¹ else r) := by
    induction path with
    | nil => dsimp [r]; field_simp [(px root).ne']
    | @step i j b path edge ih =>
      have g := eq i j edge; dsimp [gain] at g; have p : x i*x j=y i*y j := by linarith
      rw [ih] at p; have rp : 0<r := div_pos (py _) (px _)
      cases b with
      | false =>
        change x i*x j=x i*r*y j at p; change y j=x j*r⁻¹
        rw [mul_assoc] at p; have h := mul_left_cancel₀ (px i).ne' p
        field_simp [rp.ne']; linarith [h]
      | true =>
        change x i*x j=x i*r⁻¹*y j at p; change y j=x j*r
        field_simp [rp.ne'] at p
        apply mul_left_cancel₀ (px i).ne'; linear_combination -p
  refine ⟨prop,?_,?_⟩
  · intro odd; constructor
    · intro eq; have h := prop eq root true odd; change y root=x root*r⁻¹ at h
      have defr : y root=x root*r := by dsimp [r]; field_simp [(px root).ne']
      have id := mul_left_cancel₀ (px root).ne' (defr.symm.trans h)
      have rp : 0<r := div_pos (py _) (px _)
      have one : r=1 := by field_simp at id; nlinarith
      funext j; obtain ⟨b,path⟩ := reach j; simpa [one] using (prop eq j b path).symm
    · rintro rfl; intro i j _; rfl
  · intro c start edge; have parity j b (p : Route E root j b) : c j=b := by
      induction p with
      | nil => exact start
      | step _ e ih => rw [edge _ _ e,ih]
    constructor
    · intro eq; refine ⟨r,div_pos (py _) (px _),?_⟩; intro j; obtain ⟨b,p⟩ := reach j
      rw [parity _ _ p]; exact prop eq _ _ p
    · rintro ⟨s,ps,val⟩ i j e; have cj := edge _ _ e
      have id : y i*y j=x i*x j := by rw [val i,val j,cj]; cases c i <;> simp <;> field_simp
      dsimp [gain]; nlinarith

end MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
