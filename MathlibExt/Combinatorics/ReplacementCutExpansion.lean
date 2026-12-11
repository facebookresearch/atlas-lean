/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Data.Fintype.Sum

/-!
# Edge expansion of the ordinary replacement product

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.13, p. 88, and §4.5, Problem 4.9(3)–(4), p. 125. The problem asks for an
edge-expansion transfer and the degree-dependent obstruction; it hints at classifying clouds by
fullness. The directed incidence accounting with multiplicity and the particular lower-bound
formula are proved here.
-/

public section

namespace MathlibExt.Combinatorics.RotationMap

open Finset

variable {V K L : Type*}

/-- **Ordinary replacement of a vertex by a cloud.**
Given an undirected rotation on $V$ with labels $K$ and one on $K$ with labels $L$, the new
vertices are pairs $(v,k)$. Each label in $L$ takes its cloud step with its cloud return label.
One additional label follows the outer rotation on $(v,k)$ and returns with that same label.
Thus the degree is $|L|+1$, not $2|L|$ as in the balanced replacement product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9, p. 125, gives the ordinary product by adjacency. Here the involution retains
all labels and their multiplicities, including loops. -/
@[expose] def ordinaryReplacement (G : RotationMap V K) (H : RotationMap K L) :
    RotationMap (V × K) (L ⊕ Unit) where
  rot
    | ((v, k), .inl a) => ((v, (H.rot (k, a)).1), .inl (H.rot (k, a)).2)
    | (p, .inr _) => (G.rot p, .inr ())
  rot_rot := by
    rintro ⟨⟨v, k⟩, a | ⟨⟩⟩ <;> simp [G.rot_rot, H.rot_rot]

/-- **Degree-normalized edge expansion through half the vertex set.**
For a finite labeled undirected walk $G$ on $V$ with labels $K$ and decidable vertex equality,
require every cut $S$ with $2|S|\le |V|$ to have at least $e|K||S|$ outgoing darts. The empty
cut is allowed. A loop never leaves a cut and parallel labels count separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.13, p. 88, and §4.5, Problem 4.9(3), p. 125. Here the half-size condition is
integral and the degree multiplies the size, as in the source. -/
@[expose] def HalfCutExpansion [Fintype V] [DecidableEq V] [Fintype K]
    (G : RotationMap V K) (e : ℝ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → e * Fintype.card K * S.card ≤ G.crossingDarts S

private def bit (a : Bool) : ℝ := if a then 1 else 0
private abbrev mass {A : Type*} [Fintype A] (s : A → Bool) := ∑ i, bit (s i)
private abbrev flip {A : Type*} (s : A → Bool) := fun i ↦ !(s i)
private def leak (a b : Bool) : ℝ := bit (a && !b)
private def err (a b : Bool) : ℝ := leak a b + leak b a
private lemma leak_nn (a b) : 0 ≤ leak a b := by cases a <;> cases b <;> norm_num [bit, leak]
private lemma triangle (a b c d : Bool) : leak a d ≤ leak a b + leak b c + leak c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [bit, leak]

private def out {A B : Type*} [Fintype A] [Fintype B] (G : RotationMap A B) (s : A → Bool) :=
  ∑ p : A × B, leak (s p.1) (s (G.rot p).1)

private lemma turn [Fintype V] [Fintype K] (G : RotationMap V K) (f : V × K → ℝ) :
    ∑ p, f (G.rot p) = ∑ p, f p :=
  (show V × K ≃ V × K from ⟨G.rot, G.rot, G.rot_rot, G.rot_rot⟩).sum_comp f

private lemma out_flip [Fintype V] [Fintype K] (G : RotationMap V K) (s : V → Bool) :
    out G (flip s) = out G s := by
  unfold out; rw [← turn G (fun p ↦ leak (s p.1) (s (G.rot p).1))]
  apply sum_congr rfl; intro p _; simp only [G.rot_rot, flip]
  cases s p.1 <;> cases s (G.rot p).1 <;> rfl

private lemma mass_add [Fintype V] (s : V → Bool) : mass s + mass (flip s) = Fintype.card V := by
  rw [← sum_add_distrib]; convert (sum_const (s := (univ : Finset V)) (b := (1 : ℝ))) using 1
  · apply sum_congr rfl; intro i _; simp only [flip]; cases s i <;> norm_num [bit]
  · simp

private def toSet [Fintype V] (s : V → Bool) := univ.filter fun i ↦ s i

private lemma size_eq [Fintype V] (s : V → Bool) : mass s = ((toSet s).card : ℝ) := by
  exact sum_boole _ _

private lemma out_eq [Fintype V] [DecidableEq V] [Fintype K] (G : RotationMap V K) (s : V → Bool) :
    out G s = (G.crossingDarts (toSet s) : ℝ) := by
  simp only [out, leak, bit, Bool.and_eq_true, Bool.not_eq_true', sum_boole, crossingDarts,
    toSet, mem_filter, mem_univ, true_and, Bool.not_eq_true]

private lemma all_cuts [Fintype V] [DecidableEq V] [Fintype K] {G : RotationMap V K} {e : ℝ}
    (h : HalfCutExpansion G e) (s : V → Bool) :
    e * Fintype.card K * min (mass s) (mass (flip s)) ≤ out G s := by
  have half (t : V → Bool) (ht : mass t ≤ mass (flip t)) :
      e * Fintype.card K * mass t ≤ out G t := by
    have hsize : (2 : ℝ) * (toSet t).card ≤ Fintype.card V := by
      rw [← size_eq]; linarith [mass_add t]
    rw [size_eq, out_eq]; exact h _ (by exact_mod_cast hsize)
  by_cases hs : mass s ≤ mass (flip s)
  · rw [min_eq_left hs]; exact half s hs
  · rw [min_eq_right (le_of_not_ge hs), ← out_flip G s]; apply half
    change mass (flip s) ≤ ∑ i, bit (!(!(s i)))
    simpa only [Bool.not_not] using le_of_not_ge hs

private lemma mr_lift [Fintype V] [Fintype K] (r : V → Bool) :
    mass (fun p : V × K ↦ r p.1) = Fintype.card K * mass r := by
  simp [mass, Fintype.sum_prod_type, ← mul_sum]

private abbrev outer [Fintype V] [Fintype K] (G : RotationMap V K) (s : V × K → Bool) :=
  ∑ p, leak (s p) (s (G.rot p))

private lemma split_out [Fintype V] [Fintype K] [Fintype L] (G : RotationMap V K)
    (H : RotationMap K L) (s : V × K → Bool) :
    out (ordinaryReplacement G H) s = (∑ v, out H fun k ↦ s (v, k)) + outer G s := by
  simp only [out, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique,
    ordinaryReplacement, sum_add_distrib]

/-- **The boundary of any product cut splits by label type.**
For finite rotations $G,H$ with decidable vertex equality, let $S$ be any set of ports.
Count outgoing darts from each slice of $S$ in its copy of $H$. Adding the number of ports
$p\in S$ whose single external mate $G(p)$ lies outside $S$ gives the exact product boundary.
This also holds for unbalanced cut sizes, empty cuts, and repeated or fixed-point moves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(3), p. 125, asks for an expansion lower bound. The exact finite cut identity
below is derived from its two adjacency rules. -/
theorem ordinaryReplacement_cut [Fintype V] [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K]
    (G : RotationMap V K) (H : RotationMap K L) (S : Finset (V × K)) :
    (ordinaryReplacement G H).crossingDarts S =
      (∑ v, H.crossingDarts (univ.filter fun k ↦ (v, k) ∈ S)) +
        (S.filter fun p ↦ G.rot p ∉ S).card := by
  let s (p : V × K) := decide (p ∈ S)
  have ht : toSet s = S := by ext p; simp [toSet, s]
  have hi v : toSet (fun k ↦ s (v, k)) = univ.filter fun k ↦ (v, k) ∈ S := by ext; simp [toSet, s]
  have he : outer G s = ((S.filter fun p ↦ G.rot p ∉ S).card : ℝ) := by
    simp only [outer, leak, bit, s, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, sum_boole]
    congr 2; ext; simp
  have h := split_out G H s
  simp only [out_eq, he, ht, hi] at h; exact_mod_cast h

private lemma rounding [Fintype V] [Fintype K] (G : RotationMap V K) (s : V × K → Bool)
    (r : V → Bool) : out G r ≤ outer G s + ∑ p : V × K, err (r p.1) (s p) := by
  have h := sum_le_sum (s := univ) fun (p : V × K) _ ↦
    triangle (r p.1) (s p) (s (G.rot p)) (r (G.rot p).1)
  have t := turn G (fun p ↦ leak (s p) (r p.1))
  simp only [sum_add_distrib, t] at h
  simp only [out, outer, err, sum_add_distrib]; linarith only [h]

private lemma small_lift [Fintype V] [Fintype K] (r : V → Bool) (s : V × K → Bool) :
    min (mass s) (mass (flip s)) ≤
      Fintype.card K * min (mass r) (mass (flip r)) + ∑ p : V × K, err (r p.1) (s p) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _), ← mr_lift, ← mr_lift, ← min_add_add_right]
  apply le_min
  · apply (min_le_left ..).trans; rw [← sum_add_distrib]; apply sum_le_sum; intro p _
    change bit (s p) ≤ bit (r p.1) + err (r p.1) (s p)
    generalize r p.1 = a; generalize s p = b; cases a <;> cases b <;> norm_num [bit, err, leak]
  · apply (min_le_right ..).trans; rw [← sum_add_distrib]; apply sum_le_sum; intro p _
    simp only [flip]; generalize r p.1 = a; generalize s p = b
    cases a <;> cases b <;> norm_num [bit, err, leak]

private lemma minority [Fintype K] (t : K → Bool) :
    let a := decide (mass (flip t) < mass t)
    (∑ k, err a (t k)) = min (mass t) (mass (flip t)) := by
  intro a
  by_cases h : mass (flip t) < mass t
  · rw [min_eq_right h.le]; apply sum_congr rfl; intro k _
    simp only [a, h, decide_true, flip]; cases t k <;> norm_num [err, leak, bit]
  · rw [min_eq_left (le_of_not_gt h)]; apply sum_congr rfl; intro k _
    simp only [a, h, decide_false]; cases t k <;> norm_num [err, leak, bit]

/-- **Positive edge expansion without balancing or a spectral hypothesis.**
Let $G$ and $H$ be finite undirected rotations with decidable vertex equality. The vertices of
$H$ label the outer darts. Let $D=|L|>0$ be the degree of $H$ and suppose $G,H$ have respective
positive half-cut expansion parameters $a,b$. Then the ordinary replacement has normalized
half-cut expansion $abD/((D+1)(1+a+bD))$. This is a lower bound, not an optimality assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(3), p. 125, asks for a positive function and suggests splitting the clouds by
occupancy. The displayed finite constant and dart charges are proved here directly rather than
obtained by a spectral comparison. -/
theorem ordinaryReplacement_expands [Fintype V] [Fintype K] [Fintype L] [Nonempty L]
    [DecidableEq V] [DecidableEq K] (G : RotationMap V K) (H : RotationMap K L) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hG : HalfCutExpansion G a) (hH : HalfCutExpansion H b) :
    let D : ℝ := Fintype.card L
    HalfCutExpansion (ordinaryReplacement G H) (a * (b * D) / ((D + 1) * (1 + a + b * D))) := by
  classical
  intro D S hs
  let s : V × K → Bool := fun p ↦ decide (p ∈ S)
  let t (v : V) : K → Bool := fun k ↦ s (v, k)
  let r (v : V) := decide (mass (flip (t v)) < mass (t v))
  let M := ∑ p : V × K, err (r p.1) (s p)
  let I := ∑ v, out H (t v)
  let E := outer G s
  have hM : M = ∑ v, min (mass (t v)) (mass (flip (t v))) := by
    rw [show M = _ from Fintype.sum_prod_type _]; exact sum_congr rfl fun v _ ↦ minority (t v)
  have hi : b * D * M ≤ I := by rw [hM, mul_sum]; exact sum_le_sum fun v _ ↦ all_cuts hH (t v)
  have he := rounding G s r
  change out G r ≤ E + M at he
  have hv := small_lift r s
  have heo := all_cuts hG r
  have he' : a * min (mass s) (mass (flip s)) ≤ E + (1 + a) * M := by
    change min _ _ ≤ _ + M at hv
    nlinarith only [mul_le_mul_of_nonneg_left hv ha.le, heo, he]
  have ht : toSet s = S := by ext p; simp [toSet, s]
  have hms : min (mass s) (mass (flip s)) = S.card := by
    have hm : mass s = S.card := by rw [size_eq, ht]
    rw [min_eq_left, hm]; have hss : (2 : ℝ) * S.card ≤ Fintype.card (V × K) := by exact_mod_cast hs
    linarith [mass_add s]
  rw [hms] at he'
  have hpos : 0 < D := by dsimp [D]; positivity
  have hI : 0 ≤ I := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ leak_nn _ _
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ leak_nn _ _
  have hcross := split_out G H s
  rw [out_eq, ht] at hcross
  change (_ : ℝ) = I + E at hcross
  rw [hcross, Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
  change a * (b * D) / ((D + 1) * (1 + a + b * D)) * (D + 1) * S.card ≤ I + E
  have hp : 0 < 1 + a + b * D := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he' (mul_pos hb hpos).le,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 + a by positivity),
    mul_nonneg (mul_pos hb hpos).le hI, mul_nonneg (show 0 ≤ 1 + a by positivity) hE]

/-- **A union of whole clouds preserves the outer cut count exactly.**
For finite rotations $G,H$ with decidable vertex equality and any outer set $C$, the number of
outgoing darts from $C\times K$ in the ordinary replacement is exactly the outgoing dart count
of $C$ in $G$. No internal label crosses and each outer label occurs at exactly one cloud port.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(4), p. 125, asks for the degree obstruction. The equality for every union of
full clouds is proved here to exhibit that obstruction. -/
theorem ordinaryReplacement_whole_clouds [Fintype V] [Fintype K] [Fintype L]
    [DecidableEq V] [DecidableEq K] (G : RotationMap V K) (H : RotationMap K L) (C : Finset V) :
    (ordinaryReplacement G H).crossingDarts (C ×ˢ univ) = G.crossingDarts C := by
  let r (v : V) := decide (v ∈ C)
  let s (p : V × K) := r p.1
  have hi (v : V) : (out H fun k ↦ s (v, k)) = 0 := by
    have hz : leak (r v) (r v) = 0 := by cases r v <;> rfl
    simp [out, s, hz]
  have h := split_out G H s
  simp only [hi, sum_const_zero, zero_add] at h
  change out (ordinaryReplacement G H) s = out G r at h
  have h₁ : toSet s = C ×ˢ univ := by ext p; simp [toSet, s, r]
  have h₂ : toSet r = C := by ext v; simp [toSet, r]
  rw [out_eq, out_eq, h₁, h₂] at h; exact_mod_cast h

/-- **No half-cut parameter exceeds the one-outer-label fraction.**
For finite labeled rotations with at least two outer vertices, positive outer degree $|K|$,
and decidable vertex equality, a whole cloud has size $|K|$ and is an admissible half-cut.
At most $|K|$ darts leave, so any normalized edge expansion parameter is at most $1/(|L|+1)$.
This obstruction does not require either factor to expand or $L$ to be nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.9(4), p. 125, asks to prove this obstruction for at least two outer vertices.
Here it follows by counting the darts of one nonempty cloud. -/
theorem ordinaryReplacement_cap [Fintype V] [Fintype K] [Fintype L] [Nonempty K]
    [DecidableEq V] [DecidableEq K] (G : RotationMap V K) (H : RotationMap K L)
    (hn : 2 ≤ Fintype.card V) {e : ℝ} (he : HalfCutExpansion (ordinaryReplacement G H) e) :
    e ≤ 1 / ((Fintype.card L : ℝ) + 1) := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  let C : Finset V := {v}
  have hs : 2 * (C ×ˢ (univ : Finset K)).card ≤ Fintype.card (V × K) := by
    simpa [C] using Nat.mul_le_mul_right (Fintype.card K) hn
  have hh := he _ hs
  rw [ordinaryReplacement_whole_clouds] at hh
  have hcap : G.crossingDarts C ≤ Fintype.card K := by
    have hin : (univ.filter fun p : V × K ↦ p.1 ∈ C ∧ (G.rot p).1 ∉ C) ⊆ C ×ˢ univ := by
      intro p hp; exact mem_product.mpr ⟨(mem_filter.mp hp).2.1, mem_univ _⟩
    simpa [crossingDarts, C] using card_le_card hin
  have hle := hh.trans (Nat.cast_le.mpr hcap)
  simp only [C, card_product, card_singleton, one_mul, card_univ, Fintype.card_sum,
    Fintype.card_unit, Nat.cast_add, Nat.cast_one] at hle
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card K)).mp
  simpa using hle

end MathlibExt.Combinatorics.RotationMap
