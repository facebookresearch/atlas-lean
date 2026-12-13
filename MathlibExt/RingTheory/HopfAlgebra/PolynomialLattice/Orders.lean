/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Classification
public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.TensorSquare
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Classification as subgroups of the marked rational polynomial algebra
-/

public noncomputable section
open AddSubgroup Polynomial
namespace PolynomialLattice

abbrev layer (L : AddSubgroup ℚ[X]) (n : ℕ) := L.comap (monomial n).toAddMonoidHom

structure Marked (L : AddSubgroup ℚ[X]) : Prop where
  homogeneous : ∀ f ∈ L, ∀ n, monomial n (f.coeff n) ∈ L
  cyclic : ∀ n, ∃ a : ℚ, 0 < a ∧ layer L n = zmultiples a
  constants : layer L 0 = zmultiples 1
  linear : layer L 1 = zmultiples 1

private lemma least {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (h : b ∈ zmultiples a) : a ≤ b := by
  obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp h; rw [zsmul_eq_mul] at hk
  have ht : 0 < (k : ℚ) := pos_of_mul_pos_left (hk.symm ▸ hb) ha.le
  have hi : 0 < k := by exact_mod_cast ht
  have hl : (1 : ℚ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  nlinarith

private lemma generator_unique {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : zmultiples a = zmultiples b) : a = b :=
  le_antisymm (least ha hb (h ▸ mem_zmultiples b)) (least hb ha (h ▸ mem_zmultiples a))

lemma layer_lattice (r : ℕ → ℚ) (n : ℕ) : layer (lattice r) n = zmultiples (r n) :=
  SetLike.ext fun a => monomial_mem r n a

lemma coordinates {L : AddSubgroup ℚ[X]} (h : Marked L) : ∃ r : ℕ → ℚ,
    (∀ n, 0 < r n) ∧ r 0 = 1 ∧ r 1 = 1 ∧ L = lattice r := by
  choose r hr he using h.cyclic
  refine ⟨r,hr,generator_unique (hr 0) zero_lt_one ((he 0).symm.trans h.constants),
    generator_unique (hr 1) zero_lt_one ((he 1).symm.trans h.linear), ?_⟩
  ext f; constructor
  · intro hf n; rw [← he n]; exact h.homogeneous f hf n
  · intro hf; rw [f.as_sum_support]; apply L.sum_mem; intro n _
    exact show f.coeff n ∈ layer L n from he n ▸ hf n

lemma lattice_unique {r t : ℕ → ℚ} (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n)
    (h : lattice r = lattice t) : r = t := by
  funext n; apply generator_unique (hr n) (ht n)
  rw [← layer_lattice, ← layer_lattice, h]

lemma marked_lattice {r : ℕ → ℚ} (hr : ∀ n, 0 < r n) (h0 : r 0 = 1) (h1 : r 1 = 1) :
    Marked (lattice r) where
  homogeneous _ hf n := (monomial_mem ..).mpr (hf n)
  cyclic n := ⟨r n, hr n, layer_lattice ..⟩
  constants := (layer_lattice ..).trans (congrArg zmultiples h0)
  linear := (layer_lattice ..).trans (congrArg zmultiples h1)

-- Each normalized marked lattice already contains the unit, has integral counit and is
-- stable under the antipode of the primitive polynomial Hopf algebra.
lemma unit_counit_antipode {L : AddSubgroup ℚ[X]} (h : Marked L) :
    1 ∈ L ∧ (∀ f ∈ L, f.eval 0 ∈ zmultiples (1 : ℚ)) ∧ ∀ f ∈ L, f.comp (-X) ∈ L := by
  obtain ⟨r,_,h0,_,rfl⟩ := coordinates h
  constructor
  · have e : monomial 0 (1 : ℚ) ∈ lattice r :=
      (monomial_mem ..).mpr (by rw [h0]; exact mem_zmultiples (1 : ℚ))
    simpa using e
  constructor
  · intro f hf; simpa [h0, Polynomial.coeff_zero_eq_eval_zero] using hf 0
  · intro f hf n
    have e : -X = C (-1 : ℚ) * X := by simp
    rw [e, comp_C_mul_X_coeff]; simpa [zsmul_eq_mul, mul_comm] using
      (zmultiples (r n)).zsmul_mem (hf n) ((-1 : ℤ) ^ n)

private lemma reciprocal_pos (s : Nat.Primes → ℕ → Bool) (n : ℕ) :
    0 < reciprocal (denominator s) n := by unfold reciprocal; have := denom_pos s n; positivity

/-- **Marked integral graded Hopf lattices inside the primitive rational polynomial algebra.**
Let $L\subset\mathbb Q[x]$ be graded with one nonzero cyclic integral lattice in each monomial
line, and with $\mathbb Z$ and $\mathbb Zx$ in its first two degrees. Multiplication preserves
$L$ and the primitive coproduct takes $L$ into the image of $L\otimes_{\mathbb Z}L$ exactly when
$L$ is the polynomial lattice with basis $x^n/d_n$ for a unique selection of prime-power levels.
Here the grading is by powers of a fixed generator of positive even degree.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292, for the graded classification question. The marked
formulation and the explicit classification by independent prime-power choices are derived here. -/
theorem marked_iff (L : AddSubgroup ℚ[X]) (h : Marked L) :
    ((∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) ∧ (∀ f ∈ L, delta f ∈ (tensorComparison L).range)) ↔
    ∃! s, L = lattice (reciprocal (denominator s)) := by
  obtain ⟨r,hr,h0,h1,rfl⟩ := coordinates h
  have eq (q : ℚ[X][X]) : q ∈ (tensorComparison (lattice r)).range ↔ q ∈ square r :=
    SetLike.ext_iff.mp (tensor_range r) q
  simp_rw [eq]
  change ((∀ f ∈ lattice r, ∀ g ∈ lattice r, f * g ∈ lattice r) ∧ _) ↔ _
  have e : Closed r ↔ ∃! s, lattice r = lattice (reciprocal (denominator s)) := by
    rw [classify r hr h0 h1]; apply existsUnique_congr; intro s
    exact ⟨congrArg lattice, lattice_unique hr (reciprocal_pos s)⟩
  exact (Iff.intro (fun x => Closed.mk x.1 x.2) (fun x => ⟨x.mul,x.comul⟩)).trans e

end PolynomialLattice
