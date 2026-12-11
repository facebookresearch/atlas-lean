/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Left-right Cayley expander codes

This file defines the objects of the construction of good locally testable codes of Dinur, Evra,
Livne, Lubotzky and Mozes: labelled symmetric generating families and their expansion, the squares
of the left-right Cayley complex, the tensor code, relative distance and agreement testability of
a base code, the left-right Cayley expander code, the distance from a word to it, and the number
of vertices at which the vertex test rejects a word. The rate and distance of the code are proved
in `MathlibExt/Combinatorics/Coding/GoodLTC/RateDistance.lean`, and its local testability in
`MathlibExt/Combinatorics/Coding/GoodLTC/Testability.lean`.

A *labelled symmetric generating family* of a finite group `G` is a family `gen : Fin r → G` of
non-identity elements, together with a fixed-point-free involution `invLabel` of the labels such
that `gen (invLabel i) = (gen i)⁻¹`; the elements need not generate `G`. This differs from the
symmetric subsets of the source in two ways: elements may repeat, and an element of order two must
occur under two labels. The left-right Cayley complex of `G` with this family on both sides (as in
the source's construction `Cay²(A; G; A)`) has vertex set `G`; its squares are the classes of rooted
squares `(g, i, j)`, with corners `g`, `gen i * g`, `g * gen j` and `gen i * g * gen j`, under
re-rooting at a left or a right neighbor (which replaces the label crossed by its inverse label). No
total no-conjugacy condition is imposed, so the corners of a square need not be distinct. This is
why the squares are not taken from `MathlibExt.LeftRightCayleyComplex`, whose structure requires
total no-conjugacy: that condition fails whenever the two generating sets coincide (take the vertex
`1`).

For a binary code `C` of length `r`, the *left-right Cayley expander code* consists of the
functions on squares whose local view at every vertex `g`, the `r × r` array
`(i, j) ↦ f [g, i, j]`, lies in the tensor code `C ⊗ C`.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929 (journal version of *Locally testable codes with constant rate, distance, and
  locality*, STOC 2022), Definitions 2.1, 3.2, 3.6 and 4.3.
-/

namespace MathlibExt.Combinatorics.GoodLTC

open Finset

/-- **Labelled symmetric generating family.** A family $(g_i)_{i < r}$ of non-identity elements of
a group $G$, together with a fixed-point-free involution $\iota$ of the labels such that
$g_{\iota(i)} = g_i^{-1}$. Repetitions among the $g_i$ are allowed, and the $g_i$ need not
generate $G$. -/
structure SymmGen (G : Type*) [Group G] (r : ℕ) where
  /-- The element carried by each label. -/
  gen : Fin r → G
  /-- The inverse label. -/
  invLabel : Fin r → Fin r
  invLabel_invLabel : ∀ i, invLabel (invLabel i) = i
  invLabel_ne : ∀ i, invLabel i ≠ i
  gen_invLabel : ∀ i, gen (invLabel i) = (gen i)⁻¹
  gen_ne_one : ∀ i, gen i ≠ 1

namespace SymmGen

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- **Two-sided normalized spectral expansion.** The Cayley graph of the family is a
$\lambda$-expander if the operator $(Mf)(g) = \sum_{i} f(g_i g)$ satisfies
$\lVert M f \rVert \le \lambda r \lVert f \rVert$ for every $f : G \to \mathbb{R}$ with
$\sum_g f(g) = 0$. The bound is two-sided: it controls the eigenvalues of $M$ near $-r$ as well
as near $r$ on mean-zero functions, which is stronger than the one-sided expansion of
Definitions 2.7 and 2.8 of Dinur–Evra–Livne–Lubotzky–Mozes (a bound on the second largest
eigenvalue only). Only the left Cayley graph is constrained; since the same family acts on both
sides, the right Cayley graph is isomorphic to it under $g \mapsto g^{-1}$. The definition squares
both sides, so `IsExpander λ` and `IsExpander (-λ)` are equivalent; it is meant for `λ ≥ 0`, where
it reads $\lVert M f \rVert \le \lambda r \lVert f \rVert$. -/
def IsExpander [Fintype G] (lam : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ g, f g = 0 →
    ∑ g, (∑ i, f (S.gen i * g)) ^ 2 ≤ (lam * r) ^ 2 * ∑ g, f g ^ 2

variable {S} in
/-- **Monotonicity of expansion.** If `0 ≤ λ ≤ λ'`, a `λ`-expander is a `λ'`-expander. -/
theorem IsExpander.mono [Fintype G] {lam lam' : ℝ} (h : S.IsExpander lam) (h0 : 0 ≤ lam)
    (hle : lam ≤ lam') : S.IsExpander lam' := by
  intro f hf
  refine (h f hf).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have : 0 ≤ lam * r := mul_nonneg h0 r.cast_nonneg
  gcongr

/-- Re-root a square `(g, i, j)` at its left neighbor `gen i * g`, replacing `i` by its inverse
label. -/
def flipL (s : G × Fin r × Fin r) : G × Fin r × Fin r :=
  (S.gen s.2.1 * s.1, S.invLabel s.2.1, s.2.2)

/-- Re-root a square `(g, i, j)` at its right neighbor `g * gen j`, replacing `j` by its inverse
label. -/
def flipR (s : G × Fin r × Fin r) : G × Fin r × Fin r :=
  (s.1 * S.gen s.2.2, s.2.1, S.invLabel s.2.2)

@[simp] theorem flipL_flipL (s : G × Fin r × Fin r) : S.flipL (S.flipL s) = s := by
  obtain ⟨g, i, j⟩ := s
  simp [flipL, S.invLabel_invLabel, S.gen_invLabel, ← mul_assoc]

@[simp] theorem flipR_flipR (s : G × Fin r × Fin r) : S.flipR (S.flipR s) = s := by
  obtain ⟨g, i, j⟩ := s
  simp [flipR, S.invLabel_invLabel, S.gen_invLabel, mul_assoc]

theorem flipL_flipR (s : G × Fin r × Fin r) : S.flipL (S.flipR s) = S.flipR (S.flipL s) := by
  obtain ⟨g, i, j⟩ := s
  simp [flipL, flipR, mul_assoc]

/-- Two rooted squares describe the same square when one is obtained from the other by re-rooting
at a left neighbor, a right neighbor, or both. -/
def squareSetoid : Setoid (G × Fin r × Fin r) where
  r s t := t = s ∨ t = S.flipL s ∨ t = S.flipR s ∨ t = S.flipL (S.flipR s)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro s t h
      rcases h with rfl | rfl | rfl | rfl <;>
        simp [flipL_flipR]
    · intro s t u h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
        simp [flipL_flipR]

/-- **Squares of the left-right Cayley complex.** The classes of rooted squares `(g, i, j)` under
re-rooting. -/
def Square := Quotient S.squareSetoid

noncomputable instance [Fintype G] : Fintype S.Square := by
  classical
  exact Quotient.fintype _

/-- The square with rooted representative `(g, i, j)`. -/
def mkSquare (g : G) (i j : Fin r) : S.Square :=
  Quotient.mk S.squareSetoid (g, i, j)

/-- **Local view.** The local view of `f` at a vertex `g` is the `r × r` array
`(i, j) ↦ f [g, i, j]`. -/
def localView {α : Type*} (f : S.Square → α) (g : G) : Fin r → Fin r → α :=
  fun i j => f (S.mkSquare g i j)

end SymmGen

/-- **Membership in the tensor code.** An `r × r` array lies in the tensor code `C ⊗ C` when each
row `w i` and each column `fun i => w i j` lies in `C`. -/
def InTensor {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (w : Fin r → Fin r → ZMod 2) :
    Prop :=
  (∀ i, w i ∈ C) ∧ ∀ j, (fun i => w i j) ∈ C

/-- **Relative distance bound.** Every nonzero codeword of `C ⊆ 𝔽₂^r` has Hamming weight at
least `δ r`. -/
def RelDistAtLeast {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (δ : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → δ * r ≤ hammingNorm c

/-- **Agreement testability.** For every array `f` whose rows lie in `C` and every array `h`
whose columns lie in `C`, there is a tensor codeword `w` such that
$\sigma \, r \, (\#\{i : f_i \ne w_i\} + \#\{j : h^j \ne w^j\})
\le \#\{(i,j) : f_{ij} \ne h_{ij}\}$: a row word and a column word that nearly agree are both
close to a common tensor codeword. With the row-column distance
$d_{rc} = \tfrac12 (d_{row} + d_{col})$ of Definition 3.6 of Dinur–Evra–Livne–Lubotzky–Mozes, this
holds exactly when their agreement testability parameter of `C` is at least `2 σ`. -/
def AgreementTestable {r : ℕ} (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (σ : ℝ) : Prop :=
  ∀ f h : Fin r → Fin r → ZMod 2, (∀ i, f i ∈ C) → (∀ j, (fun i => h i j) ∈ C) →
    ∃ w, InTensor C w ∧
      σ * r * (((univ.filter fun i => f i ≠ w i).card : ℝ) +
          (univ.filter fun j => (fun i => h i j) ≠ (fun i => w i j)).card) ≤
        (univ.filter fun p : Fin r × Fin r => f p.1 p.2 ≠ h p.1 p.2).card

namespace SymmGen

variable {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r)

/-- **Left-right Cayley expander code.** The functions on squares whose local view at every vertex
lies in the tensor code `C ⊗ C`. -/
def squareCode (C : Submodule (ZMod 2) (Fin r → ZMod 2)) :
    Submodule (ZMod 2) (S.Square → ZMod 2) where
  carrier := {f | ∀ g, InTensor C (S.localView f g)}
  zero_mem' := fun _ => ⟨fun _ => C.zero_mem, fun _ => C.zero_mem⟩
  add_mem' := fun hf hh g =>
    ⟨fun i => C.add_mem ((hf g).1 i) ((hh g).1 i),
      fun j => C.add_mem ((hf g).2 j) ((hh g).2 j)⟩
  smul_mem' := fun c _ hf g =>
    ⟨fun i => C.smul_mem c ((hf g).1 i), fun j => C.smul_mem c ((hf g).2 j)⟩

theorem mem_squareCode_iff (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (f : S.Square → ZMod 2) :
    f ∈ S.squareCode C ↔ ∀ g, InTensor C (S.localView f g) :=
  Iff.rfl

variable [Fintype G]

/-- The Hamming distance from `f` to a code `D` of functions on squares. -/
noncomputable def distToCode (D : Submodule (ZMod 2) (S.Square → ZMod 2))
    (f : S.Square → ZMod 2) : ℕ :=
  sInf {d | ∃ c ∈ D, hammingNorm (f - c) = d}

open Classical in
/-- The number of vertices whose local view of `f` is not in the tensor code: the vertices at
which the vertex test rejects `f`. -/
noncomputable def rejectCount (C : Submodule (ZMod 2) (Fin r → ZMod 2))
    (f : S.Square → ZMod 2) : ℕ :=
  (univ.filter fun g => ¬ InTensor C (S.localView f g)).card

end SymmGen

end MathlibExt.Combinatorics.GoodLTC

end
