/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Ladder

/-!
# A family of ladders

Iterating `pm_ladder` over a finite family of ladders with pairwise disjoint vertex sets: the
permanent equals that of the matrix with every ladder isolated and each entry `(p o, q o)`
increased by `2 ^ k - 1`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

variable {ι O : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- **The matrix with a family of ladders eliminated.** For a square matrix $M$ indexed by
$\iota$, partial labellings $\ell_o$ of $\iota$ by $\mathbb{N} \times \{\mathrm{false},
\mathrm{true}\}$ indexed by $o$, a length $k$, vertices $p(o), q(o)$ and a finite set $S$ of
indices, the matrix whose entry $(x, y)$ is $\delta_{xy}$ (one if $x = y$, zero otherwise) if $x$
or $y$ is labelled by $\ell_o$ for some $o \in S$, and otherwise
$M_{xy} + (2^k - 1) \cdot |\{o \in S \mid (x, y) = (p(o), q(o))\}|$. -/
def ladderFamilyResult (M : Matrix ι ι R) (lv : O → ι → Option (ℕ × Bool)) (k : ℕ)
    (p q : O → ι) (S : Finset O) : Matrix ι ι R :=
  Matrix.of fun x y =>
    if ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome then (if x = y then 1 else 0)
    else M x y + ∑ o ∈ S, (if x = p o ∧ y = q o then (2 : R) ^ k - 1 else 0)

variable {M : Matrix ι ι R} {lv : O → ι → Option (ℕ × Bool)} {k : ℕ} {p q : O → ι}
  {S : Finset O} {x y : ι}

omit [Fintype ι] in
-- If $\ell_o(x)$ or $\ell_o(y)$ is not `none` for some $o \in S$, then entry $(x, y)$ of
-- `ladderFamilyResult M lv k p q S` is $\delta_{xy}$ (one if $x = y$, zero otherwise), where
-- $\ell_o$ is `lv o`.
theorem ladderFamilyResult_of_exists (h : ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome) :
    ladderFamilyResult M lv k p q S x y = if x = y then 1 else 0 := by
  simp only [ladderFamilyResult, Matrix.of_apply, ite_eq_left h]

omit [Fintype ι] in
-- If $\ell_o(x)$ and $\ell_o(y)$ are `none` for every $o \in S$, where $\ell_o$ is `lv o`, then
-- entry $(x, y)$ of `ladderFamilyResult M lv k p q S` is
-- $M_{xy} + \sum_{o \in S} [x = p(o) \wedge y = q(o)] (2^k - 1)$, where $[P]$ is $1$ if $P$ holds
-- and $0$ otherwise.
theorem ladderFamilyResult_of_not_exists (h : ¬ ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome) :
    ladderFamilyResult M lv k p q S x y =
      M x y + ∑ o ∈ S, (if x = p o ∧ y = q o then (2 : R) ^ k - 1 else 0) := by
  simp only [ladderFamilyResult, Matrix.of_apply, ite_eq_right h]

omit [Fintype ι] in
-- If $\ell_o(x)$ and $\ell_o(y)$ are `none` for every $o \in S$, where $\ell_o$ is `lv o`, and
-- $(x, y) \ne (p(o), q(o))$ for every $o \in S$, then entry $(x, y)$ of
-- `ladderFamilyResult M lv k p q S` is $M_{xy}$.
theorem ladderFamilyResult_eq_of_not_exists
    (h : ¬ ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome) (h' : ∀ o ∈ S, ¬ (x = p o ∧ y = q o)) :
    ladderFamilyResult M lv k p q S x y = M x y := by
  rw [ladderFamilyResult_of_not_exists h, Finset.sum_eq_zero (fun o ho => ite_eq_right (h' o ho)),
    add_zero]

omit [Fintype ι] in
/- A ladder `a` whose vertices are disjoint from those of the ladders of `S`, and from their
ends, remains a ladder in the matrix with the ladders of `S` isolated. -/
theorem LadderSpec.family {a : O} (h : LadderSpec M (lv a) k (p a) (q a))
    (hA : ∀ o ∈ S, ∀ x, (lv a x).isSome → lv o x = none)
    (hO : ∀ o ∈ S, ∀ x, (lv o x).isSome → lv a x = none)
    (hpo : ∀ o ∈ S, lv a (p o) = none ∧ lv a (q o) = none)
    (hpa : ∀ o ∈ S, lv o (p a) = none ∧ lv o (q a) = none) :
    LadderSpec (ladderFamilyResult M lv k p q S) (lv a) k (p a) (q a) where
  lt := h.lt
  ex := h.ex
  inj := h.inj
  hp := h.hp
  hq := h.hq
  rowA x j hx y := by
    have hxs : (lv a x).isSome := by simp [hx]
    by_cases hy : ∃ o ∈ S, (lv o y).isSome
    · obtain ⟨o, ho, hoy⟩ := hy
      have hay : lv a y = none := hO o ho y hoy
      have hxy : x ≠ y := fun e => by rw [e, hay] at hx; simp at hx
      have hyq : y ≠ q a := fun e => by rw [e, (hpa o ho).2] at hoy; simp at hoy
      rw [ladderFamilyResult_of_exists ⟨o, ho, Or.inr hoy⟩]
      simp [hxy, Ne.symm hxy, hyq, hay]
    · have h1 : ¬ ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome := by
        rintro ⟨o, ho, hxo | hyo⟩
        · rw [hA o ho x hxs] at hxo; simp at hxo
        · exact hy ⟨o, ho, hyo⟩
      have h2 : ∀ o ∈ S, ¬ (x = p o ∧ y = q o) := by
        rintro o ho ⟨rfl, -⟩
        rw [(hpo o ho).1] at hx; simp at hx
      exact (ladderFamilyResult_eq_of_not_exists h1 h2).trans (h.rowA x j hx y)
  rowB x j hx y := by
    have hxs : (lv a x).isSome := by simp [hx]
    by_cases hy : ∃ o ∈ S, (lv o y).isSome
    · obtain ⟨o, ho, hoy⟩ := hy
      have hay : lv a y = none := hO o ho y hoy
      have hxy : x ≠ y := fun e => by rw [e, hay] at hx; simp at hx
      rw [ladderFamilyResult_of_exists ⟨o, ho, Or.inr hoy⟩]
      simp [hxy, Ne.symm hxy, hay]
    · have h1 : ¬ ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome := by
        rintro ⟨o, ho, hxo | hyo⟩
        · rw [hA o ho x hxs] at hxo; simp at hxo
        · exact hy ⟨o, ho, hyo⟩
      have h2 : ∀ o ∈ S, ¬ (x = p o ∧ y = q o) := by
        rintro o ho ⟨rfl, -⟩
        rw [(hpo o ho).1] at hx; simp at hx
      exact (ladderFamilyResult_eq_of_not_exists h1 h2).trans (h.rowB x j hx y)
  col x y j c hx hy := by
    have hys : (lv a y).isSome := by simp [hy]
    by_cases hxo : ∃ o ∈ S, (lv o x).isSome
    · obtain ⟨o, ho, hox⟩ := hxo
      have hxy : x ≠ y := fun e => by rw [e, hy] at hx; simp at hx
      have hxp : x ≠ p a := fun e => by rw [e, (hpa o ho).1] at hox; simp at hox
      rw [ladderFamilyResult_of_exists ⟨o, ho, Or.inl hox⟩]
      simp [hxy, hxp]
    · have h1 : ¬ ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome := by
        rintro ⟨o, ho, hxo' | hyo⟩
        · exact hxo ⟨o, ho, hxo'⟩
        · rw [hA o ho y hys] at hyo; simp at hyo
      have h2 : ∀ o ∈ S, ¬ (x = p o ∧ y = q o) := by
        rintro o ho ⟨-, rfl⟩
        rw [(hpo o ho).2] at hy; simp at hy
      exact (ladderFamilyResult_eq_of_not_exists h1 h2).trans (h.col x y j c hx hy)

omit [Fintype ι] in
/- Isolating one more ladder `a ∉ S`, whose ends are not vertices of the ladders of `S`. -/
theorem ladderResult_ladderFamilyResult [DecidableEq O] {a : O} (ha : a ∉ S)
    (hpa : ∀ o ∈ S, lv o (p a) = none ∧ lv o (q a) = none) :
    ladderResult (ladderFamilyResult M lv k p q S) (lv a) k (p a) (q a) =
      ladderFamilyResult M lv k p q (insert a S) := by
  ext x y
  simp only [ladderResult, Matrix.of_apply]
  by_cases h1 : (lv a x).isSome ∨ (lv a y).isSome
  · rw [ite_eq_left h1, ladderFamilyResult_of_exists ⟨a, Finset.mem_insert_self a S, h1⟩]
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ o ∈ S, (lv o x).isSome ∨ (lv o y).isSome
    · have hxy : ¬ (x = p a ∧ y = q a) := by
        rintro ⟨rfl, rfl⟩
        obtain ⟨o, ho, h | h⟩ := h2
        · rw [(hpa o ho).1] at h; simp at h
        · rw [(hpa o ho).2] at h; simp at h
      obtain ⟨o, ho, h⟩ := h2
      rw [ite_eq_right hxy, ladderFamilyResult_of_exists ⟨o, ho, h⟩,
        ladderFamilyResult_of_exists ⟨o, Finset.mem_insert_of_mem ho, h⟩]
    · have h3 : ¬ ∃ o ∈ insert a S, (lv o x).isSome ∨ (lv o y).isSome := by
        rintro ⟨o, ho, h⟩
        rcases Finset.mem_insert.1 ho with rfl | ho
        · exact h1 h
        · exact h2 ⟨o, ho, h⟩
      rw [ladderFamilyResult_of_not_exists h3, Finset.sum_insert ha]
      by_cases hxy : x = p a ∧ y = q a
      · obtain ⟨rfl, rfl⟩ := hxy
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, ladderFamilyResult_of_not_exists h2]
        ring
      · rw [ite_eq_right hxy, ite_eq_right hxy, ladderFamilyResult_of_not_exists h2, zero_add]

/-- **A family of ladders.** Let $S$ be a finite set of indices. Suppose that for every
$o \in S$ the matrix $M$, the labelling $\ell_o$, the length $k$ and the vertices $p(o), q(o)$
satisfy the ladder specification; that for distinct $o, o' \in S$, no vertex labelled by
$\ell_o$ is labelled by $\ell_{o'}$; that for all $o, o' \in S$, $p(o)$ and $q(o)$ are not
labelled by $\ell_{o'}$; and that $(p(o), q(o)) = (p(o'), q(o'))$ implies $o = o'$. Then
$\operatorname{per}(M) = \operatorname{per}(N)$, where $N$ is the matrix equal to the identity in
the rows and columns of the ladder vertices of $S$, with entry $(p(o), q(o))$ equal to
$M_{p(o) q(o)} + 2^k - 1$ for each $o \in S$, and equal to $M$ elsewhere. -/
theorem pm_ladder_family (M : Matrix ι ι R) (lv : O → ι → Option (ℕ × Bool)) (k : ℕ)
    (p q : O → ι) (S : Finset O)
    (hspec : ∀ o ∈ S, LadderSpec M (lv o) k (p o) (q o))
    (hdisj : ∀ o ∈ S, ∀ o' ∈ S, o ≠ o' → ∀ x, (lv o x).isSome → lv o' x = none)
    (hpq : ∀ o ∈ S, ∀ o' ∈ S, lv o' (p o) = none ∧ lv o' (q o) = none)
    (hinj : ∀ o ∈ S, ∀ o' ∈ S, p o = p o' → q o = q o' → o = o') :
    pm M = pm (ladderFamilyResult M lv k p q S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    congr 1
    ext x y
    simp [ladderFamilyResult]
  | @insert a S ha ih =>
    have hm : ∀ o ∈ S, o ∈ insert a S := fun o ho => Finset.mem_insert_of_mem ho
    have hself : a ∈ insert a S := Finset.mem_insert_self a S
    have hne : ∀ o ∈ S, a ≠ o := fun o ho e => ha (e ▸ ho)
    rw [ih (fun o ho => hspec o (hm o ho))
      (fun o ho o' ho' => hdisj o (hm o ho) o' (hm o' ho'))
      (fun o ho o' ho' => hpq o (hm o ho) o' (hm o' ho'))
      (fun o ho o' ho' => hinj o (hm o ho) o' (hm o' ho')),
      pm_ladder ((hspec a hself).family
        (fun o ho x hx => hdisj a hself o (hm o ho) (hne o ho) x hx)
        (fun o ho x hx => hdisj o (hm o ho) a hself (Ne.symm (hne o ho)) x hx)
        (fun o ho => hpq o (hm o ho) a hself)
        (fun o ho => hpq a hself o (hm o ho))),
      ladderResult_ladderFamilyResult ha (fun o ho => hpq a hself o (hm o ho))]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
