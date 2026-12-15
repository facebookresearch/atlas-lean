/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Xor
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# A family of exclusive-or gadgets

Iterating `pm_xor` over a finite family of gadgets with pairwise disjoint vertices and distinct
port rows: the permanent is `2 ^ |S|` times the sum, over the sets `T ⊆ S`, of the permanents of
the matrices in which every gadget is isolated and, for `o ∈ T`, row `u o` is the unit row at
`u' o`, and for `o ∉ T`, row `v o` is the unit row at `v' o`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

variable {ι O : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq O]
variable {R : Type*} [CommRing R]

/-- **The matrix with a family of gadgets isolated.** For a square matrix $M$ indexed by $\iota$,
gadget maps $g(o) : \{0, 1, 2, 3\} \to \iota$, port maps $u, v, u', v'$ and finite sets $S, T$ of
gadget indices, the matrix whose entry $(x, y)$ is: $\delta_{xy}$ (one if $x = y$, zero otherwise)
if $x$ or $y$ is a vertex $g(o)(a)$ with $o \in S$; otherwise, if $x = u(o)$ for some $o \in S \cap
T$, one when $x = u(o)$ and $y = u'(o)$ for some $o \in S \cap T$ and zero otherwise; otherwise, if
$x = v(o)$ for some $o \in S \setminus T$, one when $x = v(o)$ and $y = v'(o)$ for some $o \in S
\setminus T$ and zero otherwise; and $M_{xy}$ in every other case. -/
def xorFamilyRest (M : Matrix ι ι R) (g : O → Fin 4 → ι) (u v u' v' : O → ι) (S T : Finset O) :
    Matrix ι ι R :=
  Matrix.of fun x y =>
    if ∃ o ∈ S, ∃ a, g o a = x ∨ g o a = y then (if x = y then 1 else 0)
    else if ∃ o ∈ S ∩ T, u o = x then (if ∃ o ∈ S ∩ T, u o = x ∧ u' o = y then 1 else 0)
    else if ∃ o ∈ S \ T, v o = x then (if ∃ o ∈ S \ T, v o = x ∧ v' o = y then 1 else 0)
    else M x y

section Lemmas

variable {M : Matrix ι ι R} {g : O → Fin 4 → ι} {u v u' v' : O → ι} {S T : Finset O} {x y : ι}

omit [Fintype ι] in
theorem xorFamilyRest_empty (T : Finset O) : xorFamilyRest M g u v u' v' ∅ T = M := by
  ext x y
  simp [xorFamilyRest]

omit [Fintype ι] in
theorem xorFamilyRest_apply_gadget (h : ∃ o ∈ S, ∃ a, g o a = x ∨ g o a = y) :
    xorFamilyRest M g u v u' v' S T x y = if x = y then 1 else 0 := by
  simp only [xorFamilyRest, Matrix.of_apply]
  rw [ite_eq_left h]

omit [Fintype ι] in
theorem xorFamilyRest_apply_u (hg : ¬ ∃ o ∈ S, ∃ a, g o a = x ∨ g o a = y)
    (hu : ∃ o ∈ S ∩ T, u o = x) :
    xorFamilyRest M g u v u' v' S T x y =
      if ∃ o ∈ S ∩ T, u o = x ∧ u' o = y then 1 else 0 := by
  simp only [xorFamilyRest, Matrix.of_apply]
  rw [ite_eq_right hg, ite_eq_left hu]

omit [Fintype ι] in
theorem xorFamilyRest_apply_v (hg : ¬ ∃ o ∈ S, ∃ a, g o a = x ∨ g o a = y)
    (hu : ¬ ∃ o ∈ S ∩ T, u o = x) (hv : ∃ o ∈ S \ T, v o = x) :
    xorFamilyRest M g u v u' v' S T x y =
      if ∃ o ∈ S \ T, v o = x ∧ v' o = y then 1 else 0 := by
  simp only [xorFamilyRest, Matrix.of_apply]
  rw [ite_eq_right hg, ite_eq_right hu, ite_eq_left hv]

omit [Fintype ι] in
theorem xorFamilyRest_apply_rest (hg : ¬ ∃ o ∈ S, ∃ a, g o a = x ∨ g o a = y)
    (hu : ¬ ∃ o ∈ S ∩ T, u o = x) (hv : ¬ ∃ o ∈ S \ T, v o = x) :
    xorFamilyRest M g u v u' v' S T x y = M x y := by
  simp only [xorFamilyRest, Matrix.of_apply]
  rw [ite_eq_right hg, ite_eq_right hu, ite_eq_right hv]

omit [Fintype ι] in
theorem xorFamilyRest_apply_of (hx : ∀ o ∈ S, ∀ a, g o a ≠ x) (hy : ∀ o ∈ S, ∀ a, g o a ≠ y)
    (hu : ∀ o ∈ S ∩ T, u o ≠ x) (hv : ∀ o ∈ S \ T, v o ≠ x) :
    xorFamilyRest M g u v u' v' S T x y = M x y :=
  xorFamilyRest_apply_rest (fun ⟨o, ho, a, h⟩ => h.elim (hx o ho a) (hy o ho a))
    (fun ⟨o, ho, h⟩ => hu o ho h) (fun ⟨o, ho, h⟩ => hv o ho h)

omit [Fintype ι] in
/- Isolating the gadgets of a family `S` keeps the exclusive-or hypotheses of a further gadget
`o` that is disjoint from them. -/
theorem xorSpec_xorFamilyRest {o : O} (h : XorSpec M (g o) (u o) (v o) (u' o) (v' o))
    (A1 : ∀ o' ∈ S, ∀ a b, g o a ≠ g o' b)
    (A2 : ∀ o' ∈ S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ v o ∧ g o' a ≠ u' o ∧ g o' a ≠ v' o)
    (A3 : ∀ o' ∈ S, ∀ a, g o a ≠ u o' ∧ g o a ≠ v o' ∧ g o a ≠ u' o' ∧ g o a ≠ v' o')
    (A4 : ∀ o' ∈ S, u o ≠ v o' ∧ u o' ≠ v o ∧ u o ≠ u o' ∧ v o ≠ v o') :
    XorSpec (xorFamilyRest M g u v u' v' S T) (g o) (u o) (v o) (u' o) (v' o) where
  inj := h.inj
  hu := h.hu
  hv := h.hv
  hu' := h.hu'
  hv' := h.hv'
  huv := h.huv
  huv' := h.huv'
  gad a b := by
    rw [xorFamilyRest_apply_of (fun o' ho' c => (A1 o' ho' a c).symm)
      (fun o' ho' c => (A1 o' ho' b c).symm)
      (fun o' ho' => (A3 o' (Finset.mem_inter.1 ho').1 a).1.symm)
      (fun o' ho' => (A3 o' (Finset.mem_sdiff.1 ho').1 a).2.1.symm), h.gad]
  out a j hj := by
    by_cases hJ : ∃ o' ∈ S, ∃ b, g o' b = j
    · obtain ⟨o', ho', b, rfl⟩ := hJ
      rw [xorFamilyRest_apply_gadget ⟨o', ho', b, Or.inr rfl⟩, ite_eq_right (A1 o' ho' a b),
        ite_eq_right (fun e => (A2 o' ho' b).2.2.2 e.2),
        ite_eq_right (fun e => (A2 o' ho' b).2.2.1 e.2), add_zero]
    · push Not at hJ
      rw [xorFamilyRest_apply_of (fun o' ho' c => (A1 o' ho' a c).symm) hJ
        (fun o' ho' => (A3 o' (Finset.mem_inter.1 ho').1 a).1.symm)
        (fun o' ho' => (A3 o' (Finset.mem_sdiff.1 ho').1 a).2.1.symm), h.out a j hj]
  inn i b hi := by
    by_cases hI : ∃ o' ∈ S, ∃ c, g o' c = i
    · obtain ⟨o', ho', c, rfl⟩ := hI
      rw [xorFamilyRest_apply_gadget ⟨o', ho', c, Or.inl rfl⟩, ite_eq_right (A1 o' ho' b c).symm,
        ite_eq_right (fun e => (A2 o' ho' c).1 e.1),
        ite_eq_right (fun e => (A2 o' ho' c).2.1 e.1), add_zero]
    · have hG : ¬ ∃ o' ∈ S, ∃ c, g o' c = i ∨ g o' c = g o b := fun ⟨o', ho', c, e⟩ =>
        e.elim (fun e => hI ⟨o', ho', c, e⟩) (fun e => A1 o' ho' b c e.symm)
      by_cases hU : ∃ o' ∈ S ∩ T, u o' = i
      · obtain ⟨o', ho', rfl⟩ := hU
        have hS := (Finset.mem_inter.1 ho').1
        rw [xorFamilyRest_apply_u hG ⟨o', ho', rfl⟩,
          ite_eq_right (fun ⟨o'', ho'', _, e⟩ =>
            (A3 o'' (Finset.mem_inter.1 ho'').1 b).2.2.1 e.symm),
          ite_eq_right (fun e => (A4 o' hS).2.2.1 e.1.symm),
          ite_eq_right (fun e => (A4 o' hS).2.1 e.1), add_zero]
      · by_cases hV : ∃ o' ∈ S \ T, v o' = i
        · obtain ⟨o', ho', rfl⟩ := hV
          have hS := (Finset.mem_sdiff.1 ho').1
          rw [xorFamilyRest_apply_v hG hU ⟨o', ho', rfl⟩,
            ite_eq_right (fun ⟨o'', ho'', _, e⟩ =>
              (A3 o'' (Finset.mem_sdiff.1 ho'').1 b).2.2.2 e.symm),
            ite_eq_right (fun e => (A4 o' hS).1 e.1.symm),
            ite_eq_right (fun e => (A4 o' hS).2.2.2 e.1.symm), add_zero]
        · rw [xorFamilyRest_apply_rest hG hU hV, h.inn i b hi]
  uu := by
    rw [xorFamilyRest_apply_of (fun o' ho' a => (A2 o' ho' a).1)
      (fun o' ho' a => (A2 o' ho' a).2.2.1)
      (fun o' ho' => (A4 o' (Finset.mem_inter.1 ho').1).2.2.1.symm)
      (fun o' ho' e => (A4 o' (Finset.mem_sdiff.1 ho').1).1 e.symm), h.uu]
  vv := by
    rw [xorFamilyRest_apply_of (fun o' ho' a => (A2 o' ho' a).2.1)
      (fun o' ho' a => (A2 o' ho' a).2.2.2)
      (fun o' ho' => (A4 o' (Finset.mem_inter.1 ho').1).2.1)
      (fun o' ho' => (A4 o' (Finset.mem_sdiff.1 ho').1).2.2.2.symm), h.vv]

omit [Fintype ι] in
theorem forall_insert_facts {o : O} (h : XorSpec M (g o) (u o) (v o) (u' o) (v' o))
    (A2 : ∀ o' ∈ S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ v o ∧ g o' a ≠ u' o ∧ g o' a ≠ v' o) :
    ∀ o' ∈ insert o S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ u' o ∧ g o' a ≠ v o ∧ g o' a ≠ v' o := by
  intro o' ho' a
  rcases Finset.mem_insert.1 ho' with rfl | ho'
  · exact ⟨h.hu a, h.hu' a, h.hv a, h.hv' a⟩
  · have := A2 o' ho' a
    exact ⟨this.1, this.2.2.1, this.2.1, this.2.2.2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem not_gadget_insert {o : O} (hgo : ¬ ((∃ a, g o a = x) ∨ (∃ a, g o a = y)))
    (hgS : ¬ ∃ o' ∈ S, ∃ a, g o' a = x ∨ g o' a = y) :
    ¬ ∃ o' ∈ insert o S, ∃ a, g o' a = x ∨ g o' a = y := by
  rw [Finset.exists_mem_insert]
  rintro (⟨a, e | e⟩ | hh)
  exacts [hgo (Or.inl ⟨a, e⟩), hgo (Or.inr ⟨a, e⟩), hgS hh]

omit [Fintype ι] [DecidableEq ι] in
theorem gadget_insert {o : O} (hgo : (∃ a, g o a = x) ∨ (∃ a, g o a = y)) :
    ∃ o' ∈ insert o S, ∃ a, g o' a = x ∨ g o' a = y := by
  rcases hgo with ⟨a, e⟩ | ⟨a, e⟩
  exacts [⟨o, Finset.mem_insert_self _ _, a, Or.inl e⟩,
    ⟨o, Finset.mem_insert_self _ _, a, Or.inr e⟩]

omit [Fintype ι] in
/- Forcing the edge `u o → u' o` of a gadget `o` disjoint from the family `S` adds `o` to both
the family and the set of forced edges `u → u'`. -/
theorem xorRest_xorFamilyRest_u {o : O} (ho : o ∉ S)
    (h : XorSpec M (g o) (u o) (v o) (u' o) (v' o))
    (A2 : ∀ o' ∈ S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ v o ∧ g o' a ≠ u' o ∧ g o' a ≠ v' o)
    (A4 : ∀ o' ∈ S, u o ≠ v o' ∧ u o' ≠ v o ∧ u o ≠ u o' ∧ v o ≠ v o') :
    (xorRest (xorFamilyRest M g u v u' v' S T) (g o)).updateRow (u o) (Pi.single (u' o) 1) =
      xorFamilyRest M g u v u' v' (insert o S) (insert o T) := by
  have G1 := forall_insert_facts h A2
  have hI : insert o S ∩ insert o T = insert o (S ∩ T) := (Finset.insert_inter_distrib _ _ _).symm
  have hD : insert o S \ insert o T = S \ T := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hz | hz, hzT⟩
      · exact absurd (Or.inl hz) hzT
      · exact ⟨hz, fun h => hzT (Or.inr h)⟩
    · rintro ⟨hz, hzT⟩
      refine ⟨Or.inr hz, ?_⟩
      rintro (rfl | h)
      exacts [ho hz, hzT h]
  ext x y
  rw [Matrix.updateRow_apply]
  by_cases hx : x = u o
  · subst hx
    rw [ite_eq_left rfl]
    by_cases hy : ∃ o' ∈ insert o S, ∃ a, g o' a = y
    · obtain ⟨o', ho', a, rfl⟩ := hy
      rw [xorFamilyRest_apply_gadget ⟨o', ho', a, Or.inr rfl⟩]
      simp [(G1 o' ho' a).2.1, (G1 o' ho' a).1.symm]
    · have hgI : ¬ ∃ o' ∈ insert o S, ∃ a, g o' a = u o ∨ g o' a = y :=
        fun ⟨o', ho', a, e⟩ => e.elim (G1 o' ho' a).1 (fun e => hy ⟨o', ho', a, e⟩)
      rw [xorFamilyRest_apply_u hgI ⟨o, Finset.mem_inter.2 ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_self _ _⟩, rfl⟩, Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [hI, Finset.exists_mem_insert]
      constructor
      · rintro rfl
        exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨-, e⟩ | ⟨o'', ho'', e, -⟩)
        · exact e.symm
        · exact absurd e.symm (A4 o'' (Finset.mem_inter.1 ho'').1).2.2.1
  · rw [ite_eq_right hx]
    simp only [xorRest, Matrix.of_apply]
    by_cases hgo : (∃ a, g o a = x) ∨ (∃ a, g o a = y)
    · rw [ite_eq_left hgo, xorFamilyRest_apply_gadget (gadget_insert hgo)]
    · rw [ite_eq_right hgo]
      by_cases hgS : ∃ o' ∈ S, ∃ a, g o' a = x ∨ g o' a = y
      · obtain ⟨o', ho', hh⟩ := hgS
        rw [xorFamilyRest_apply_gadget ⟨o', ho', hh⟩,
          xorFamilyRest_apply_gadget ⟨o', Finset.mem_insert_of_mem ho', hh⟩]
      · have hgI := not_gadget_insert hgo hgS
        by_cases hU : ∃ o' ∈ S ∩ T, u o' = x
        · have hU' : ∃ o' ∈ insert o S ∩ insert o T, u o' = x := by
            rw [hI, Finset.exists_mem_insert]
            exact Or.inr hU
          rw [xorFamilyRest_apply_u hgS hU, xorFamilyRest_apply_u hgI hU']
          refine if_congr ?_ rfl rfl
          rw [hI, Finset.exists_mem_insert]
          exact ⟨Or.inr, fun hh => hh.elim (fun e => absurd e.1.symm hx) id⟩
        · have hU' : ¬ ∃ o' ∈ insert o S ∩ insert o T, u o' = x := by
            rw [hI, Finset.exists_mem_insert]
            rintro (e | hh)
            exacts [hx e.symm, hU hh]
          by_cases hV : ∃ o' ∈ S \ T, v o' = x
          · rw [xorFamilyRest_apply_v hgS hU hV,
              xorFamilyRest_apply_v hgI hU' (by rw [hD]; exact hV), hD]
          · rw [xorFamilyRest_apply_rest hgS hU hV,
              xorFamilyRest_apply_rest hgI hU' (by rw [hD]; exact hV)]

omit [Fintype ι] in
/- Forcing the edge `v o → v' o` of a gadget `o` disjoint from the family `S` adds `o` to the
family and to the set of forced edges `v → v'`. -/
theorem xorRest_xorFamilyRest_v {o : O} (ho : o ∉ S) (hT : T ⊆ S)
    (h : XorSpec M (g o) (u o) (v o) (u' o) (v' o))
    (A2 : ∀ o' ∈ S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ v o ∧ g o' a ≠ u' o ∧ g o' a ≠ v' o)
    (A4 : ∀ o' ∈ S, u o ≠ v o' ∧ u o' ≠ v o ∧ u o ≠ u o' ∧ v o ≠ v o') :
    (xorRest (xorFamilyRest M g u v u' v' S T) (g o)).updateRow (v o) (Pi.single (v' o) 1) =
      xorFamilyRest M g u v u' v' (insert o S) T := by
  have G1 := forall_insert_facts h A2
  have hoT : o ∉ T := fun h => ho (hT h)
  have hI : insert o S ∩ T = S ∩ T := Finset.insert_inter_of_notMem hoT
  have hD : insert o S \ T = insert o (S \ T) := Finset.insert_sdiff_of_notMem _ hoT
  ext x y
  rw [Matrix.updateRow_apply]
  by_cases hx : x = v o
  · subst hx
    rw [ite_eq_left rfl]
    by_cases hy : ∃ o' ∈ insert o S, ∃ a, g o' a = y
    · obtain ⟨o', ho', a, rfl⟩ := hy
      rw [xorFamilyRest_apply_gadget ⟨o', ho', a, Or.inr rfl⟩]
      simp [(G1 o' ho' a).2.2.2, (G1 o' ho' a).2.2.1.symm]
    · have hgI : ¬ ∃ o' ∈ insert o S, ∃ a, g o' a = v o ∨ g o' a = y :=
        fun ⟨o', ho', a, e⟩ => e.elim (G1 o' ho' a).2.2.1 (fun e => hy ⟨o', ho', a, e⟩)
      have hU' : ¬ ∃ o' ∈ insert o S ∩ T, u o' = v o := by
        rw [hI]
        rintro ⟨o', ho', e⟩
        exact (A4 o' (Finset.mem_inter.1 ho').1).2.1 e
      rw [xorFamilyRest_apply_v hgI hU' ⟨o, by rw [hD]; exact Finset.mem_insert_self _ _, rfl⟩,
        Pi.single_apply]
      refine if_congr ?_ rfl rfl
      rw [hD, Finset.exists_mem_insert]
      constructor
      · rintro rfl
        exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨-, e⟩ | ⟨o'', ho'', e, -⟩)
        · exact e.symm
        · exact absurd e.symm (A4 o'' (Finset.mem_sdiff.1 ho'').1).2.2.2
  · rw [ite_eq_right hx]
    simp only [xorRest, Matrix.of_apply]
    by_cases hgo : (∃ a, g o a = x) ∨ (∃ a, g o a = y)
    · rw [ite_eq_left hgo, xorFamilyRest_apply_gadget (gadget_insert hgo)]
    · rw [ite_eq_right hgo]
      by_cases hgS : ∃ o' ∈ S, ∃ a, g o' a = x ∨ g o' a = y
      · obtain ⟨o', ho', hh⟩ := hgS
        rw [xorFamilyRest_apply_gadget ⟨o', ho', hh⟩,
          xorFamilyRest_apply_gadget ⟨o', Finset.mem_insert_of_mem ho', hh⟩]
      · have hgI := not_gadget_insert hgo hgS
        by_cases hU : ∃ o' ∈ S ∩ T, u o' = x
        · rw [xorFamilyRest_apply_u hgS hU, xorFamilyRest_apply_u hgI (by rw [hI]; exact hU), hI]
        · have hU' : ¬ ∃ o' ∈ insert o S ∩ T, u o' = x := by
            rw [hI]
            exact hU
          by_cases hV : ∃ o' ∈ S \ T, v o' = x
          · have hV' : ∃ o' ∈ insert o S \ T, v o' = x := by
              rw [hD, Finset.exists_mem_insert]
              exact Or.inr hV
            rw [xorFamilyRest_apply_v hgS hU hV, xorFamilyRest_apply_v hgI hU' hV']
            refine if_congr ?_ rfl rfl
            rw [hD, Finset.exists_mem_insert]
            exact ⟨Or.inr, fun hh => hh.elim (fun e => absurd e.1.symm hx) id⟩
          · have hV' : ¬ ∃ o' ∈ insert o S \ T, v o' = x := by
              rw [hD, Finset.exists_mem_insert]
              rintro (e | hh)
              exacts [hx e.symm, hV hh]
            rw [xorFamilyRest_apply_rest hgS hU hV, xorFamilyRest_apply_rest hgI hU' hV']

end Lemmas

/-- **A family of exclusive-or gadgets.** Let $S$ be a finite set of gadget indices such that, for
every $o \in S$, the matrix $M$, the gadget map $g(o)$ and the ports $u(o), v(o), u'(o), v'(o)$
satisfy the hypotheses of the exclusive-or lemma, and for all $o, o' \in S$: $u(o) \ne v(o')$;
and if $o \ne o'$, then $g(o)(a) \ne g(o')(b)$ for all $a, b$, no vertex $g(o)(a)$ is one of
$u(o'), v(o'), u'(o'), v'(o')$, $u(o) \ne u(o')$ and $v(o) \ne v(o')$. Then
$\operatorname{per}(M) = 2^{|S|} \sum_{T \subseteq S} \operatorname{per}(R_T)$, where $R_T$ is the
matrix equal to the identity in the rows and columns of the gadget vertices of $S$, with row
$u(o)$ the unit row at $u'(o)$ for $o \in T$, row $v(o)$ the unit row at $v'(o)$ for
$o \in S \setminus T$, and equal to $M$ elsewhere. -/
theorem pm_xor_family (M : Matrix ι ι R) (g : O → Fin 4 → ι) (u v u' v' : O → ι) (S : Finset O)
    (hspec : ∀ o ∈ S, XorSpec M (g o) (u o) (v o) (u' o) (v' o))
    (hg : ∀ o ∈ S, ∀ o' ∈ S, o ≠ o' → ∀ a b, g o a ≠ g o' b)
    (hport : ∀ o ∈ S, ∀ o' ∈ S, o ≠ o' → ∀ a,
      g o a ≠ u o' ∧ g o a ≠ v o' ∧ g o a ≠ u' o' ∧ g o a ≠ v' o')
    (hrow : ∀ o ∈ S, ∀ o' ∈ S, u o ≠ v o' ∧ (o ≠ o' → u o ≠ u o' ∧ v o ≠ v o')) :
    pm M = 2 ^ S.card * ∑ T ∈ S.powerset, pm (xorFamilyRest M g u v u' v' S T) := by
  induction S using Finset.induction_on with
  | empty => simp [xorFamilyRest_empty]
  | insert o S ho ih =>
    have hS : ∀ o' ∈ S, o' ∈ insert o S := fun o' h => Finset.mem_insert_of_mem h
    have hoS : o ∈ insert o S := Finset.mem_insert_self o S
    have hne : ∀ o' ∈ S, o ≠ o' := fun o' h e => ho (e ▸ h)
    have h := hspec o hoS
    have A1 : ∀ o' ∈ S, ∀ a b, g o a ≠ g o' b := fun o' h' =>
      hg o hoS o' (hS o' h') (hne o' h')
    have A2 : ∀ o' ∈ S, ∀ a, g o' a ≠ u o ∧ g o' a ≠ v o ∧ g o' a ≠ u' o ∧ g o' a ≠ v' o :=
      fun o' h' => hport o' (hS o' h') o hoS (hne o' h').symm
    have A3 : ∀ o' ∈ S, ∀ a, g o a ≠ u o' ∧ g o a ≠ v o' ∧ g o a ≠ u' o' ∧ g o a ≠ v' o' :=
      fun o' h' => hport o hoS o' (hS o' h') (hne o' h')
    have A4 : ∀ o' ∈ S, u o ≠ v o' ∧ u o' ≠ v o ∧ u o ≠ u o' ∧ v o ≠ v o' := fun o' h' =>
      ⟨(hrow o hoS o' (hS o' h')).1, (hrow o' (hS o' h') o hoS).1,
        ((hrow o hoS o' (hS o' h')).2 (hne o' h')).1,
        ((hrow o hoS o' (hS o' h')).2 (hne o' h')).2⟩
    have key : ∀ T ∈ S.powerset, pm (xorFamilyRest M g u v u' v' S T) =
        2 * pm (xorFamilyRest M g u v u' v' (insert o S) (insert o T)) +
          2 * pm (xorFamilyRest M g u v u' v' (insert o S) T) := fun T hT => by
      rw [pm_xor (xorSpec_xorFamilyRest h A1 A2 A3 A4), xorRest_xorFamilyRest_u ho h A2 A4,
        xorRest_xorFamilyRest_v ho (Finset.mem_powerset.1 hT) h A2 A4]
    rw [ih (fun o' h' => hspec o' (hS o' h'))
        (fun o₁ h₁ o₂ h₂ => hg o₁ (hS o₁ h₁) o₂ (hS o₂ h₂))
        (fun o₁ h₁ o₂ h₂ => hport o₁ (hS o₁ h₁) o₂ (hS o₂ h₂))
        (fun o₁ h₁ o₂ h₂ => hrow o₁ (hS o₁ h₁) o₂ (hS o₂ h₂)),
      Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_powerset_insert ho, Finset.card_insert_of_notMem ho]
    ring

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
