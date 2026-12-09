/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Configuration

/-!
# Projective completion of an affine plane

In the namespace `WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted`,
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.AffinePlane` specifies affine
incidence, `WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.AffineParallel` is
equality-or-disjointness parallelism, and
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.IsParallelClass` represents its
classes as sets of lines.
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.CompletionPoint`,
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.CompletionLine`, and
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.CompletionMembership` adjoin ideal
points and a line at infinity.
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.DeletedPoint`,
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.DeletedLine`, and
`WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.DeletedMembership` remove a line
and its incident points.

## Main results

* `WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted.projective_completion_of_affine_plane`:
  parallelism is an equivalence relation, completion is projective, and deletion of any
  projective line is affine with a canonical incidence-preserving completion isomorphism.

## References

* R. Hartshorne, _Foundations of Projective Geometry_, W. A. Benjamin, 1967,
  Ch. 1, §1, Propositions 1.2–1.3, pp. 6–10.
* H. S. M. Coxeter, _Projective Geometry_, 2nd ed., Springer, 1987, Ch. 2, §2.1,
  <https://doi.org/10.1007/978-1-4612-6385-2>.
-/

@[expose] public section

namespace WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

set_option autoImplicit false

class AffinePlane (A LA : Type*) [Membership A LA] : Prop where
  line_unique : ∀ P Q : A, P ≠ Q → ∃! ℓ : LA, P ∈ ℓ ∧ Q ∈ ℓ
  playfair : ∀ (ℓ : LA) (P : A), P ∉ ℓ → ∃! ℓ' : LA, P ∈ ℓ' ∧ ∀ Q : A, Q ∈ ℓ → Q ∈ ℓ' → False
  exists_noncollinear :
    ∃ P Q R : A, P ≠ Q ∧ Q ≠ R ∧ P ≠ R ∧ ∀ ℓ : LA, P ∈ ℓ → Q ∈ ℓ → R ∈ ℓ → False

def AffineParallel (A LA : Type*) [Membership A LA] (ℓ₁ ℓ₂ : LA) : Prop :=
  ℓ₁ = ℓ₂ ∨ ∀ Q : A, Q ∈ ℓ₁ → Q ∈ ℓ₂ → False

def IsParallelClass (A LA : Type*) [Membership A LA] (S : Set LA) : Prop :=
  ∃ ℓ : LA, S = {ℓ' : LA | AffineParallel A LA ℓ ℓ'}

abbrev CompletionPoint (A LA : Type*) [Membership A LA] :=
  A ⊕ { S : Set LA // IsParallelClass A LA S }

abbrev CompletionLine (LA : Type*) :=
  Option LA

instance CompletionMembership (A LA : Type*) [Membership A LA] :
    Membership (CompletionPoint A LA) (CompletionLine LA) where
  mem := fun l p =>
    match p, l with
    | Sum.inl _, none => False
    | Sum.inr _, none => True
    | Sum.inl P, some ℓ => P ∈ ℓ
    | Sum.inr S, some ℓ => ℓ ∈ S.val

abbrev DeletedPoint (P' L' : Type*) [Membership P' L'] (m : L') :=
  { P : P' // P ∉ m }

abbrev DeletedLine (L' : Type*) (m : L') :=
  { ℓ : L' // ℓ ≠ m }

instance DeletedMembership (P' L' : Type*) [Membership P' L'] (m : L') :
    Membership (DeletedPoint P' L' m) (DeletedLine L' m) where
  mem := fun l p => p.val ∈ l.val

private theorem affine_eq_or_eq {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    {P Q : A} {l k : LA} (hP : P ∈ l) (hQ : Q ∈ l) (hP' : P ∈ k) (hQ' : Q ∈ k) :
    P = Q ∨ l = k := by
  classical
  by_cases h : P = Q
  · exact Or.inl h
  · obtain ⟨j, _, hj⟩ := AffinePlane.line_unique (LA := LA) P Q h
    exact Or.inr ((hj l ⟨hP, hQ⟩).trans (hj k ⟨hP', hQ'⟩).symm)

private theorem affine_off {A LA : Type*} [Membership A LA] [AffinePlane A LA] (l : LA) :
    ∃ P : A, P ∉ l := by
  classical
  obtain ⟨P, Q, R, _, _, _, h⟩ := AffinePlane.exists_noncollinear (A := A) (LA := LA)
  by_cases hP : P ∈ l
  · by_cases hQ : Q ∈ l
    · exact ⟨R, h l hP hQ⟩
    · exact ⟨Q, hQ⟩
  · exact ⟨P, hP⟩

private theorem parallel_symm {A LA : Type*} [Membership A LA] {l k : LA}
    (h : AffineParallel A LA l k) : AffineParallel A LA k l := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (fun P hP hP' => h P hP' hP)

private theorem parallel_through {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (l : LA) (P : A) : ∃! k : LA, P ∈ k ∧ AffineParallel A LA l k := by
  classical
  by_cases h : P ∈ l
  · refine ⟨l, ⟨h, Or.inl rfl⟩, ?_⟩
    intro k hk
    rcases hk.2 with hk' | hk'
    · exact hk'.symm
    · exact False.elim (hk' P h hk.1)
  · obtain ⟨k, hk, hu⟩ := AffinePlane.playfair l P h
    refine ⟨k, ⟨hk.1, Or.inr hk.2⟩, ?_⟩
    intro j hj
    rcases hj.2 with hj' | hj'
    · exact False.elim (h (hj' ▸ hj.1))
    · exact hu j ⟨hj.1, hj'⟩

private theorem parallel_trans {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    {l k j : LA} (hlk : AffineParallel A LA l k) (hkj : AffineParallel A LA k j) :
    AffineParallel A LA l j := by
  classical
  by_cases h : ∃ P : A, P ∈ l ∧ P ∈ j
  · obtain ⟨P, hP, hP'⟩ := h
    obtain ⟨t, _, ht⟩ := parallel_through k P
    exact Or.inl ((ht l ⟨hP, parallel_symm hlk⟩).trans (ht j ⟨hP', hkj⟩).symm)
  · exact Or.inr (fun P hP hP' => h ⟨P, hP, hP'⟩)

private def ideal {A LA : Type*} [Membership A LA] (l : LA) :
    { S : Set LA // IsParallelClass A LA S } :=
  ⟨{k | AffineParallel A LA l k}, l, rfl⟩

private theorem class_eq {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (S : { S : Set LA // IsParallelClass A LA S }) {l : LA} (hl : l ∈ S.val) :
    S = ideal (A := A) l := by
  obtain ⟨k, hk⟩ := S.property
  apply Subtype.ext
  rw [hk] at hl ⊢
  ext j
  exact ⟨fun hj => parallel_trans (parallel_symm hl) hj,
    fun hj => parallel_trans hl hj⟩

private theorem class_unique {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (S T : { S : Set LA // IsParallelClass A LA S }) {l : LA}
    (hl : l ∈ S.val) (hl' : l ∈ T.val) : S = T :=
  (class_eq S hl).trans (class_eq T hl').symm

private theorem class_through {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (S : { S : Set LA // IsParallelClass A LA S }) (P : A) :
    ∃! l : LA, P ∈ l ∧ l ∈ S.val := by
  obtain ⟨k, hk⟩ := S.property
  simpa only [hk, Set.mem_ofPred_eq] using parallel_through k P

private theorem completion_eq_or_eq {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    {P Q : CompletionPoint A LA} {l k : CompletionLine LA}
    (hP : P ∈ l) (hQ : Q ∈ l) (hP' : P ∈ k) (hQ' : Q ∈ k) : P = Q ∨ l = k := by
  cases P with
  | inl P =>
    cases l with
    | none => exact False.elim hP
    | some l =>
      cases k with
      | none => exact False.elim hP'
      | some k =>
        cases Q with
        | inl Q =>
          exact (affine_eq_or_eq (A := A) (LA := LA) hP hQ hP' hQ').imp
            (congrArg Sum.inl) (congrArg some)
        | inr S =>
          obtain ⟨j, _, hj⟩ := class_through S P
          exact Or.inr (congrArg some ((hj l ⟨hP, hQ⟩).trans (hj k ⟨hP', hQ'⟩).symm))
  | inr S =>
    cases Q with
    | inl Q =>
      cases l with
      | none => exact False.elim hQ
      | some l =>
        cases k with
        | none => exact False.elim hQ'
        | some k =>
          obtain ⟨j, _, hj⟩ := class_through S Q
          exact Or.inr (congrArg some ((hj l ⟨hQ, hP⟩).trans (hj k ⟨hQ', hP'⟩).symm))
    | inr T =>
      cases l with
      | some l => exact Or.inl (congrArg Sum.inr (class_unique S T hP hQ))
      | none =>
        cases k with
        | none => exact Or.inr rfl
        | some k => exact Or.inl (congrArg Sum.inr (class_unique S T hP' hQ'))

private theorem completion_join {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (P Q : CompletionPoint A LA) (h : P ≠ Q) :
    ∃ l : CompletionLine LA, P ∈ l ∧ Q ∈ l := by
  cases P with
  | inl P =>
    cases Q with
    | inl Q =>
      obtain ⟨l, hl, _⟩ :=
        AffinePlane.line_unique (LA := LA) P Q (fun h' => h (congrArg Sum.inl h'))
      exact ⟨some l, hl⟩
    | inr S =>
      obtain ⟨l, hl, _⟩ := class_through S P
      exact ⟨some l, hl⟩
  | inr S =>
    cases Q with
    | inl Q =>
      obtain ⟨l, hl, _⟩ := class_through S Q
      exact ⟨some l, hl.2, hl.1⟩
    | inr T => exact ⟨none, trivial, trivial⟩

private theorem completion_meet {A LA : Type*} [Membership A LA] [AffinePlane A LA]
    (l k : CompletionLine LA) (h : l ≠ k) :
    ∃ P : CompletionPoint A LA, P ∈ l ∧ P ∈ k := by
  classical
  cases l with
  | none =>
    cases k with
    | none => exact False.elim (h rfl)
    | some k => exact ⟨Sum.inr (ideal (A := A) k), trivial, Or.inl rfl⟩
  | some l =>
    cases k with
    | none => exact ⟨Sum.inr (ideal (A := A) l), Or.inl rfl, trivial⟩
    | some k =>
      by_cases hp : AffineParallel A LA l k
      · exact ⟨Sum.inr (ideal (A := A) l), Or.inl rfl, hp⟩
      · have hm : ∃ P : A, P ∈ l ∧ P ∈ k := by
          by_contra hm
          exact hp (Or.inr (fun P hP hP' => hm ⟨P, hP, hP'⟩))
        obtain ⟨P, hP⟩ := hm
        exact ⟨Sum.inl P, hP⟩

private theorem affine_triangle {A LA : Type*} [Membership A LA] [AffinePlane A LA] :
    ∃ (P Q R : A) (l k j : LA),
      P ∈ l ∧ Q ∈ l ∧ P ∈ k ∧ R ∈ k ∧ Q ∈ j ∧ R ∈ j ∧
        R ∉ l ∧ Q ∉ k ∧ P ∉ j := by
  obtain ⟨P, Q, R, hPQ, hQR, hPR, hn⟩ := AffinePlane.exists_noncollinear (A := A) (LA := LA)
  obtain ⟨l, hl, _⟩ := AffinePlane.line_unique (LA := LA) P Q hPQ
  obtain ⟨k, hk, _⟩ := AffinePlane.line_unique (LA := LA) P R hPR
  obtain ⟨j, hj, _⟩ := AffinePlane.line_unique (LA := LA) Q R hQR
  exact ⟨P, Q, R, l, k, j, hl.1, hl.2, hk.1, hk.2, hj.1, hj.2,
    hn l hl.1 hl.2, fun h => hn k hk.1 h hk.2, fun h => hn j h hj.1 hj.2⟩

private theorem completion_plane {A LA : Type*} [Membership A LA] [AffinePlane A LA] :
    Nonempty (Configuration.ProjectivePlane (CompletionPoint A LA) (CompletionLine LA)) := by
  classical
  obtain ⟨P, Q, R, l, k, j, hPl, hQl, hPk, hRk, hQj, hRj, hRl, hQk, _⟩ :=
    affine_triangle (A := A) (LA := LA)
  have hlj : ¬ AffineParallel A LA j l := by
    rintro (h | h)
    · exact hRl (h ▸ hRj)
    · exact h Q hQj hQl
  have hkj : ¬ AffineParallel A LA j k := by
    rintro (h | h)
    · exact hQk (h ▸ hQj)
    · exact h R hRj hRk
  refine ⟨{
    exists_point := ?_
    exists_line := ?_
    eq_or_eq := fun h₁ h₂ h₃ h₄ => completion_eq_or_eq h₁ h₂ h₃ h₄
    mkPoint := fun {l k} h => Classical.choose (completion_meet l k h)
    mkPoint_ax := fun {l k} h => Classical.choose_spec (completion_meet l k h)
    mkLine := fun {P Q} h => Classical.choose (completion_join P Q h)
    mkLine_ax := fun {P Q} h => Classical.choose_spec (completion_join P Q h)
    exists_config := ?_ }⟩
  · intro t
    cases t with
    | none => exact ⟨Sum.inl P, not_false⟩
    | some t =>
      obtain ⟨T, hT⟩ := affine_off t
      exact ⟨Sum.inl T, hT⟩
  · intro T
    cases T with
    | inl T => exact ⟨none, not_false⟩
    | inr S =>
      by_cases hl : l ∈ S.val
      · refine ⟨some j, ?_⟩
        intro hj
        have he := (class_eq S hl).symm.trans (class_eq S hj)
        have hm : l ∈ (ideal (A := A) j).val := by
          rw [← he]
          exact Or.inl rfl
        exact hlj hm
      · exact ⟨some l, hl⟩
  · exact ⟨Sum.inr (ideal (A := A) j), Sum.inl P, Sum.inl Q, none, some l, some k,
      hlj, hkj, not_false, hPl, hPk, not_false, hQl, hQk⟩

open Configuration Configuration.Nondegenerate Configuration.HasPoints Configuration.HasLines

private theorem projective_projection {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (b m : L) (O : P) (hOb : O ∉ b) (hOm : O ∉ m) :
    ∃ f : {X : P // X ∈ b} → {X : P // X ∈ m}, Function.Injective f := by
  classical
  have hn (X : {X : P // X ∈ b}) : O ≠ X.val := fun h => hOb (h ▸ X.property)
  let k (X : {X : P // X ∈ b}) : L := mkLine (L := L) (hn X)
  have hk (X : {X : P // X ∈ b}) : O ∈ k X ∧ X.val ∈ k X := mkLine_ax (hn X)
  have hkm (X : {X : P // X ∈ b}) : k X ≠ m := fun h => hOm (h ▸ (hk X).1)
  let f (X : {X : P // X ∈ b}) : {X : P // X ∈ m} :=
    ⟨mkPoint (P := P) (hkm X), (mkPoint_ax (hkm X)).2⟩
  refine ⟨f, ?_⟩
  intro X Y h
  have hXY : (f X).val = (f Y).val := congrArg Subtype.val h
  have hFY : (f Y).val ∈ k Y := (mkPoint_ax (hkm Y)).1
  have hFXY : (f X).val ∈ k Y := hXY.symm ▸ hFY
  have he : k X = k Y :=
    (eq_or_eq (hk X).1 (mkPoint_ax (hkm X)).1 (hk Y).1
      hFXY).resolve_left
      (fun h => hOm (h.symm ▸ (f X).property))
  apply Subtype.ext
  exact (eq_or_eq X.property Y.property (hk X).2 (he.symm ▸ (hk Y).2)).resolve_right
    (fun h => hOb (h.symm ▸ (hk X).1))

private theorem projective_three {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) :
    ∃ B C D : P, B ∈ m ∧ C ∈ m ∧ D ∈ m ∧ B ≠ C ∧ C ≠ D ∧ B ≠ D := by
  classical
  obtain ⟨A, B, C, a, b, c, hAb, hAc, hBa, hBb, hBc, hCa, hCb, hCc⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have hab : a ≠ b := fun h => hBa (h.symm ▸ hBb)
  have hac : a ≠ c := fun h => hBa (h.symm ▸ hBc)
  have hbc : b ≠ c := fun h => hCc (h ▸ hCb)
  let D : P := mkPoint hab
  have hDa : D ∈ a := (mkPoint_ax hab).1
  have hDb : D ∈ b := (mkPoint_ax hab).2
  have hBC : B ≠ C := fun h => hCc (h ▸ hBc)
  have hBD : B ≠ D := fun h => hBa (h.symm ▸ hDa)
  have hCD : C ≠ D := fun h => hCa (h.symm ▸ hDa)
  have hDc : D ∉ c := by
    intro h
    have he : D = B := (eq_or_eq hDb hBb h hBc).resolve_right hbc
    exact hBa (he ▸ hDa)
  let E : P := mkPoint hac
  have hEa : E ∈ a := (mkPoint_ax hac).1
  have hEc : E ∈ c := (mkPoint_ax hac).2
  have hEb : E ∉ b := by
    intro h
    have he : E = B := (eq_or_eq h hBb hEc hBc).resolve_right hbc
    exact hBa (he ▸ hEa)
  have hO : ∃ O : P, O ∉ b ∧ O ∉ m := by
    by_cases hAm : A ∈ m
    · by_cases hEm : E ∈ m
      · have hbm : b ≠ m := fun h => hAb (h.symm ▸ hAm)
        have hX : ∃ X : P, X ∈ b ∧ X ∉ c ∧ X ∉ m := by
          by_cases hCm : C ∈ m
          · refine ⟨D, hDb, hDc, ?_⟩
            intro hDm
            exact hbm ((eq_or_eq hCb hDb hCm hDm).resolve_left hCD)
          · exact ⟨C, hCb, hCc, hCm⟩
        obtain ⟨X, hXb, hXc, hXm⟩ := hX
        have hAX : A ≠ X := fun h => hAb (h.symm ▸ hXb)
        let t : L := mkLine hAX
        have hAt : A ∈ t := (mkLine_ax hAX).1
        have hXt : X ∈ t := (mkLine_ax hAX).2
        have htc : t ≠ c := fun h => hAc (h ▸ hAt)
        let O : P := mkPoint htc
        have hOt : O ∈ t := (mkPoint_ax htc).1
        have hOc : O ∈ c := (mkPoint_ax htc).2
        refine ⟨O, ?_, ?_⟩
        · intro hOb
          have he : O = X := (eq_or_eq hOb hXb hOt hXt).resolve_right
            (fun h => hAb (h.symm ▸ hAt))
          exact hXc (he ▸ hOc)
        · intro hOm
          have he : O = A := (eq_or_eq hOm hAm hOt hAt).resolve_right
            (fun h => hXm (h.symm ▸ hXt))
          exact hAc (he ▸ hOc)
      · exact ⟨E, hEb, hEm⟩
    · exact ⟨A, hAb, hAm⟩
  obtain ⟨O, hOb, hOm⟩ := hO
  obtain ⟨f, hf⟩ := projective_projection b m O hOb hOm
  refine ⟨(f ⟨B, hBb⟩).val, (f ⟨C, hCb⟩).val, (f ⟨D, hDb⟩).val,
    (f ⟨B, hBb⟩).property, (f ⟨C, hCb⟩).property, (f ⟨D, hDb⟩).property, ?_, ?_, ?_⟩
  · intro h
    exact hBC (congrArg Subtype.val (hf (Subtype.ext h)))
  · intro h
    exact hCD (congrArg Subtype.val (hf (Subtype.ext h)))
  · intro h
    exact hBD (congrArg Subtype.val (hf (Subtype.ext h)))

private theorem projective_third {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) (X Y : P) :
    ∃ Z : P, Z ∈ m ∧ Z ≠ X ∧ Z ≠ Y := by
  classical
  obtain ⟨B, C, D, hB, hC, hD, hBC, hCD, hBD⟩ := projective_three m
  by_cases hBX : B = X
  · by_cases hCY : C = Y
    · exact ⟨D, hD, fun h => hBD (hBX.trans h.symm), fun h => hCD (hCY.trans h.symm)⟩
    · by_cases hCX : C = X
      · exact False.elim (hBC (hBX.trans hCX.symm))
      · exact ⟨C, hC, hCX, hCY⟩
  · by_cases hBY : B = Y
    · by_cases hCX : C = X
      · exact ⟨D, hD, fun h => hCD (hCX.trans h.symm), fun h => hBD (hBY.trans h.symm)⟩
      · by_cases hCY : C = Y
        · exact False.elim (hBC (hBY.trans hCY.symm))
        · exact ⟨C, hC, hCX, hCY⟩
    · exact ⟨B, hB, hBX, hBY⟩

private theorem projective_off_two {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (l m : L) : ∃ X : P, X ∉ l ∧ X ∉ m := by
  classical
  obtain ⟨X, hXl⟩ := exists_point (P := P) l
  by_cases hXm : X ∈ m
  · obtain ⟨Y, hYm⟩ := exists_point (P := P) m
    by_cases hYl : Y ∈ l
    · have hXY : X ≠ Y := fun h => hYm (h ▸ hXm)
      let k : L := mkLine hXY
      have hXk : X ∈ k := (mkLine_ax hXY).1
      have hYk : Y ∈ k := (mkLine_ax hXY).2
      obtain ⟨Z, hZk, hZX, hZY⟩ := projective_third k X Y
      refine ⟨Z, ?_, ?_⟩
      · intro hZl
        exact hXl (((eq_or_eq hZk hYk hZl hYl).resolve_left hZY) ▸ hXk)
      · intro hZm
        exact hYm (((eq_or_eq hZk hXk hZm hXm).resolve_left hZX) ▸ hYk)
    · exact ⟨Y, hYl, hYm⟩
  · exact ⟨X, hXl, hXm⟩

private theorem deleted_noncollinear {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) :
    ∃ X Y Z : DeletedPoint P L m, X ≠ Y ∧ Y ≠ Z ∧ X ≠ Z ∧
      ∀ l : DeletedLine L m, X ∈ l → Y ∈ l → Z ∈ l → False := by
  classical
  obtain ⟨X, hXm⟩ := exists_point (P := P) m
  obtain ⟨I, _, _, hIm, _⟩ := projective_three m
  have hXI : X ≠ I := fun h => hXm (h.symm ▸ hIm)
  let k : L := mkLine hXI
  have hXk : X ∈ k := (mkLine_ax hXI).1
  have hIk : I ∈ k := (mkLine_ax hXI).2
  have hkm : k ≠ m := fun h => hXm (h ▸ hXk)
  obtain ⟨Y, hYk, hYX, hYI⟩ := projective_third k X I
  have hYm : Y ∉ m := fun h => hYI ((eq_or_eq hYk hIk h hIm).resolve_right hkm)
  obtain ⟨Z, hZk, hZm⟩ := projective_off_two k m
  refine ⟨⟨X, hXm⟩, ⟨Y, hYm⟩, ⟨Z, hZm⟩,
    fun h => hYX (congrArg Subtype.val h).symm,
    ?_, ?_, ?_⟩
  · intro h
    have he : Y = Z := congrArg Subtype.val h
    exact hZk (he ▸ hYk)
  · intro h
    have he : X = Z := congrArg Subtype.val h
    exact hZk (he ▸ hXk)
  · intro l hXl hYl hZl
    have he : k = l.val :=
      (eq_or_eq (P := P) (L := L) hXk hYk hXl hYl).resolve_left hYX.symm
    exact hZk (he.symm ▸ hZl)

private theorem deleted_affine {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) :
    AffinePlane (DeletedPoint P L m) (DeletedLine L m) := by
  classical
  refine { line_unique := ?_, playfair := ?_, exists_noncollinear := deleted_noncollinear m }
  · intro X Y hXY
    have hn : X.val ≠ Y.val := fun h => hXY (Subtype.ext h)
    obtain ⟨l, hl, hu⟩ := existsUnique_line P L X.val Y.val hn
    have hlm : l ≠ m := fun h => X.property (h ▸ hl.1)
    exact ⟨⟨l, hlm⟩, hl, fun k hk => Subtype.ext (hu k.val hk)⟩
  · intro l X hXl
    change X.val ∉ l.val at hXl
    let I : P := mkPoint l.property
    have hIl : I ∈ l.val := (mkPoint_ax l.property).1
    have hIm : I ∈ m := (mkPoint_ax l.property).2
    have hXI : X.val ≠ I := fun h => X.property (h.symm ▸ hIm)
    let k : L := mkLine hXI
    have hXk : X.val ∈ k := (mkLine_ax hXI).1
    have hIk : I ∈ k := (mkLine_ax hXI).2
    have hkm : k ≠ m := by
      intro h
      apply X.property
      simpa only [h] using hXk
    have hlk : l.val ≠ k := fun h => hXl (h.symm ▸ hXk)
    refine ⟨⟨k, hkm⟩, ⟨hXk, ?_⟩, ?_⟩
    · intro Y hYl hYk
      have he : Y.val = I := (eq_or_eq (P := P) (L := L) hYl hIl hYk hIk).resolve_right hlk
      exact Y.property (he.symm ▸ hIm)
    · intro j hj
      have hlj : l.val ≠ j.val := fun h => hXl (h.symm ▸ hj.1)
      let J : P := mkPoint hlj
      have hJl : J ∈ l.val := (mkPoint_ax hlj).1
      have hJj : J ∈ j.val := (mkPoint_ax hlj).2
      have hJm : J ∈ m := by
        by_contra h
        exact hj.2 ⟨J, h⟩ hJl hJj
      have hJI : J = I := (eq_or_eq hJl hIl hJm hIm).resolve_right l.property
      apply Subtype.ext
      exact (eq_or_eq (P := P) (L := L) hj.1 (hJI ▸ hJj) hXk hIk).resolve_left hXI

private noncomputable def direction {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) (l : DeletedLine L m) :
    {X : P // X ∈ m} :=
  ⟨mkPoint l.property, (mkPoint_ax l.property).2⟩

private theorem direction_eq_iff {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) (I : {X : P // X ∈ m})
    (l : DeletedLine L m) : I = direction m l ↔ I.val ∈ l.val := by
  constructor
  · intro h
    exact h.symm ▸ (mkPoint_ax l.property).1
  · intro h
    apply Subtype.ext
    exact (eq_or_eq h (mkPoint_ax l.property).1 I.property
      (direction m l).property).resolve_right l.property

private theorem deleted_parallel_iff {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) (l k : DeletedLine L m) :
    AffineParallel (DeletedPoint P L m) (DeletedLine L m) l k ↔
      direction (P := P) m l = direction m k := by
  classical
  constructor
  · rintro (h | h)
    · exact congrArg (direction m) h
    · by_cases hlk : l = k
      · exact congrArg (direction m) hlk
      · have hn : l.val ≠ k.val := fun h => hlk (Subtype.ext h)
        let I : P := mkPoint hn
        have hIl : I ∈ l.val := (mkPoint_ax hn).1
        have hIk : I ∈ k.val := (mkPoint_ax hn).2
        have hIm : I ∈ m := by
          by_contra h'
          exact h ⟨I, h'⟩ hIl hIk
        exact ((direction_eq_iff m ⟨I, hIm⟩ l).mpr hIl).symm.trans
          ((direction_eq_iff m ⟨I, hIm⟩ k).mpr hIk)
  · intro h
    by_cases hlk : l = k
    · exact Or.inl hlk
    · refine Or.inr ?_
      intro X hXl hXk
      have hIl : (direction m l).val ∈ l.val := (mkPoint_ax l.property).1
      have hIk : (direction m l).val ∈ k.val := (direction_eq_iff m _ k).mp h
      have he : X.val = (direction m l).val :=
        (eq_or_eq (P := P) (L := L) hXl hIl hXk hIk).resolve_right
          (fun h => hlk (Subtype.ext h))
      exact X.property (he.symm ▸ (direction m l).property)

private noncomputable def class_direction {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L)
    (S : {S : Set (DeletedLine L m) //
      IsParallelClass (DeletedPoint P L m) (DeletedLine L m) S}) : {X : P // X ∈ m} :=
  direction m (Classical.choose S.property)

private theorem class_direction_mem {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L)
    (S : {S : Set (DeletedLine L m) //
      IsParallelClass (DeletedPoint P L m) (DeletedLine L m) S}) (l : DeletedLine L m) :
    l ∈ S.val ↔ class_direction m S = direction (P := P) m l := by
  rw [Classical.choose_spec S.property]
  exact deleted_parallel_iff m (Classical.choose S.property) l

private theorem direction_surjective {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) (I : {X : P // X ∈ m}) :
    ∃ l : DeletedLine L m, direction m l = I := by
  obtain ⟨X, hXm⟩ := exists_point (P := P) m
  have hXI : X ≠ I.val := fun h => hXm (h.symm ▸ I.property)
  let k : L := mkLine hXI
  have hXk : X ∈ k := (mkLine_ax hXI).1
  have hIk : I.val ∈ k := (mkLine_ax hXI).2
  have hkm : k ≠ m := fun h => hXm (h ▸ hXk)
  exact ⟨⟨k, hkm⟩, ((direction_eq_iff m I ⟨k, hkm⟩).mpr hIk).symm⟩

private noncomputable def direction_equiv {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) :
    {S : Set (DeletedLine L m) //
      IsParallelClass (DeletedPoint P L m) (DeletedLine L m) S} ≃ {X : P // X ∈ m} := by
  apply Equiv.ofBijective (class_direction m)
  constructor
  · intro S T h
    apply Subtype.ext
    ext l
    rw [class_direction_mem, class_direction_mem, h]
  · intro I
    obtain ⟨l, hl⟩ := direction_surjective m I
    refine ⟨ideal (A := DeletedPoint P L m) l, ?_⟩
    exact ((class_direction_mem m _ l).mp (Or.inl rfl)).trans hl

private theorem deleted_equivs {P L : Type*} [Membership P L]
    [Configuration.ProjectivePlane P L] (m : L) :
    ∃ (eP : CompletionPoint (DeletedPoint P L m) (DeletedLine L m) ≃ P)
      (eL : CompletionLine (DeletedLine L m) ≃ L),
      eL none = m ∧
        (∀ l : DeletedLine L m, eL (some l) = l.val) ∧
          (∀ X : DeletedPoint P L m, eP (Sum.inl X) = X.val) ∧
            ∀ (p : CompletionPoint (DeletedPoint P L m) (DeletedLine L m))
              (l : CompletionLine (DeletedLine L m)), (p ∈ l) ↔ (eP p ∈ eL l) := by
  classical
  let eP := (Equiv.sumCongr (Equiv.refl (DeletedPoint P L m)) (direction_equiv m)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun X : P => X ∈ m)))
  let eL := (Equiv.optionSubtype m).symm (Equiv.refl (DeletedLine L m))
  have hL (l : DeletedLine L m) : eL.val (some l) = l.val :=
    Equiv.optionSubtype_symm_apply_apply_some m _ l
  have hP (X : DeletedPoint P L m) : eP (Sum.inl X) = X.val := by
    simp [eP]
  have hI (S : {S : Set (DeletedLine L m) //
      IsParallelClass (DeletedPoint P L m) (DeletedLine L m) S}) :
      eP (Sum.inr S) = (class_direction m S).val := by
    rfl
  refine ⟨eP, eL.val, eL.property, hL, hP, ?_⟩
  intro p l
  cases p with
  | inl X =>
    cases l with
    | none =>
      rw [hP, eL.property]
      exact iff_of_false not_false X.property
    | some l =>
      rw [hP, hL]
      rfl
  | inr S =>
    cases l with
    | none =>
      rw [hI, eL.property]
      exact iff_of_true trivial (class_direction m S).property
    | some l =>
      rw [hI, hL]
      exact (class_direction_mem m S l).trans (direction_eq_iff m _ l)

/-- **Projective completion of an affine plane.** Let `(A, L_A)` be an affine plane: two
distinct points lie on a unique line, through each point off a line passes a unique disjoint
(parallel) line, and three non-collinear points exist. Parallelism (equality or disjointness)
is an equivalence relation on `L_A`. Adjoining one point at infinity per parallel class,
together with the line at infinity `ℓ_∞`, yields points `P = A ⊔ L_∞` and lines `ℓ_∞`
plus `ℓ̄ = ℓ ∪ {[ℓ]}`; `(P, L, ∈)` is a synthetic projective plane. Conversely, deleting
any line `m` and its points from a synthetic projective plane yields an affine plane whose
projective completion is canonically isomorphic to the original plane: the line at infinity
maps to `m`, closures map to their lines, affine points map to themselves, and incidence is
preserved.

Sources: R. Hartshorne, _Foundations of Projective Geometry_, W. A. Benjamin, 1967,
Ch. 1, §1, Propositions 1.2–1.3, pp. 6–10; H. S. M. Coxeter, _Projective Geometry_,
2nd ed., Springer, 1987, Ch. 2, §2.1, <https://doi.org/10.1007/978-1-4612-6385-2>. -/
public theorem projective_completion_of_affine_plane :
    (∀ (A LA : Type*) [Membership A LA] [AffinePlane A LA],
      Equivalence (AffineParallel A LA) ∧
        Nonempty (Configuration.ProjectivePlane (CompletionPoint A LA) (CompletionLine LA))) ∧
      ∀ (P' L' : Type*) [Membership P' L'] [Configuration.ProjectivePlane P' L'] (m : L'),
        AffinePlane (DeletedPoint P' L' m) (DeletedLine L' m) ∧
          ∃ (eP : CompletionPoint (DeletedPoint P' L' m) (DeletedLine L' m) ≃ P')
            (eL : CompletionLine (DeletedLine L' m) ≃ L'),
            eL none = m ∧
              (∀ ℓ : DeletedLine L' m, eL (some ℓ) = ℓ.val) ∧
                (∀ P : DeletedPoint P' L' m, eP (Sum.inl P) = P.val) ∧
                  ∀ (p : CompletionPoint (DeletedPoint P' L' m) (DeletedLine L' m))
                    (l : CompletionLine (DeletedLine L' m)),
                    (p ∈ l) ↔ (eP p ∈ eL l)
    := by
  constructor
  · intro A LA _ _
    exact ⟨⟨fun _ => Or.inl rfl, fun h => parallel_symm h,
      fun h h' => parallel_trans h h'⟩, completion_plane⟩
  · intro P' L' _ _ m
    exact ⟨deleted_affine m, deleted_equivs m⟩

end WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted
