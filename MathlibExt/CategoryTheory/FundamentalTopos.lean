/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fundamental theorem of topos theory

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.CategoryTheory.FundamentalTopos` —
fundamental_topos_theory (manifest `manifests/problems/fundamental_topos_theory.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: kept the definition `IsTopos` and the statement of
`fundamental_topos_theory` unchanged, placed them in the
`MathlibExt.CategoryTheory.FundamentalToposWanted` namespace, and replaced the original proof
hole with a proof (the subobject classifier of the slice category and its exponentials, built
as an equalizer, are constructed by private helper declarations).
Mathematical
statements are unchanged. Source: F. W. Lawvere & M. Tierney (elementary topos, 1970); see S. Mac
Lane & I. Moerdijk, *Sheaves in Geometry and Logic*, IV.7. Knill, *Some fundamental theorems in
mathematics*, §54.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib

/-!
# The fundamental theorem of topos theory

This file defines `IsTopos E` (a category with finite limits, a cartesian monoidal structure for
which it is monoidal closed, and a subobject classifier) and proves
`fundamental_topos_theory`: for an elementary topos `E` and an object `X` of `E`, the slice
category `Over X` is again an elementary topos.

## Proof

Finite limits of `Over X` and its cartesian monoidal structure (given by pullbacks) come from
Mathlib. The remaining two structures are constructed by hand from a subobject classifier
`c` of `E`, and morphisms into `c.Ω` are compared through the generalized elements they send to
`true`.

* The subobject classifier of `Over X` is the projection `Ω ⊗ X ⟶ X`, with truth map
  `(true, 𝟙 X) : X ⟶ Ω ⊗ X`; the characteristic map of a monomorphism `m : U ⟶ V` in `Over X`
  is `(χ m.left, V.hom)`.
* For `A B : Over X`, write `P B = B.left ⟹ Ω` for the power object of `B.left`, and let
  `{·} : B.left ⟶ P B` be the singleton map, the transpose of the characteristic map of the
  diagonal. A morphism `A ⊗ C ⟶ B` of `Over X`, that is a morphism `v : A ×_X C ⟶ B` over `X`,
  corresponds to the transpose `h : A.left ⊗ C.left ⟶ P B` of its graph, a subobject of
  `B.left ⊗ (A.left ⊗ C.left)`. These transposes are exactly the morphisms `h` with
  1. if `b ∈ h (a, y)` then `a` and `b` lie over the same point of `X` as `y`;
  2. if `a` and `y` lie over the same point of `X`, then `h (a, y)` is a singleton `{b}`.
  Both conditions are equations between morphisms into powers of `Ω`, so the morphisms
  `(x, h') : C.left ⟶ X ⊗ (A.left ⟹ P B)` satisfying them factor through an equalizer `G`,
  and `G ⟶ X` is the exponential of `B` by `A` in `Over X`.

## References

* F. W. Lawvere & M. Tierney (elementary topos, 1970); see S. Mac Lane & I. Moerdijk,
  *Sheaves in Geometry and Logic*, IV.7. Knill, *Some fundamental theorems in mathematics*,
  §54.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FundamentalToposWanted
namespace ToposTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- **Elementary topos.** A category $E$ is an elementary topos if it has all finite limits, it
admits a cartesian monoidal structure for which it is monoidal closed (that is, $E$ is cartesian
closed), and it has a subobject classifier. -/
def IsTopos (E : Type*) [Category E] : Prop :=
  HasFiniteLimits E ∧
  ∃ cm : CartesianMonoidalCategory E,
    (letI : MonoidalCategory E := cm.toMonoidalCategory
     Nonempty (MonoidalClosed E)) ∧
    HasSubobjectClassifier E

open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory

section Logic

variable {E : Type*} [Category E] (c : Subobject.Classifier E)

/-- The constant map `Z ⟶ Ω` with value `true`. -/
private def tr (Z : E) : Z ⟶ c.Ω := c.χ₀ Z ≫ c.truth

private lemma tr_eq {Y Z : E} (f : Z ⟶ Y) : f ≫ c.χ₀ Y ≫ c.truth = c.χ₀ Z ≫ c.truth := by
  rw [← Category.assoc]
  congr 1
  exact Subsingleton.elim _ _

private lemma comp_χ_eq_tr_iff {U Y Z : E} (m : U ⟶ Y) [Mono m] (k : Z ⟶ Y) :
    k ≫ c.χ m = tr c Z ↔ ∃ l, l ≫ m = k := by
  constructor
  · intro h
    exact ⟨(c.isPullback m).lift k (c.χ₀ Z) h, (c.isPullback m).lift_fst _ _ _⟩
  · rintro ⟨l, rfl⟩
    rw [Category.assoc, (c.isPullback m).w, tr]
    exact tr_eq c l

private lemma eq_χ_of {U Y : E} (m : U ⟶ Y) [Mono m] (φ : Y ⟶ c.Ω)
    (h : ∀ (Z : E) (k : Z ⟶ Y), k ≫ φ = tr c Z ↔ ∃ l, l ≫ m = k) : φ = c.χ m := by
  have hw : m ≫ φ = c.χ₀ U ≫ c.truth := (h U m).2 ⟨𝟙 _, Category.id_comp _⟩
  have hk : ∀ s : PullbackCone φ c.truth, s.fst ≫ φ = tr c s.pt := fun s => by
    rw [s.condition, tr]
    congr 1
    exact Subsingleton.elim _ _
  refine c.uniq m (χ₀' := c.χ₀ U) (IsPullback.of_isLimit (c := PullbackCone.mk m _ hw)
    (PullbackCone.IsLimit.mk hw (fun s => ((h _ s.fst).1 (hk s)).choose) (fun s =>
      ((h _ s.fst).1 (hk s)).choose_spec) (fun s => Subsingleton.elim _ _) ?_))
  intro s l hl _
  rw [← cancel_mono m, hl]
  exact (((h _ s.fst).1 (hk s)).choose_spec).symm

private lemma Ω_ext [HasPullbacks E] {Y : E} (φ ψ : Y ⟶ c.Ω)
    (h : ∀ (Z : E) (k : Z ⟶ Y), k ≫ φ = tr c Z ↔ k ≫ ψ = tr c Z) : φ = ψ := by
  have key : ∀ (θ : Y ⟶ c.Ω) (Z : E) (k : Z ⟶ Y),
      k ≫ θ = tr c Z ↔ ∃ l, l ≫ pullback.fst θ c.truth = k := fun θ Z k => by
    constructor
    · intro hk
      exact ⟨pullback.lift k (c.χ₀ Z) hk, pullback.lift_fst _ _ _⟩
    · rintro ⟨l, rfl⟩
      rw [Category.assoc, pullback.condition, ← Category.assoc, tr]
      congr 1
      exact Subsingleton.elim _ _
  rw [eq_χ_of c _ φ (key φ), eq_χ_of c _ ψ (fun Z k => (h Z k).symm.trans (key φ Z k))]

section Cartesian

variable [CartesianMonoidalCategory E]

/-- Conjunction on `Ω`. -/
private def andΩ : c.Ω ⊗ c.Ω ⟶ c.Ω :=
  haveI : Mono (lift c.truth c.truth) := mono_of_mono_fac (lift_fst c.truth c.truth)
  c.χ (lift c.truth c.truth)

private lemma and_iff {Y Z : E} (f g : Y ⟶ c.Ω) (k : Z ⟶ Y) :
    k ≫ lift f g ≫ andΩ c = tr c Z ↔ k ≫ f = tr c Z ∧ k ≫ g = tr c Z := by
  have : Mono (lift c.truth c.truth) := mono_of_mono_fac (lift_fst c.truth c.truth)
  rw [← Category.assoc, andΩ, comp_χ_eq_tr_iff]
  constructor
  · rintro ⟨l, hl⟩
    have h1 := congrArg (· ≫ fst _ _) hl
    have h2 := congrArg (· ≫ snd _ _) hl
    simp only [lift_fst, lift_snd, comp_lift] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [← h1, tr]
      congr 1
      exact Subsingleton.elim _ _
    · rw [← h2, tr]
      congr 1
      exact Subsingleton.elim _ _
  · rintro ⟨h1, h2⟩
    refine ⟨c.χ₀ Z, ?_⟩
    rw [comp_lift, comp_lift, h1, h2, tr]

private lemma lift_and_eq_tr_iff {Y : E} (f g : Y ⟶ c.Ω) :
    lift f g ≫ andΩ c = tr c Y ↔ f = tr c Y ∧ g = tr c Y := by
  simpa using and_iff c f g (𝟙 Y)

/-- Equality predicate on an object. -/
private def eqΩ (X : E) : X ⊗ X ⟶ c.Ω :=
  haveI : Mono (lift (𝟙 X) (𝟙 X)) := mono_of_mono_fac (lift_fst (𝟙 X) (𝟙 X))
  c.χ (lift (𝟙 X) (𝟙 X))

private lemma eq_iff {X Z : E} (a b : Z ⟶ X) : lift a b ≫ eqΩ c X = tr c Z ↔ a = b := by
  have : Mono (lift (𝟙 X) (𝟙 X)) := mono_of_mono_fac (lift_fst (𝟙 X) (𝟙 X))
  rw [eqΩ, comp_χ_eq_tr_iff]
  constructor
  · rintro ⟨l, hl⟩
    have h1 := congrArg (· ≫ fst _ _) hl
    have h2 := congrArg (· ≫ snd _ _) hl
    simp only [Category.assoc, lift_fst, lift_snd] at h1 h2
    rw [← h1, ← h2]
  · rintro rfl
    exact ⟨a, by rw [comp_lift, Category.comp_id]⟩

section Closed

variable [MonoidalClosed E]

private lemma mem_eq {B Y Z : E} (b : Z ⟶ B) (y : Z ⟶ Y) (h : Y ⟶ (ihom B).obj c.Ω) :
    lift b (y ≫ h) ≫ (ihom.ev B).app c.Ω = lift b y ≫ MonoidalClosed.uncurry h := by
  rw [MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerLeft]

/-- The singleton map `B ⟶ P B`. -/
private def single (B : E) : B ⟶ (ihom B).obj c.Ω := MonoidalClosed.curry (eqΩ c B)

private lemma mem_single {B Z : E} (b b' : Z ⟶ B) :
    lift b (b' ≫ single c B) ≫ (ihom.ev B).app c.Ω = tr c Z ↔ b = b' := by
  rw [mem_eq, single, MonoidalClosed.uncurry_curry, eq_iff]

private instance mono_single (B : E) : Mono (single c B) := by
  constructor
  intro Z b b' hb
  exact ((mem_single c b b').1 (hb ▸ (mem_single c b b).2 rfl))

private lemma pow_ext [HasPullbacks E] {B Y : E} (h₁ h₂ : Y ⟶ (ihom B).obj c.Ω)
    (h : ∀ (Z : E) (b : Z ⟶ B) (y : Z ⟶ Y), lift b (y ≫ h₁) ≫ (ihom.ev B).app c.Ω = tr c Z ↔
      lift b (y ≫ h₂) ≫ (ihom.ev B).app c.Ω = tr c Z) : h₁ = h₂ := by
  apply MonoidalClosed.uncurry_injective
  apply Ω_ext c
  intro Z k
  rw [← lift_comp_fst_snd k, ← mem_eq, ← mem_eq]
  exact h Z _ _

private lemma mem_curry_χ {B Y S Z : E} (n : S ⟶ B ⊗ Y) [Mono n] (b : Z ⟶ B) (y : Z ⟶ Y) :
    lift b (y ≫ MonoidalClosed.curry (c.χ n)) ≫ (ihom.ev B).app c.Ω = tr c Z ↔
      ∃ l, l ≫ n = lift b y := by
  rw [mem_eq, MonoidalClosed.uncurry_curry, comp_χ_eq_tr_iff]

section Graph

variable {X A B Y S : E} (p : A ⟶ X) (q : B ⟶ X) (x : Y ⟶ X)

/-- The conditions on a map `h : A ⊗ Y ⟶ P B` characterizing the transposes of graphs of maps
`A ×_X Y ⟶ B` over `X`. -/
private def Good (h : A ⊗ Y ⟶ (ihom B).obj c.Ω) : Prop :=
  (∀ (Z : E) (b : Z ⟶ B) (a : Z ⟶ A) (y : Z ⟶ Y),
    lift b (lift a y ≫ h) ≫ (ihom.ev B).app c.Ω = tr c Z → a ≫ p = y ≫ x ∧ b ≫ q = y ≫ x) ∧
  (∀ (Z : E) (a : Z ⟶ A) (y : Z ⟶ Y), a ≫ p = y ≫ x → ∃ b, lift a y ≫ h = b ≫ single c B)

private lemma Good.comp {Y' : E} (k : Y' ⟶ Y) {h : A ⊗ Y ⟶ (ihom B).obj c.Ω}
    (hh : Good c p q x h) : Good c p q (k ≫ x) (A ◁ k ≫ h) := by
  refine ⟨fun Z b a y hy => ?_, fun Z a y hy => ?_⟩
  · rw [← Category.assoc, lift_whiskerLeft] at hy
    simpa using hh.1 Z b a (y ≫ k) hy
  · rw [← Category.assoc, lift_whiskerLeft]
    exact hh.2 Z a (y ≫ k) (by simpa using hy)

variable (m : S ⟶ A ⊗ Y)

/-- The transpose of the graph of `v`. -/
private def hOf (v : S ⟶ B) [Mono m] : A ⊗ Y ⟶ (ihom B).obj c.Ω :=
  haveI : Mono (lift v m) := mono_of_mono_fac (lift_snd v m)
  MonoidalClosed.curry (c.χ (lift v m))

private lemma mem_hOf (v : S ⟶ B) [Mono m] {Z : E} (b : Z ⟶ B) (y : Z ⟶ A ⊗ Y) :
    lift b (y ≫ hOf c m v) ≫ (ihom.ev B).app c.Ω = tr c Z ↔ ∃ l, l ≫ v = b ∧ l ≫ m = y := by
  have : Mono (lift v m) := mono_of_mono_fac (lift_snd v m)
  rw [hOf, mem_curry_χ]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_, ?_⟩
    · simpa using congrArg (· ≫ fst _ _) hl
    · simpa using congrArg (· ≫ snd _ _) hl
  · rintro ⟨l, rfl, rfl⟩
    exact ⟨l, by simp⟩

private lemma m_hOf [HasPullbacks E] (v : S ⟶ B) [Mono m] :
    m ≫ hOf c m v = v ≫ single c B := by
  apply pow_ext c
  intro Z b t
  rw [← Category.assoc, mem_hOf, ← Category.assoc, mem_single]
  constructor
  · rintro ⟨l, rfl, hl⟩
    rw [cancel_mono] at hl
    rw [hl]
  · rintro rfl
    exact ⟨t, rfl, rfl⟩

variable (hm : ∀ (Z : E) (a : Z ⟶ A) (y : Z ⟶ Y), a ≫ p = y ≫ x ↔ ∃ l, l ≫ m = lift a y)
include hm

omit [MonoidalClosed E] in
private lemma m_comm : m ≫ fst _ _ ≫ p = m ≫ snd _ _ ≫ x := by
  simpa using (hm S (m ≫ fst _ _) (m ≫ snd _ _)).2 ⟨𝟙 _, by simp⟩

private lemma good_hOf [HasPullbacks E] [Mono m] (v : S ⟶ B) (hv : v ≫ q = m ≫ fst _ _ ≫ p) :
    Good c p q x (hOf c m v) := by
  refine ⟨fun Z b a y hy => ?_, fun Z a y hy => ?_⟩
  · obtain ⟨l, rfl, hl⟩ := (mem_hOf c m v b (lift a y)).1 hy
    have h1 : a ≫ p = y ≫ x := (hm Z a y).2 ⟨l, hl⟩
    refine ⟨h1, ?_⟩
    rw [Category.assoc, hv, ← Category.assoc, hl, ← h1]
    simp
  · obtain ⟨l, hl⟩ := (hm Z a y).1 hy
    exact ⟨l ≫ v, by rw [← hl, Category.assoc, m_hOf, Category.assoc]⟩

private lemma exists_v {h : A ⊗ Y ⟶ (ihom B).obj c.Ω} (hh : Good c p q x h) :
    ∃ v, m ≫ h = v ≫ single c B := by
  obtain ⟨v, hv⟩ := hh.2 S (m ≫ fst _ _) (m ≫ snd _ _) (by simpa using m_comm p x m hm)
  exact ⟨v, by rwa [lift_comp_fst_snd] at hv⟩

private lemma v_over {h : A ⊗ Y ⟶ (ihom B).obj c.Ω} (hh : Good c p q x h) {v : S ⟶ B}
    (hv : m ≫ h = v ≫ single c B) : v ≫ q = m ≫ fst _ _ ≫ p := by
  have := (hh.1 S v (m ≫ fst _ _) (m ≫ snd _ _) (by
    rw [lift_comp_fst_snd, hv, mem_single])).2
  rw [this, m_comm p x m hm, Category.assoc]

private lemma eq_hOf [HasPullbacks E] [Mono m] {h : A ⊗ Y ⟶ (ihom B).obj c.Ω}
    (hh : Good c p q x h) {v : S ⟶ B} (hv : m ≫ h = v ≫ single c B) : h = hOf c m v := by
  apply pow_ext c
  intro Z b y
  rw [mem_hOf]
  constructor
  · intro hy
    rw [← lift_comp_fst_snd y] at hy
    obtain ⟨l, hl⟩ := (hm Z _ _).1 (hh.1 Z b _ _ hy).1
    rw [lift_comp_fst_snd] at hl hy
    rw [← hl, Category.assoc, hv, ← Category.assoc, mem_single] at hy
    exact ⟨l, hy.symm, hl⟩
  · rintro ⟨l, rfl, rfl⟩
    rw [Category.assoc, hv, ← Category.assoc, mem_single]

end Graph

section Equations

variable {X A B : E} (p : A ⟶ X) (q : B ⟶ X)

/-- Membership `b ∈ h (a, w)` on `B ⊗ (A ⊗ W)`, where `W = X ⊗ (A ⟹ P B)`. -/
private def Φ₁ : B ⊗ (A ⊗ (X ⊗ (ihom A).obj ((ihom B).obj c.Ω))) ⟶ c.Ω :=
  MonoidalClosed.uncurry (MonoidalClosed.uncurry (snd X ((ihom A).obj ((ihom B).obj c.Ω))))

/-- `b ∈ h (a, w)`, and `a` and `b` lie over the same point of `X` as `w`. -/
private def Ψ₁ : B ⊗ (A ⊗ (X ⊗ (ihom A).obj ((ihom B).obj c.Ω))) ⟶ c.Ω :=
  lift (Φ₁ c) (lift (lift (snd _ _ ≫ fst _ _ ≫ p) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ eqΩ c X)
    (lift (fst _ _ ≫ q) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ eqΩ c X) ≫ andΩ c) ≫ andΩ c

/-- `a` and `w` lie over the same point of `X`. -/
private def Φ₂ : A ⊗ (X ⊗ (ihom A).obj ((ihom B).obj c.Ω)) ⟶ c.Ω :=
  lift (fst _ _ ≫ p) (snd _ _ ≫ fst _ _) ≫ eqΩ c X

/-- `a` and `w` lie over the same point of `X`, and `h (a, w)` is a singleton. -/
private def Ψ₂ : A ⊗ (X ⊗ (ihom A).obj ((ihom B).obj c.Ω)) ⟶ c.Ω :=
  lift (Φ₂ c p) (MonoidalClosed.uncurry (snd X ((ihom A).obj ((ihom B).obj c.Ω))) ≫
    c.χ (single c B)) ≫ andΩ c

private lemma hom_eq_iff [HasPullbacks E] {Y : E}
    (w : Y ⟶ X ⊗ (ihom A).obj ((ihom B).obj c.Ω)) :
    (B ◁ A ◁ w ≫ Φ₁ c = B ◁ A ◁ w ≫ Ψ₁ c p q ∧ A ◁ w ≫ Φ₂ c p = A ◁ w ≫ Ψ₂ c p) ↔
      Good c p q (w ≫ fst _ _) (MonoidalClosed.uncurry (w ≫ snd _ _)) := by
  have hΦ₁ : ∀ (Z : E) (b : Z ⟶ B) (a : Z ⟶ A) (y : Z ⟶ Y),
      lift b (lift a y) ≫ B ◁ A ◁ w ≫ Φ₁ c =
        lift b (lift a y ≫ MonoidalClosed.uncurry (w ≫ snd _ _)) ≫ (ihom.ev B).app c.Ω := by
    intro Z b a y
    simp only [Φ₁, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
      lift_whiskerLeft_assoc, Category.assoc]
  have hΨ₁ : ∀ (Z : E) (b : Z ⟶ B) (a : Z ⟶ A) (y : Z ⟶ Y),
      lift b (lift a y) ≫ B ◁ A ◁ w ≫ Ψ₁ c p q = tr c Z ↔
        lift b (lift a y) ≫ B ◁ A ◁ w ≫ Φ₁ c = tr c Z ∧
          a ≫ p = y ≫ w ≫ fst _ _ ∧ b ≫ q = y ≫ w ≫ fst _ _ := by
    intro Z b a y
    simp only [Ψ₁, lift_whiskerLeft_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc, lift_and_eq_tr_iff, eq_iff]
  have hΦ₂ : ∀ (Z : E) (a : Z ⟶ A) (y : Z ⟶ Y),
      lift a y ≫ A ◁ w ≫ Φ₂ c p = tr c Z ↔ a ≫ p = y ≫ w ≫ fst _ _ := by
    intro Z a y
    simp only [Φ₂, comp_lift_assoc, lift_whiskerLeft_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc, eq_iff]
  have hΨ₂ : ∀ (Z : E) (a : Z ⟶ A) (y : Z ⟶ Y),
      lift a y ≫ A ◁ w ≫ Ψ₂ c p = tr c Z ↔ a ≫ p = y ≫ w ≫ fst _ _ ∧
        ∃ b, lift a y ≫ MonoidalClosed.uncurry (w ≫ snd _ _) = b ≫ single c B := by
    intro Z a y
    rw [Ψ₂, comp_lift_assoc, comp_lift_assoc, lift_and_eq_tr_iff, hΦ₂,
      ← Category.assoc (A ◁ w), ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc (lift a y), comp_χ_eq_tr_iff]
    simp only [eq_comm]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun Z b a y hy => ?_, fun Z a y hy => ?_⟩
    · rw [← hΦ₁] at hy
      exact ((hΨ₁ Z b a y).1 (by rw [← h₁]; exact hy)).2
    · exact ((hΨ₂ Z a y).1 (by rw [← h₂, hΦ₂]; exact hy)).2
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply Ω_ext c
      intro Z k
      obtain ⟨b, a, y, rfl⟩ : ∃ b a y, k = lift b (lift a y) :=
        ⟨k ≫ fst _ _, k ≫ snd _ _ ≫ fst _ _, k ≫ snd _ _ ≫ snd _ _, by ext <;> simp⟩
      rw [hΨ₁]
      constructor
      · intro hy
        exact ⟨hy, h₁ Z b a y (by rw [← hΦ₁]; exact hy)⟩
      · exact fun hy => hy.1
    · apply Ω_ext c
      intro Z k
      obtain ⟨a, y, rfl⟩ : ∃ a y, k = lift a y := ⟨k ≫ fst _ _, k ≫ snd _ _, by ext <;> simp⟩
      rw [hΨ₂, hΦ₂]
      constructor
      · intro hy
        exact ⟨hy, h₂ Z a y hy⟩
      · exact fun hy => hy.1

end Equations

end Closed

section Slice

variable [HasPullbacks E]

attribute [local instance] Over.cartesianMonoidalCategory

variable {X : E} (A B : Over X)

variable {A} in
/-- The comparison of the fibre product with the product in `E`. -/
private noncomputable def pmap (C : Over X) : pullback A.hom C.hom ⟶ A.left ⊗ C.left :=
  lift (pullback.fst _ _) (pullback.snd _ _)

omit c in
private instance mono_pmap (C : Over X) : Mono (pmap (A := A) C) :=
  ⟨fun g h hgh => pullback.hom_ext (by simpa [pmap] using congrArg (· ≫ fst _ _) hgh)
    (by simpa [pmap] using congrArg (· ≫ snd _ _) hgh)⟩

omit c in
private lemma pmap_iff (C : Over X) (Z : E) (a : Z ⟶ A.left) (y : Z ⟶ C.left) :
    a ≫ A.hom = y ≫ C.hom ↔ ∃ l, l ≫ pmap C = lift a y := by
  constructor
  · intro h
    exact ⟨pullback.lift a y h, by simp [pmap]⟩
  · rintro ⟨l, hl⟩
    have h₁ := congrArg (· ≫ fst _ _) hl
    have h₂ := congrArg (· ≫ snd _ _) hl
    simp only [pmap, Category.assoc, lift_fst, lift_snd] at h₁ h₂
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]

omit c in
private lemma pmap_whiskerLeft {C C' : Over X} (f : C' ⟶ C) :
    pmap C' ≫ A.left ◁ f.left = (A ◁ f).left ≫ pmap C := by
  ext <;> simp [pmap]

variable [MonoidalClosed E] [HasEqualizers E]

/-- The first parallel map defining the exponential of `B` by `A` in `Over X`. -/
private noncomputable def e₁ : X ⊗ (ihom A.left).obj ((ihom B.left).obj c.Ω) ⟶
    (ihom A.left).obj ((ihom B.left).obj c.Ω) ⊗ (ihom A.left).obj c.Ω :=
  lift (MonoidalClosed.curry (MonoidalClosed.curry (Φ₁ c))) (MonoidalClosed.curry (Φ₂ c A.hom))

/-- The second parallel map defining the exponential of `B` by `A` in `Over X`. -/
private noncomputable def e₂ : X ⊗ (ihom A.left).obj ((ihom B.left).obj c.Ω) ⟶
    (ihom A.left).obj ((ihom B.left).obj c.Ω) ⊗ (ihom A.left).obj c.Ω :=
  lift (MonoidalClosed.curry (MonoidalClosed.curry (Ψ₁ c A.hom B.hom)))
    (MonoidalClosed.curry (Ψ₂ c A.hom))

omit [HasEqualizers E] in
private lemma e_iff {Y : E} (w : Y ⟶ X ⊗ (ihom A.left).obj ((ihom B.left).obj c.Ω)) :
    w ≫ e₁ c A B = w ≫ e₂ c A B ↔
      Good c A.hom B.hom (w ≫ fst _ _) (MonoidalClosed.uncurry (w ≫ snd _ _)) := by
  rw [← hom_eq_iff, e₁, e₂, comp_lift, comp_lift, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    ← MonoidalClosed.curry_natural_left]
  constructor
  · intro h
    have h₁ := congrArg (· ≫ fst _ _) h
    have h₂ := congrArg (· ≫ snd _ _) h
    simp only [lift_fst, lift_snd] at h₁ h₂
    exact ⟨MonoidalClosed.curry_injective (MonoidalClosed.curry_injective h₁),
      MonoidalClosed.curry_injective h₂⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]

/-- The exponential of `B` by `A` in `Over X`. -/
private noncomputable def expObj : Over X := Over.mk (equalizer.ι (e₁ c A B) (e₂ c A B) ≫ fst _ _)

variable {A B} in
/-- The underlying map into the equalizer. -/
private noncomputable def lowerHom {C : Over X} (u : C ⟶ expObj c A B) :
    C.left ⟶ equalizer (e₁ c A B) (e₂ c A B) :=
  u.left

omit [HasPullbacks E] in
variable {A B} in
private lemma lowerHom_fst {C : Over X} (u : C ⟶ expObj c A B) :
    lowerHom c u ≫ equalizer.ι (e₁ c A B) (e₂ c A B) ≫ fst _ _ = C.hom :=
  Over.w u

variable {A B} in
private lemma good_of_hom {C : Over X} (u : C ⟶ expObj c A B) :
    Good c A.hom B.hom C.hom
      (MonoidalClosed.uncurry (lowerHom c u ≫ equalizer.ι (e₁ c A B) (e₂ c A B) ≫ snd _ _)) := by
  have h := (e_iff c A B (lowerHom c u ≫ equalizer.ι (e₁ c A B) (e₂ c A B))).1
    (by rw [Category.assoc, Category.assoc, equalizer.condition])
  rwa [Category.assoc, Category.assoc, lowerHom_fst] at h

omit [HasPullbacks E] in
variable {A B} in
private lemma hom_ext_expObj {C : Over X} {u u' : C ⟶ expObj c A B}
    (h : lowerHom c u ≫ equalizer.ι (e₁ c A B) (e₂ c A B) =
      lowerHom c u' ≫ equalizer.ι (e₁ c A B) (e₂ c A B)) : u = u' :=
  Over.OverMorphism.ext (equalizer.hom_ext h)

/-- The transpose of a map `A ⊗ C ⟶ B`, as a map into the equalizer. -/
private noncomputable def curryEq {C : Over X} (f : A ⊗ C ⟶ B) :
    C.left ⟶ equalizer (e₁ c A B) (e₂ c A B) :=
  equalizer.lift (lift C.hom (MonoidalClosed.curry (hOf c (pmap C) f.left))) (by
    rw [e_iff]
    simpa using good_hOf c A.hom B.hom C.hom (pmap C) (pmap_iff A C) f.left
      (by simp [pmap]))

private lemma curryEq_ι {C : Over X} (f : A ⊗ C ⟶ B) :
    curryEq c A B f ≫ equalizer.ι (e₁ c A B) (e₂ c A B) =
      lift C.hom (MonoidalClosed.curry (hOf c (pmap C) f.left)) :=
  equalizer.lift_ι _ _

/-- The transpose of a map `A ⊗ C ⟶ B` in `Over X`. -/
private noncomputable def curryHom {C : Over X} (f : A ⊗ C ⟶ B) : C ⟶ expObj c A B :=
  Over.homMk (curryEq c A B f) (by
    change curryEq c A B f ≫ equalizer.ι (e₁ c A B) (e₂ c A B) ≫ fst _ _ = C.hom
    rw [← Category.assoc, curryEq_ι, lift_fst])

private lemma lowerHom_curryHom {C : Over X} (f : A ⊗ C ⟶ B) :
    lowerHom c (curryHom c A B f) = curryEq c A B f :=
  rfl

/-- The inverse transpose of a map `C ⟶ B ^ A` in `Over X`. -/
private noncomputable def uncurryHom {C : Over X} (u : C ⟶ expObj c A B) : A ⊗ C ⟶ B :=
  Over.homMk (exists_v c A.hom B.hom C.hom (pmap C) (pmap_iff A C) (good_of_hom c u)).choose (by
    have := v_over c A.hom B.hom C.hom (pmap C) (pmap_iff A C) (good_of_hom c u)
      (exists_v c A.hom B.hom C.hom (pmap C) (pmap_iff A C) (good_of_hom c u)).choose_spec
    simpa [pmap] using this)

private lemma uncurryHom_spec {C : Over X} (u : C ⟶ expObj c A B) :
    pmap C ≫ MonoidalClosed.uncurry (lowerHom c u ≫ equalizer.ι (e₁ c A B) (e₂ c A B) ≫ snd _ _) =
      (uncurryHom c A B u).left ≫ single c B.left :=
  (exists_v c A.hom B.hom C.hom (pmap C) (pmap_iff A C) (good_of_hom c u)).choose_spec

/-- The adjunction bijection for the exponential of `B` by `A` in `Over X`. -/
private noncomputable def expEquiv (C : Over X) : (A ⊗ C ⟶ B) ≃ (C ⟶ expObj c A B) where
  toFun := curryHom c A B
  invFun := uncurryHom c A B
  left_inv f := by
    ext
    have h := uncurryHom_spec c A B (curryHom c A B f)
    rw [lowerHom_curryHom, ← Category.assoc, curryEq_ι, lift_snd, MonoidalClosed.uncurry_curry,
      m_hOf] at h
    exact ((cancel_mono _).1 h).symm
  right_inv u := by
    apply hom_ext_expObj
    rw [lowerHom_curryHom, curryEq_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lowerHom_fst]
    · rw [lift_snd, Category.assoc]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry]
      exact (eq_hOf c A.hom B.hom C.hom (pmap C) (pmap_iff A C) (good_of_hom c u)
        (uncurryHom_spec c A B u)).symm

private lemma expEquiv_naturality {C C' : Over X} (f : C' ⟶ C) (g : A ⊗ C ⟶ B) :
    expEquiv c A B C' (A ◁ f ≫ g) = f ≫ expEquiv c A B C g := by
  apply hom_ext_expObj
  change curryEq c A B (A ◁ f ≫ g) ≫ _ = (f.left ≫ curryEq c A B g) ≫ _
  rw [Category.assoc, curryEq_ι, curryEq_ι, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, lift_fst, Over.w f]
  · rw [lift_snd, lift_snd, ← MonoidalClosed.curry_natural_left]
    congr 1
    have hg := good_hOf c A.hom B.hom C.hom (pmap C) (pmap_iff A C) g.left
      (by simp [pmap])
    have := hg.comp c A.hom B.hom C.hom f.left
    rw [Over.w f] at this
    refine (eq_hOf c A.hom B.hom C'.hom (pmap C') (pmap_iff A C') this ?_).symm
    rw [← Category.assoc, pmap_whiskerLeft, Category.assoc, m_hOf, Over.comp_left,
      Category.assoc]

variable (X) in
/-- `Over X` is cartesian closed. -/
@[instance_reducible]
private noncomputable def closedOver : MonoidalClosed (Over X) where
  closed A :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (fun C B => expEquiv c A B C)
        (fun _ _ _ f g => expEquiv_naturality c A _ f g)
      adj := Adjunction.adjunctionOfEquivRight _ _ }

end Slice

section SliceClassifier

variable {X : E}

/-- The truth map of the subobject classifier of `Over X`. -/
private def truthOver : Over.mk (𝟙 X) ⟶ Over.mk (snd c.Ω X) :=
  Over.homMk (lift (tr c X) (𝟙 X))

/-- The characteristic map of a subobject in `Over X`. -/
private def χOver {U V : Over X} (m : U ⟶ V) [Mono m] : V ⟶ Over.mk (snd c.Ω X) :=
  Over.homMk (lift (c.χ m.left) V.hom)

omit [CartesianMonoidalCategory E] in
private lemma mkIdTerminal_from_left (U : Over X) : (Over.mkIdTerminal.from U).left = U.hom := by
  simp

private lemma χOver_w {U V : Over X} (m : U ⟶ V) [Mono m] :
    m ≫ χOver c m = Over.mkIdTerminal.from U ≫ truthOver c := by
  ext
  apply CartesianMonoidalCategory.hom_ext
  · simp only [χOver, truthOver, Over.comp_left, Over.homMk_left, Category.assoc, lift_fst]
    rw [(c.isPullback m.left).w, tr]
    exact (tr_eq c _).symm
  · simp [χOver, truthOver]

private lemma isPullback_χOver {U V : Over X} (m : U ⟶ V) [Mono m] :
    IsPullback m (Over.mkIdTerminal.from U) (χOver c m) (truthOver c) := by
  have key : ∀ s : PullbackCone (χOver c m) (truthOver c),
      ∃ l, l ≫ m.left = s.fst.left := fun s => by
    rw [← comp_χ_eq_tr_iff c]
    have := congrArg (fun k => k.left ≫ fst _ _) s.condition
    simp only [χOver, truthOver, Over.comp_left, Over.homMk_left, Category.assoc, lift_fst] at this
    rw [this]
    exact tr_eq c _
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ (χOver_w c m))
    (PullbackCone.IsLimit.mk (χOver_w c m) (fun s => Over.homMk (key s).choose (by
      rw [← Over.w m, ← Category.assoc, (key s).choose_spec, Over.w s.fst]))
      (fun s => Over.OverMorphism.ext (key s).choose_spec)
      (fun s => Over.mkIdTerminal.hom_ext _ _) ?_)
  intro s l hl _
  ext
  change l.left = (key s).choose
  rw [← cancel_mono m.left, (key s).choose_spec, ← hl, Over.comp_left]

private lemma uniq_χOver {U V : Over X} (m : U ⟶ V) [Mono m] (χ' : V ⟶ Over.mk (snd c.Ω X))
    (hχ' : IsPullback m (Over.mkIdTerminal.from U) χ' (truthOver c)) : χ' = χOver c m := by
  ext
  apply CartesianMonoidalCategory.hom_ext
  · change χ'.left ≫ fst _ _ = lift (c.χ m.left) V.hom ≫ fst _ _
    rw [lift_fst]
    apply eq_χ_of
    intro Z k
    constructor
    · intro hk
      have hw : Over.homMk (U := Over.mk (k ≫ V.hom)) (V := V) k rfl ≫ χ' =
          Over.mkIdTerminal.from _ ≫ truthOver c := by
        ext
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Over.comp_left, Over.homMk_left, Category.assoc, truthOver, lift_fst,
            mkIdTerminal_from_left, Over.mk_hom]
          rw [hk, tr]
          exact ((Category.assoc _ _ _).symm.trans (tr_eq c (k ≫ V.hom))).symm
        · simp only [Over.comp_left, Over.homMk_left, Category.assoc, truthOver, lift_snd,
            mkIdTerminal_from_left, Over.mk_hom]
          rw [show χ'.left ≫ snd c.Ω X = V.hom from Over.w χ']
          exact congrArg (k ≫ ·) (Category.comp_id V.hom).symm
      exact ⟨(hχ'.lift _ _ hw).left, by
        rw [← Over.comp_left, hχ'.lift_fst]
        rfl⟩
    · rintro ⟨l, rfl⟩
      have := congrArg (fun k => k.left ≫ fst _ _) hχ'.w
      simp only [Over.comp_left, Category.assoc, truthOver, Over.homMk_left, lift_fst] at this
      rw [Category.assoc, this, mkIdTerminal_from_left, tr, tr, ← Category.assoc]
      exact tr_eq c _
  · simpa [χOver] using Over.w χ'

/-- The subobject classifier of `Over X`. -/
private noncomputable def classifierOver : Subobject.Classifier (Over X) :=
  Subobject.Classifier.mkOfTerminalΩ₀ _ Over.mkIdTerminal _ (truthOver c)
    (fun m _ => χOver c m) (fun m _ => isPullback_χOver c m) (fun m _ => uniq_χOver c m)

end SliceClassifier

end Cartesian

end Logic

/-- **Fundamental theorem of topos theory.** If $E$ is an elementary topos and $X$ is an object
of $E$, then the slice category $E/X$ of objects of $E$ over $X$ is again an elementary topos.

Source: F. W. Lawvere & M. Tierney (elementary topos, 1970); see S. Mac Lane & I.
Moerdijk, *Sheaves in Geometry and Logic*, IV.7. Knill, *Some fundamental theorems in mathematics*,
§54. Via leanprover/lean-eval@38361be, problem `fundamental_topos_theory`. -/
public theorem fundamental_topos_theory {E : Type*} [Category E]
    (hE : IsTopos E) (X : E) : IsTopos (Over X) := by
  obtain ⟨_, cm, ⟨_⟩, ⟨⟨c⟩⟩⟩ := hE
  let _ := cm
  exact ⟨inferInstance, Over.cartesianMonoidalCategory X, ⟨closedOver c X⟩,
    ⟨⟨classifierOver c⟩⟩⟩

end ToposTheory

end MathlibExt.CategoryTheory.FundamentalToposWanted
