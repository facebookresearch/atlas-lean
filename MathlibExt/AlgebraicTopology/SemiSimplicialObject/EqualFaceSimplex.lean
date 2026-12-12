/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Tactic

/-! # The simplex with all faces of equal dimension identified

The bound $b$ counts occupied degrees: the quotient of an $n$-simplex is stage
$n+1$, and stage zero is empty. These are semisimplicial sets, with no degeneracies.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u v
namespace EqualFaceSimplex

private lemma len_le {i j : SemiSimplexCategory} (f : i ⟶ j) : i.len ≤ j.len :=
  SimplexCategory.len_le_of_mono (SemiSimplexCategory.toSimplexCategory.map f)

/-- **The equal-face quotient in semisimplicial degrees.** Stage $b$ has one ordered simplex
in each degree $k<b$ and none in higher degrees. A face of its unique simplex is the
unique simplex in the lower degree. The quotient of the $n$-simplex is stage $n+1$.

Source: The quotient is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
@[expose] def stage (b : ℕ) : SemiSimplicialObject (Type 0) where
  obj d := PLift (d.unop.len < b)
  map f := ↾fun x ↦ ⟨lt_of_le_of_lt (SimplexCategory.len_le_of_mono
    (SemiSimplexCategory.toSimplexCategory.map f.unop)) x.down⟩

private def face {d : SemiSimplexCategory} {n : ℕ} (h : d.len ≤ n) : d ⟶ ⦋n⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (Fin.castLEOrderEmb (Nat.succ_le_succ h))

-- The map from the representable ordered simplex forgets its face embedding.
def projection (n : ℕ) : yoneda.obj ⦋n⦌ₛ ⟶ stage (n + 1) where
  app _ := ↾fun f ↦ ⟨Nat.lt_succ_of_le (len_le f)⟩

theorem projection_onto (n : ℕ) (d : SemiSimplexCategoryᵒᵖ) :
    Function.Surjective ((projection n).app d) := fun x ↦
  ⟨face (Nat.le_of_lt_succ x.down), Subsingleton.elim (α := PLift (d.unop.len < n + 1)) ..⟩

/-- **Universal property of identifying equal-dimensional faces.** A map out of the
representable ordered $n$-simplex factors uniquely through the face quotient exactly
when it assigns the same simplex to any two faces of the same dimension. The target
may be any semisimplicial set.

Source: Derived here for the identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
theorem desc_iff (n : ℕ) {Y : SemiSimplicialObject (Type 0)} (f : yoneda.obj ⦋n⦌ₛ ⟶ Y) :
    (∃! g : stage (n + 1) ⟶ Y, projection n ≫ g = f) ↔
      ∀ d (a b : d.unop ⟶ ⦋n⦌ₛ), f.app d a = f.app d b := by
  constructor
  · rintro ⟨g, rfl, _⟩ d a b
    exact congrArg (g.app d) (Subsingleton.elim (α := PLift (d.unop.len < n + 1))
      ((projection n).app d a) ((projection n).app d b))
  · intro h
    let g : stage (n + 1) ⟶ Y := {
      app d := ↾fun x ↦ f.app d (face (Nat.le_of_lt_succ x.down))
      naturality := by
        intro i j φ; ext x
        change f.app j _ = Y.map φ (f.app i _)
        exact (h j _ _).trans (ConcreteCategory.congr_hom (f.naturality φ) _) }
    refine ⟨g, ?_, ?_⟩
    · ext d x; exact h d _ x
    · intro l eq; ext d x; obtain ⟨a, rfl⟩ := projection_onto n d x
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq d) a).trans (h d _ _)

@[expose] def inclusion {a b : ℕ} (h : a ≤ b) : stage a ⟶ stage b where
  app d := ↾fun x ↦ ⟨x.down.trans_le h⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
variable (R : C)

abbrev chains (b : ℕ) : ChainComplex C ℕ :=
  (semiSimplicialAlternatingFaceMapComplex C).obj (stage b ⋙ sigmaConst.obj R)

def chainIncl {a b : ℕ} (h : a ≤ b) : chains R a ⟶ chains R b :=
  (semiSimplicialAlternatingFaceMapComplex C).map
    (Functor.whiskerRight (inclusion h) (sigmaConst.obj R))

def cell {k b : ℕ} (h : k < b) : R ⟶ (chains R b).X k := Sigma.ι (fun _ : PLift (k < b) ↦ R) ⟨h⟩

private def cellIso {k b : ℕ} (h : k < b) : R ≅ (chains R b).X k := by
  letI : Unique (PLift (k < b)) := ⟨⟨⟨h⟩⟩, fun _ ↦ Subsingleton.elim ..⟩
  exact (coproductUniqueIso (fun _ : PLift (k < b) ↦ R)).symm
private lemma cellIso_hom {k b : ℕ} (h : k < b) : (cellIso R h).hom = cell R h := by
  let : Unique (PLift (k < b)) := ⟨⟨⟨h⟩⟩, fun _ ↦ Subsingleton.elim ..⟩
  exact coproductUniqueIso_inv _

private lemma dead {b k : ℕ} (h : b ≤ k) : IsZero ((chains R b).X k) := by
  rw [IsZero.iff_id_eq_zero]; apply Sigma.hom_ext
  intro i; exact (Nat.not_lt_of_ge h i.down).elim

@[simp, reassoc] theorem cell_inclusion {k a b : ℕ} (h : a ≤ b) (hk : k < a) :
    cell R hk ≫ (chainIncl R h).f k = cell R (hk.trans_le h) := by
  change Sigma.ι (fun _ : PLift (k < a) ↦ R) ⟨hk⟩ ≫
    Sigma.map' (f := fun _ : PLift (k < b) ↦ R)
      (fun _ ↦ (⟨hk.trans_le h⟩ : PLift (k < b))) (fun _ ↦ 𝟙 R) = _
  simp [cell]

/-- **Boundary of the unique oriented simplex.** For an occupied degree $k+1$, the
boundary of its generator is the generator in degree $k$ if $k+1$ is even, and zero
if $k+1$ is odd. This uses every face with its alternating sign, even when the faces
are identified.

Source: The computation is derived here for the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131, using the simplicial boundary on pp. 104–105. -/
theorem cell_boundary {k b : ℕ} (h : k + 1 < b) :
    cell R h ≫ (chains R b).d (k + 1) k =
      if Even (k + 1) then cell R (by omega : k < b) else 0 := by
  rw [semiSimplicialAlternatingFaceMapComplex_obj_d]
  simp only [SemiSimplicialAlternatingFaceMapComplex.objD, Preadditive.comp_sum,
    Preadditive.comp_zsmul]
  have eq (i : Fin (k + 2)) :
      cell R h ≫ SemiSimplicialObject.δ (stage b ⋙ sigmaConst.obj R) i = cell R (by omega) := by
    change Sigma.ι (fun _ : PLift (k + 1 < b) ↦ R) ⟨h⟩ ≫
      Sigma.map' (f := fun _ : PLift (k < b) ↦ R)
        (fun _ ↦ (⟨by omega⟩ : PLift (k < b))) (fun _ ↦ 𝟙 R) = _
    simp [cell]
  simp_rw [eq]; rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
  rcases k.even_or_odd with e | e <;> simp [Nat.even_add_one, e]

private lemma cell_isIso {k b : ℕ} (h : k < b) : IsIso (cell R h) :=
  cellIso_hom R h ▸ (cellIso R h).isIso_hom

/-- **Relative chains for an interval of equal-face skeleta.** For $a\le b$, quotient
the chains of stage $b$ by those of stage $a$, taking the cokernel of the skeletal inclusion.
Exactly the degrees $a\le k<b$ retain a cell. For $a=b$ the quotient is zero, and
for $a=0$ no cells are removed.

Source: Derived here for the skeleta of the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
abbrev relative {a b : ℕ} (h : a ≤ b) := cokernel (chainIncl R h)

def relativeCell {a b k : ℕ} (h : a ≤ b) (hk : k < b) : R ⟶ (relative R h).X k :=
  cell R hk ≫ (cokernel.π (chainIncl R h)).f k

private lemma quotient_isIso {a b k : ℕ} (h : a ≤ b) (hk : a ≤ k) :
    IsIso ((cokernel.π (chainIncl R h)).f k) := by
  let F := HomologicalComplex.eval C (ComplexShape.down ℕ) k
  let f := chainIncl R h
  have z : F.map f = 0 := (dead R hk).eq_of_src _ _
  have : IsIso (cokernel.π (F.map f)) :=
    CokernelCofork.IsColimit.isIso_π _ (colimit.isColimit (parallelPair (F.map f) 0)) z
  exact IsIso.of_isIso_fac_right (PreservesCokernel.π_iso_hom F f)

private lemma relative_dead {a b k : ℕ} (h : a ≤ b) (hk : ¬(a ≤ k ∧ k < b)) :
    IsZero ((relative R h).X k) := by
  let F := HomologicalComplex.eval C (ComplexShape.down ℕ) k
  let f := chainIncl R h
  apply IsZero.of_iso _ (PreservesCokernel.iso F f)
  by_cases l : k < a
  · have := cell_isIso R l
    have := cell_isIso R (l.trans_le h)
    have : IsIso (F.map f) := IsIso.of_isIso_fac_left (cell_inclusion R h l)
    exact isZero_cokernel_of_epi _
  · exact IsZero.of_epi (cokernel.π (F.map f)) (dead R (by omega : b ≤ k))

-- Both the absolute chains and the degreewise cokernel have the same alternating
-- differential on their occupied band. Work with the marked cell maps, not the ranks.
private structure Band (K : ChainComplex C ℕ) (a b : ℕ) where
  gen : ∀ k, a ≤ k → k < b → (R ⟶ K.X k)
  iso : ∀ k l t, IsIso (gen k l t)
  empty : ∀ k, ¬(a ≤ k ∧ k < b) → IsZero (K.X k)
  step : ∀ k (l : a ≤ k) (t : k + 1 < b), gen (k + 1) (by omega) t ≫ K.d (k + 1) k =
    if Even (k + 1) then gen k l (by omega) else 0

private def absBand (b : ℕ) : Band R (chains R b) 0 b where
  gen _ _ h := cell R h
  iso _ _ h := cell_isIso R h
  empty k hk := dead R (by omega)
  step _ _ t := cell_boundary R t

private def relBand {a b : ℕ} (h : a ≤ b) : Band R (relative R h) a b where
  gen _ _ t := relativeCell R h t
  iso k l t := by
    have := cell_isIso R t; have := quotient_isIso R h l
    unfold relativeCell; infer_instance
  empty _ := relative_dead R h
  step k l t := by
    unfold relativeCell; rw [Category.assoc, (cokernel.π (chainIncl R h)).comm, ← Category.assoc,
      cell_boundary R t]; split_ifs <;> simp

/-- **Endpoint index condition for an equal-face skeletal interval.** A degree $k$ is
selected if $a\le k<b$ and it is either the even bottom degree $a$ or the odd top
degree $b-1$. For a one-cell interval this selects exactly that cell.

Source: This indexing convention for the relative calculation is derived here from the
quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
@[expose] def Survives (a b k : ℕ) : Prop :=
  a ≤ k ∧ k < b ∧ ((k = a ∧ Even k) ∨ (k + 1 = b ∧ Odd k))

variable {R} {K : ChainComplex C ℕ} {a b : ℕ}
omit [HasCoproducts.{0} C] in
private lemma Band.odd_zero (B : Band R K a b) (j : ℕ) (h : ¬ Even (j + 1)) :
    K.d (j + 1) j = 0 := by
  by_cases l : a ≤ j
  · by_cases t : j + 1 < b
    · have := B.iso (j + 1) (by omega) t
      rw [← cancel_epi (B.gen (j + 1) (by omega) t), comp_zero, B.step j l t, ite_eq_right h]
    · exact (B.empty _ (by omega)).eq_of_src _ _
  · exact (B.empty _ (by omega)).eq_of_tgt _ _

omit [HasCoproducts.{0} C] in
private lemma Band.even_iso (B : Band R K a b) (j : ℕ) (l : a ≤ j) (t : j + 1 < b)
    (h : Even (j + 1)) : IsIso (K.d (j + 1) j) := by
  have := B.iso (j + 1) (by omega) t; have := B.iso j l (by omega)
  exact IsIso.of_isIso_fac_left ((B.step j l t).trans (ite_eq_left h))

omit [HasCoproducts.{0} C] in
private lemma Band.vanish (B : Band R K a b) (k : ℕ) (h : ¬ Survives a b k) :
    IsZero (K.homology k) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  by_cases inside : a ≤ k ∧ k < b
  · rcases k.even_or_odd with even | odd
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by
        rintro rfl; exact h ⟨inside.1, inside.2, Or.inl ⟨by omega, even⟩⟩)
      have l : a ≤ j := by by_contra! hh; exact h ⟨inside.1, inside.2, Or.inl ⟨by omega, even⟩⟩
      have := B.even_iso j l inside.2 even
      let S := K.sc (j + 1)
      have hg : Mono S.g := by
        change Mono (K.d (j + 1) ((ComplexShape.down ℕ).next (j + 1)))
        rw [ChainComplex.next_nat_succ]; infer_instance
      exact (S.exact_iff_mono (by rw [← cancel_mono S.g, S.zero, zero_comp])).mpr hg
    · have t : k + 1 < b := by by_contra! hh; exact h ⟨inside.1, inside.2, Or.inr ⟨by omega, odd⟩⟩
      have := B.even_iso k inside.1 t ((Nat.even_add_one).mpr (Nat.not_even_iff_odd.mpr odd))
      let S := K.sc k
      have hf : Epi S.f := by
        change Epi (K.d ((ComplexShape.down ℕ).prev k) k)
        rw [ChainComplex.prev]; infer_instance
      exact (S.exact_iff_epi (by rw [← cancel_epi S.f, S.zero, comp_zero])).mpr hf
  · exact HomologicalComplex.ExactAt.of_isZero (B.empty k inside)

omit [HasCoproducts.{0} C] in
private lemma Band.survive_d (B : Band R K a b) {k : ℕ} (h : Survives a b k) :
    K.d (k + 1) k = 0 ∧ K.d k ((ComplexShape.down ℕ).next k) = 0 := by
  obtain ⟨l, t, (⟨rfl, he⟩ | ⟨hb, ho⟩)⟩ := h
  · refine ⟨B.odd_zero k (by simpa [Nat.even_add_one] using he), ?_⟩
    cases k with
    | zero => rw [ChainComplex.next_nat_zero]; exact K.shape _ _ (by decide)
    | succ j => rw [ChainComplex.next_nat_succ]; exact (B.empty j (by omega)).eq_of_tgt _ _
  · refine ⟨(B.empty _ (by omega)).eq_of_src _ _, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by rintro rfl; simp at ho)
    rw [ChainComplex.next_nat_succ]; exact B.odd_zero j (Nat.not_even_iff_odd.mpr ho)

private def Band.coordinate (B : Band R K a b) {k : ℕ} (h : Survives a b k) : K.homology k ≅ R :=
  have := B.iso k h.1 h.2.1
  (K.isoHomologyπ (k + 1) k (ChainComplex.prev ..) (B.survive_d h).1).symm ≪≫
    K.iCyclesIso k _ rfl (B.survive_d h).2 ≪≫ (asIso (B.gen k h.1 h.2.1)).symm

variable (R)

/-- **Relative homology coordinates at the ends of the face-identified filtration.**
For $a\le b$ take the quotient of the chains in degrees below $b$ by the chains in
degrees below $a$. Its homology is a copy of the coefficient object in each occupied
even bottom degree or odd top degree. The surviving coordinate is the coefficient
of the unique cell, with the increasing order of vertices as orientation.

Source: Derived here for skeletal pairs of the simplex quotient posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.1, Exercise 9, p. 131; relative chains are described on pp. 115–116. -/
def relativeCoordinate (hab : a ≤ b) {k : ℕ} (h : Survives a b k) :
    (relative R hab).homology k ≅ R := (relBand R hab).coordinate h

/-- **All other relative homology of equal-face skeleta vanishes.** For degrees below
$a$, at least $b$, or in the interval $[a,b)$ but neither its even bottom nor its odd
top, the relative homology is zero. For $a=b$ this holds in every degree.

Source: Derived here for skeletal pairs of the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
theorem relative_vanish (hab : a ≤ b) (k : ℕ) (h : ¬ Survives a b k) :
    IsZero ((relative R hab).homology k) := (relBand R hab).vanish k h

private lemma abs_survives {n k : ℕ} (h : k = 0 ∨ k = n ∧ Odd n) : Survives 0 (n + 1) k := by
  rcases h with rfl | ⟨rfl, h⟩
  · exact ⟨Nat.zero_le _, by omega, Or.inl ⟨rfl, by decide⟩⟩
  · exact ⟨Nat.zero_le _, by omega, Or.inr ⟨rfl, h⟩⟩

/-- **Homology of the simplex with all faces of each dimension identified.** In degree
zero the homology is the coefficient object. For a positive odd simplex dimension
$n$, it is also the coefficient object in degree $n$. The coordinate comes from the
unique vertex or the oriented top simplex, respectively.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. The marked coordinate and the general coefficient
object are derived here. -/
def absoluteCoordinate (n k : ℕ) (h : k = 0 ∨ k = n ∧ Odd n) :
    (chains R (n + 1)).homology k ≅ R :=
  (absBand R (n + 1)).coordinate (abs_survives h)

/-- **Vanishing degrees of the equal-face simplex quotient.** All positive homology
of the even-dimensional quotient vanishes. For an odd-dimensional quotient the only
possible positive homology is in its top degree. Degrees above the simplex dimension
are included.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131, for integral homology. The version for coefficient objects in an
abelian category with the required coproducts is derived here. -/
theorem absolute_vanish (n k : ℕ) (h : ¬ (k = 0 ∨ k = n ∧ Odd n)) :
    IsZero ((chains R (n + 1)).homology k) := by
  apply (absBand R (n + 1)).vanish
  rintro ⟨_, _, (⟨rfl, _⟩ | ⟨e, o⟩)⟩
  · exact h (Or.inl rfl)
  · obtain rfl : k = n := by omega
    exact h (Or.inr ⟨rfl, o⟩)

omit [HasCoproducts.{0} C] in
private lemma Band.marked (B : Band R K a b) {k : ℕ} (h : Survives a b k)
    (w : B.gen k h.1 h.2.1 ≫ K.d k ((ComplexShape.down ℕ).next k) = 0) :
    (B.coordinate h).inv = K.liftCycles (B.gen k h.1 h.2.1) _ rfl w ≫ K.homologyπ k := by
  have hg := B.iso k h.1 h.2.1
  let e := K.iCyclesIso k _ rfl (B.survive_d h).2
  change (B.gen k h.1 h.2.1 ≫ e.inv) ≫ K.homologyπ k = _
  congr 1; apply (cancel_mono (K.iCycles k)).mp
  rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id, Category.comp_id,
    K.liftCycles_i]

theorem relativeCell_cycle (hab : a ≤ b) {k : ℕ} (h : Survives a b k) :
    relativeCell R hab h.2.1 ≫ (relative R hab).d k ((ComplexShape.down ℕ).next k) = 0 := by
  rw [((relBand R hab).survive_d h).2, comp_zero]

/-- **The relative generator is the class of the oriented surviving cell.** In a
surviving degree of a skeletal interval, the inverse homology coordinate inserts
the coefficient at the unique simplex, projects it to relative chains, and takes
its cycle class. No choice of an abstract isomorphism or an orientation sign remains.

Source: Derived here for the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
theorem relativeCoordinate_inv (hab : a ≤ b) {k : ℕ} (h : Survives a b k) :
    (relativeCoordinate R hab h).inv = (relative R hab).liftCycles (relativeCell R hab h.2.1)
      _ rfl (relativeCell_cycle R hab h) ≫ (relative R hab).homologyπ k :=
  (relBand R hab).marked R h _

/-- **Every strict skeletal inclusion of equal-face simplices kills positive homology.**
For $m<n$, the inclusion of the quotient of the $m$-simplex into that of the
$n$-simplex induces zero in every positive degree. In particular the odd top class
is lost already on adjoining the very next simplex.

Source: Derived here from the face identifications posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
theorem inclusion_positive {m n : ℕ} (h : m < n) (k : ℕ) (hk : k ≠ 0) :
    HomologicalComplex.homologyMap (chainIncl R (Nat.succ_le_succ h.le)) k = 0 := by
  by_cases e : k = m
  · exact (absolute_vanish R n k (by omega)).eq_of_tgt _ _
  · exact (absolute_vanish R m k (by tauto)).eq_of_src _ _

theorem absoluteCell_cycle (n k : ℕ) (h : k = 0 ∨ k = n ∧ Odd n) :
    cell R (by rcases h with rfl | ⟨rfl, _⟩ <;> omega : k < n + 1) ≫
      (chains R (n + 1)).d k ((ComplexShape.down ℕ).next k) = 0 := by
  rw [((absBand R (n + 1)).survive_d (abs_survives h)).2, comp_zero]

theorem absoluteCoordinate_inv (n k : ℕ) (h : k = 0 ∨ k = n ∧ Odd n) :
    (absoluteCoordinate R n k h).inv = (chains R (n + 1)).liftCycles
      (cell R (by rcases h with rfl | ⟨rfl, _⟩ <;> omega : k < n + 1)) _ rfl
      (absoluteCell_cycle R n k h) ≫ (chains R (n + 1)).homologyπ k :=
  (absBand R (n + 1)).marked R (abs_survives h) _

theorem oneCell (k : ℕ) : Survives k (k + 1) k :=
  ⟨le_rfl, Nat.lt_succ_self _, k.even_or_odd.imp (fun h ↦ ⟨rfl, h⟩) (fun h ↦ ⟨rfl, h⟩)⟩

abbrev pairSequence {a b : ℕ} (hab : a ≤ b) : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition (chainIncl R hab))

theorem shortExact {a b : ℕ} (hab : a ≤ b) : (pairSequence R hab).ShortExact where
  exact := (pairSequence R hab).exact_of_g_is_cokernel (cokernelIsCokernel _)
  mono_f := HomologicalComplex.mono_of_mono_f _ fun k ↦ by
    by_cases l : k < a
    · have := cell_isIso R l; have := cell_isIso R (l.trans_le hab)
      have : IsIso ((chainIncl R hab).f k) := IsIso.of_isIso_fac_left (cell_inclusion R hab l)
      exact inferInstanceAs (Mono ((chainIncl R hab).f k))
    · exact ⟨fun u v _ ↦ (dead R (Nat.le_of_not_gt l)).eq_of_tgt u v⟩
  epi_g := inferInstanceAs (Epi (cokernel.π (chainIncl R hab)))

/-- **The skeletal quotient splits separately in each chain degree.** Projecting the
chains at stage $b$ to the chains relative to stage $a$ has a section in each degree.
These degreewise sections are not asserted to commute with the differentials.

Source: Derived here for the face identifications posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131; see p. 115 for relative chains. -/
theorem split_projection {a b : ℕ} (h : a ≤ b) (k : ℕ) : IsSplitEpi ((pairSequence R h).g.f k) := by
  by_cases l : a ≤ k
  · have := quotient_isIso R h l
    exact inferInstanceAs (IsSplitEpi ((cokernel.π (chainIncl R h)).f k))
  · exact IsSplitEpi.mk' ⟨0, (relative_dead R h (by omega : ¬ (a ≤ k ∧ k < b))).eq_of_src _ _⟩

/-- **Connecting maps for attaching a simplex in the equal-face filtration.** On adding
a positive even-dimensional simplex, its oriented relative class goes to the preceding odd
absolute generator with positive sign. The connecting map is an isomorphism in the
marked coordinates, not multiplication by the number of faces.

Source: Derived here from the identifications posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131, using the relative connecting map on pp. 116–117. -/
theorem connecting_even (k : ℕ) (ho : Odd k) :
    (relativeCoordinate R (Nat.le_succ (k + 1)) (oneCell (k + 1))).inv ≫
      (shortExact R (Nat.le_succ (k + 1))).δ (k + 1) k rfl =
        (absoluteCoordinate R k k (.inr ⟨rfl, ho⟩)).inv := by
  let i := Nat.le_succ (k + 1)
  let S := pairSequence R i
  have even : Even (k + 1) := Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)
  let x₃ := relativeCell R i (Nat.lt_succ_self (k + 1))
  let x₂ := cell R (Nat.lt_succ_self (k + 1))
  let x₁ := cell R (Nat.lt_succ_self k)
  have z : x₃ ≫ S.X₃.d (k + 1) k = 0 := by
    have e := relativeCell_cycle R i (oneCell (k + 1))
    change x₃ ≫ S.X₃.d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) = 0 at e
    rw [ChainComplex.next_nat_succ] at e; exact e
  have face : x₁ ≫ S.f.f k = x₂ ≫ S.X₂.d (k + 1) k :=
    (cell_inclusion R i (Nat.lt_succ_self k)).trans
      ((cell_boundary R (Nat.lt_succ_self (k + 1))).trans (ite_eq_left even)).symm
  have eq := (shortExact R i).δ_eq (k + 1) k rfl x₃ z x₂ rfl x₁ face _ rfl
  rw [relativeCoordinate_inv, absoluteCoordinate_inv, Category.assoc]
  exact eq

/-- **Attaching an odd-dimensional equal-face simplex has zero connecting map.** The
relative generator of the newly added odd simplex has zero boundary in the previous
skeleton, including for an edge attached to the vertex.

Source: Derived here for the identification posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131, using the relative connecting map on pp. 116–117. -/
theorem connecting_odd (k : ℕ) (he : Even k) :
    (shortExact R (Nat.le_succ (k + 1))).δ (k + 1) k rfl = 0 := by
  let i := Nat.le_succ (k + 1)
  let S := pairSequence R i
  let x₃ := relativeCell R i (Nat.lt_succ_self (k + 1))
  let x₂ := cell R (Nat.lt_succ_self (k + 1))
  have z : x₃ ≫ S.X₃.d (k + 1) k = 0 := by
    have e := relativeCell_cycle R i (oneCell (k + 1))
    change x₃ ≫ S.X₃.d (k + 1) ((ComplexShape.down ℕ).next (k + 1)) = 0 at e
    rw [ChainComplex.next_nat_succ] at e; exact e
  have face : (0 : R ⟶ S.X₁.X k) ≫ S.f.f k = x₂ ≫ S.X₂.d (k + 1) k := by
    rw [zero_comp]; exact ((cell_boundary R (Nat.lt_succ_self (k + 1))).trans
      (ite_eq_right (by simpa only [Nat.even_add_one, not_not] using he))).symm
  have eq := (shortExact R i).δ_eq (k + 1) k rfl x₃ z x₂ rfl 0 face _ rfl
  apply (cancel_epi (relativeCoordinate R i (oneCell (k + 1))).inv).mp
  rw [relativeCoordinate_inv, Category.assoc, comp_zero]
  apply eq.trans
  have hz (w) : S.X₁.liftCycles (0 : R ⟶ S.X₁.X k) _ rfl w = 0 := by
    rw [← cancel_mono (S.X₁.iCycles k), HomologicalComplex.liftCycles_i, zero_comp]
  rw [hz, zero_comp]

/-- **The vertex class persists through every equal-face skeleton.** Under the
coordinates given by the oriented vertex, the degree-zero homology map of any inclusion
between nonempty stages is the identity on the coefficient object.

Source: Derived here from the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 9, p. 131. -/
theorem inclusion_vertex {m n : ℕ} (h : m ≤ n) :
    (absoluteCoordinate R m 0 (Or.inl rfl)).inv ≫
      HomologicalComplex.homologyMap (chainIncl R (Nat.succ_le_succ h)) 0 =
        (absoluteCoordinate R n 0 (Or.inl rfl)).inv := by
  rw [absoluteCoordinate_inv, absoluteCoordinate_inv, Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  congr 1; apply (cancel_mono ((chains R (n + 1)).iCycles 0)).mp
  rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, cell_inclusion]

end EqualFaceSimplex
