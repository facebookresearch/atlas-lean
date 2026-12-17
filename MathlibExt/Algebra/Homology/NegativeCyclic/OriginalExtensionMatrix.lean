/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.OriginalConnectingCochain
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The original split-coordinate extension matrix

For the actual completed column sequence $A\to M\to Q$, the original
graded splitting identifies $M^n$ with $A^n\oplus Q^n$. Its differential
has diagonal entries $d_A,d_Q$ and off-diagonal entry the original
connecting component $B_n=s_n d_M r_{n+1}$.

The matrix is constructed from those original maps. Its differential
square is zero by the earned connecting cocycle equation, and the
original coordinate maps give an explicit isomorphism back to $M$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "S" => negativeColumnSequence K p ε hc hs
local notation "spl" n => negativeColumnSequence_degreeSplitting K p ε hc hs n
local notation "A" => S.X₁
local notation "M" => S.X₂
local notation "Q" => S.X₃
local notation "B" n => originalConnectingComponent K p ε hc hs n

/-- **Original split-coordinate term of the completed extension.**

For the actual column sequence $S_p=(A\to M\to Q)$ over an Abelian
category with countable products, the matrix term in degree $n$ is
$E^n=A^n\oplus Q^n$, with its native binary biproduct coordinates.

Source: derived here. -/
def originalExtensionTerm (n : ℤ) : C := A.X n ⊞ Q.X n

/-- **Original extension-matrix differential.**

For the actual column sequence $S_p$ and original connecting component
$B_n:Q^n\to A^{n+1}$, the matrix differential is
$D_n=\left(\begin{smallmatrix}d_A^n&B_n\\0&d_Q^n\end{smallmatrix}\right)$
on $E^n=A^n\oplus Q^n$.

Source: derived here. -/
def originalExtensionDifferential (n : ℤ) :
    originalExtensionTerm K p ε hc hs n ⟶ originalExtensionTerm K p ε hc hs (n + 1) :=
  biprod.lift (biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ B n)
    (biprod.snd ≫ Q.d n (n + 1))

/-- **Original first-coordinate differential row.**

For $E^n=A^n\oplus Q^n$ in the actual column extension, the matrix
differential has first readout $\pi_A D_n=d_A^n\pi_A+B_n\pi_Q$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalExtensionDifferential_fst (n : ℤ) :
    originalExtensionDifferential K p ε hc hs n ≫ biprod.fst =
      biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ B n :=
  biprod.lift_fst _ _

/-- **Original second-coordinate differential row.**

For the original column extension and its matrix term $E^n$, the actual
second readout is $\pi_QD_n=d_Q^n\pi_Q$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem originalExtensionDifferential_snd (n : ℤ) :
    originalExtensionDifferential K p ε hc hs n ≫ biprod.snd =
      biprod.snd ≫ Q.d n (n + 1) :=
  biprod.lift_snd _ _

/-- **Square-zero of the original extension-matrix differential.**

For the actual column sequence $S_p$, $D_{n+1}D_n=0$ follows from
$d_A^2=d_Q^2=0$ and the earned original equation
$d_A^{n+1}B_n+B_{n+1}d_Q^n=0$.

Source: derived here. -/
theorem originalExtensionDifferential_sq (n : ℤ) :
    originalExtensionDifferential K p ε hc hs n ≫
      originalExtensionDifferential K p ε hc hs (n + 1) = 0 := by
  apply biprod.hom_ext
  · simp only [Category.assoc, originalExtensionDifferential_fst,
      Preadditive.comp_add, originalExtensionDifferential_fst_assoc,
      originalExtensionDifferential_snd_assoc, Preadditive.add_comp,
      HomologicalComplex.d_comp_d, CategoryTheory.Limits.comp_zero,
      CategoryTheory.Limits.zero_comp, zero_add]
    rw [← Preadditive.comp_add, originalConnectingComponent_closed,
      CategoryTheory.Limits.comp_zero]
  · simp only [Category.assoc, originalExtensionDifferential_snd,
      originalExtensionDifferential_snd_assoc, HomologicalComplex.d_comp_d,
      CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- **Actual original extension-matrix cochain complex.**

For the original column sequence $S_p=(A\to M\to Q)$, the cochain
complex $E$ has terms $A^n\oplus Q^n$ and the actual matrix differential
with original off-diagonal connecting component $B_n$.

Source: derived here. -/
def originalExtensionComplex : CochainComplex C ℤ :=
  CochainComplex.of (originalExtensionTerm K p ε hc hs)
    (originalExtensionDifferential K p ε hc hs) (originalExtensionDifferential_sq K p ε hc hs)

/-- **Original coordinate map into the completed middle term.**

For the original graded splitting $(r_n,s_n)$ of $S_p$, the map
$t_n:E^n\to M^n$ is $t_n=u_n\pi_A+s_n\pi_Q$.

Source: derived here. -/
def originalExtensionToMiddleTerm (n : ℤ) : originalExtensionTerm K p ε hc hs n ⟶ M.X n :=
  biprod.desc (S.f.f n) (spl n).s

/-- **Original inverse coordinate map from the completed middle term.**

For the actual column sequence and its graded splitting, the inverse
coordinate map is $c_n:M^n\to E^n$, with $\pi_Ac_n=r_n$ and $\pi_Qc_n=q_n$.

Source: derived here. -/
def originalExtensionFromMiddleTerm (n : ℤ) : M.X n ⟶ originalExtensionTerm K p ε hc hs n :=
  biprod.lift (spl n).r (S.g.f n)

/-- **Original reconstruction identity of the middle term.**

For the actual column splitting, $t_nc_n=1_{M^n}$ is exactly the
original head-and-tail identity $u_nr_n+s_nq_n=1_{M^n}$.

Source: derived here. -/
theorem originalExtensionFromMiddle_toMiddle (n : ℤ) :
    originalExtensionFromMiddleTerm K p ε hc hs n ≫
      originalExtensionToMiddleTerm K p ε hc hs n = 𝟙 _ := by
  rw [originalExtensionFromMiddleTerm, originalExtensionToMiddleTerm, biprod.lift_desc]
  exact (spl n).id

/-- **Original inverse identity in split coordinates.**

For the actual column sequence, $c_nt_n=1_{E^n}$ follows from its original
splitting equations $r_nu_n=1$, $q_ns_n=1$, and zero cross-coordinates.

Source: derived here. -/
theorem originalExtensionToMiddle_fromMiddle (n : ℤ) :
    originalExtensionToMiddleTerm K p ε hc hs n ≫
      originalExtensionFromMiddleTerm K p ε hc hs n = 𝟙 _ := by
  apply biprod.hom_ext
  · rw [Category.assoc, originalExtensionFromMiddleTerm, biprod.lift_fst]
    apply biprod.hom_ext'
    · simp only [originalExtensionToMiddleTerm, biprod.inl_desc_assoc,
        (spl n).f_r, Category.id_comp, biprod.inl_fst]
    · simp only [originalExtensionToMiddleTerm, biprod.inr_desc_assoc,
        (spl n).s_r, Category.id_comp, biprod.inr_fst]
  · rw [Category.assoc, originalExtensionFromMiddleTerm, biprod.lift_snd]
    apply biprod.hom_ext'
    · have hzero : S.f.f n ≫ S.g.f n = 0 := by
        exact congrArg (fun f => f.f n) S.zero
      simp only [originalExtensionToMiddleTerm, biprod.inl_desc_assoc, hzero,
        Category.id_comp, biprod.inl_snd]
    · simp only [originalExtensionToMiddleTerm, biprod.inr_desc_assoc,
        (spl n).s_g, Category.id_comp, biprod.inr_snd]

/-- **Actual differential square of the original coordinate reconstruction.**

For the original completed column sequence, the reconstruction maps
$t_n:E^n\to M^n$ satisfy $d_M^nt_n=t_{n+1}D_n$. Its second-coordinate
equation is exactly the original inclusion formula for $B_n$.

Source: derived here. -/
theorem originalExtensionToMiddleTerm_comm (n : ℤ) :
    originalExtensionDifferential K p ε hc hs n ≫
        originalExtensionToMiddleTerm K p ε hc hs (n + 1) =
      originalExtensionToMiddleTerm K p ε hc hs n ≫ M.d n (n + 1) := by
  apply biprod.hom_ext'
  · simp only [Category.assoc, originalExtensionDifferential,
      originalExtensionToMiddleTerm, biprod.inl_lift_assoc,
      Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inl_snd_assoc,
      CategoryTheory.Limits.zero_comp, zero_add, Category.id_comp,
      biprod.lift_desc, Preadditive.add_comp, CategoryTheory.Limits.comp_zero,
      add_zero, biprod.inl_desc_assoc, S.f.comm]
  · have h := originalConnectingComponent_inclusion K p ε hc hs n
    have hadd : B n ≫ S.f.f (n + 1) + Q.d n (n + 1) ≫ (spl (n + 1)).s =
        (spl n).s ≫ M.d n (n + 1) := (eq_sub_iff_add_eq).1 h
    simpa only [Category.assoc, originalExtensionDifferential,
      originalExtensionToMiddleTerm, biprod.inr_lift_assoc,
      Preadditive.comp_add, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
      CategoryTheory.Limits.zero_comp, zero_add, Category.id_comp,
      biprod.lift_desc, Preadditive.add_comp, CategoryTheory.Limits.comp_zero,
      add_zero, biprod.inr_desc_assoc] using hadd

/-- **Actual original matrix-to-middle cochain map.**

For the original completed column sequence, the degreewise reconstruction
$t_n=u_n\pi_A+s_n\pi_Q$ is an actual cochain map $t:E\to M$.
It retains the original extension differential and original splitting maps.

Source: derived here. -/
def originalExtensionToMiddle : originalExtensionComplex K p ε hc hs ⟶ M :=
  CochainComplex.ofHom (originalExtensionToMiddleTerm K p ε hc hs)
    (fun n => (originalExtensionToMiddleTerm_comm K p ε hc hs n).symm)

/-- **Original degreewise inverse coordinates of the reconstruction map.**

For the actual original extension $E\to M$, its degree-$n$ component
is invertible with inverse $(r_n,q_n):M^n\to A^n\oplus Q^n$.
Both inverse equations are the original graded splitting identities.

Source: derived here. -/
def originalExtensionTermIso (n : ℤ) :
    originalExtensionTerm K p ε hc hs n ≅ M.X n where
  hom := originalExtensionToMiddleTerm K p ε hc hs n
  inv := originalExtensionFromMiddleTerm K p ε hc hs n
  hom_inv_id := originalExtensionToMiddle_fromMiddle K p ε hc hs n
  inv_hom_id := originalExtensionFromMiddle_toMiddle K p ε hc hs n

/-- **Earned original extension-matrix comparison isomorphism.**

For the original completed column sequence $A\to M\to Q$, the actual
matrix complex $E=(A^n\oplus Q^n,D_n)$ is isomorphic to the original
middle complex $M$, through its original reconstruction and inverse
coordinate maps. No comparison isomorphism is a hypothesis.

Source: derived here. -/
def originalExtensionIso : originalExtensionComplex K p ε hc hs ≅ M :=
  HomologicalComplex.Hom.isoOfComponents (originalExtensionTermIso K p ε hc hs)
    (fun n m hnm => by
      change n + 1 = m at hnm
      subst m
      exact (originalExtensionToMiddleTerm_comm K p ε hc hs n).symm)

end CochainComplex.NegativeCyclic
