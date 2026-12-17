/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.WeightedCoordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Tactic

/-!
# Original negative-cyclic rows for the finite-prefix construction

The original weighted product has objects $K_{p+n}^{i-2n}$ in column $n$.
Its diagonal row map is the internal differential. Its earlier-column
matrix has one possible nonzero entry: column $n-1$ maps to column $n$
through the original mixed component.

These maps satisfy the full finite earlier-row formula in every pair of
cochain degrees. This supplies the row input of the existing product-prefix
construction for the actual negative-cyclic complex.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open scoped BigOperators

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)

/-- **Original diagonal map for a finite prefix.**

Let $C$ be preadditive and let $K_w$ be cochain complexes. For $p,i,j\in\mathbb Z$ and
$n\in\mathbb N$, put $X_{i,n}=K_{p+n}^{i-2n}$.

For $i,j\in\mathbb Z$ and $n\ge0$, $b_{i,j,n}=d_{K_{p+n}}^{i-2n,j-2n}$ if $j=i+1$, and
$b_{i,j,n}=0$ otherwise.

Source: derived here. -/
def negativePrefixInternal (i j : ℤ) (n : ℕ) :
    weightedFamily K p i n ⟶ weightedFamily K p j n :=
  if h : i + 1 = j then weightedInternal K p i n ≫
    eqToHom (congrArg (fun z : ℤ => weightedFamily K p z n) h) else 0

/-- **Original earlier-column entry for a finite prefix.**

Let $C$ be preadditive and let $\epsilon_w:K_w\to K_{w+1}$ be degree-$-1$ cochains. Put
$X_{i,n}=K_{p+n}^{i-2n}$ for $p,i\in\mathbb Z$, $n\in\mathbb N$. Closedness and square-zero are
not needed for this individual entry.

For $k<n$, $a_{i,j;n,k}=\epsilon_{p+k}^{i-2k}:X_{i,k}\to X_{j,n}$ when $n=k+1$ and $j=i+1$, and
is zero otherwise.

Source: derived here. -/
def negativePrefixEntry (i j : ℤ) (n : ℕ) (k : Fin n) :
    weightedFamily K p i k.val ⟶ weightedFamily K p j n :=
  if h : k.val + 1 = n ∧ i + 1 = j then weightedMixed K ε p i k.val ≫
    eqToHom (congrArg (fun z : ℤ × ℕ => weightedFamily K p z.1 z.2)
      (show (i + 1, k.val + 1) = (j, n) from Prod.ext h.2 h.1)) else 0

/-- **Single preceding-column contribution.**

Let $C$ be preadditive and let $\epsilon_w:K_w\to K_{w+1}$ be degree-$-1$ cochains. Put
$X_{i,n}=K_{p+n}^{i-2n}$ and assume $\prod_{n\ge0}X_{i,n}$ exists. Let $a$ denote the incoming
single-column entry and $\pi_{i,n}$ its original product projection.

For $n\ge0$, $\sum_{k=0}^{n}a_{i,i+1;n+1,k}\pi_{i,k}=\epsilon_{p+n}^{i-2n}\pi_{i,n}$. Thus the
finite sum is the single original incoming column.

Source: derived here. -/
theorem negativePrefixEntry_sum
    (i : ℤ) (n : ℕ) [HasProduct (weightedFamily K p i)] :
    (∑ k : Fin (n + 1), Pi.π (weightedFamily K p i) k.val ≫
      negativePrefixEntry K ε p i (i + 1) (n + 1) k) =
        Pi.π (weightedFamily K p i) n ≫ weightedMixed K ε p i n := by
  classical
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [negativePrefixEntry, Fin.val_last,
      dif_pos (show n + 1 = n + 1 ∧ i + 1 = i + 1 from ⟨rfl, rfl⟩),
      eqToHom_refl, Category.comp_id]
  · intro k hk hne
    have hv : k.val ≠ n := by
      intro h
      apply hne
      apply Fin.ext
      simpa only [Fin.val_last] using h
    have hcond : ¬ (k.val + 1 = n + 1 ∧ i + 1 = i + 1) := by
      intro h
      apply hv
      omega
    simp only [negativePrefixEntry, dif_neg hcond, CategoryTheory.Limits.comp_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

variable (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  [∀ i : ℤ, HasProduct (weightedFamily K p i)]

/-- **Full triangular row formula of the actual product complex.**

Let $C$ be preadditive, let $K_w$ be cochain complexes and let closed degree-$-1$ maps
$\epsilon_w:K_w\to K_{w+1}$ satisfy $\epsilon_{w+1}\epsilon_w=0$. Put $X_{i,n}=K_{p+n}^{i-2n}$
and $N_p^i=\prod_{n\ge0}X_{i,n}$ with its internal-plus-mixed differential; assume the displayed
products exist. Here $b$ is an internal entry and $a$ an incoming mixed entry. The maps
$\pi_{i,n}$ are the original product projections. Define $b_{i,j,n}$ by the original internal
differential when $j=i+1$, and $a_{i,j;n,k}$ by the original mixed map when $j=i+1$ and $n=k+1$,
and zero otherwise, using the canonical weight-degree identifications. Let $\chi_i$ be the
identity product-term comparison.

The actual row is $\pi_{j,n}d_{N_p}^{i,j}=b_{i,j,n}\pi_{i,n}+\sum_{k<n}a_{i,j;n,k}\pi_{i,k}$,
with no later input columns.

Source: derived here. -/
theorem negativeCyclicPrefixRow (i j : ℤ) (n : ℕ) :
    (weightedProductComplex K ε hc hs p).d i j ≫ Pi.π (weightedFamily K p j) n =
      Pi.π (weightedFamily K p i) n ≫ negativePrefixInternal K p i j n +
        ∑ k : Fin n, Pi.π (weightedFamily K p i) k.val ≫
          negativePrefixEntry K ε p i j n k := by
  by_cases hij : i + 1 = j
  · subst j
    rw [weightedProductComplex_d, bandedDifferential_comp_π]
    cases n with
    | zero =>
        simp [bandedRow, negativePrefixInternal]
    | succ n =>
        rw [negativePrefixEntry_sum]
        simp only [bandedRow, negativePrefixInternal, dif_pos rfl,
          eqToHom_refl, Category.comp_id]
  · have hshape : ¬ (ComplexShape.up ℤ).Rel i j := by
      simpa only [ComplexShape.up_Rel] using hij
    rw [(weightedProductComplex K ε hc hs p).shape i j hshape,
      CategoryTheory.Limits.zero_comp]
    simp [negativePrefixInternal, negativePrefixEntry, hij]

/-- **Identity product chart of the original complex.**

Let $C$ be preadditive, let $K_w$ be cochain complexes and let closed degree-$-1$ maps
$\epsilon_w:K_w\to K_{w+1}$ satisfy $\epsilon_{w+1}\epsilon_w=0$. Put $X_{i,n}=K_{p+n}^{i-2n}$
and $N_p^i=\prod_{n\ge0}X_{i,n}$ with its internal-plus-mixed differential; assume the displayed
products exist. Here $b$ is an internal entry and $a$ an incoming mixed entry. The maps
$\pi_{i,n}$ are the original product projections. Define $b_{i,j,n}$ by the original internal
differential when $j=i+1$, and $a_{i,j;n,k}$ by the original mixed map when $j=i+1$ and $n=k+1$,
and zero otherwise, using the canonical weight-degree identifications. Let $\chi_i$ be the
identity product-term comparison.

The actual term comparison is $\chi_i:N_p^i\cong\prod_{n\ge0}X_{i,n}$, the identity of the
constructed product term.

Source: derived here. -/
def negativeCyclicPrefixChart (i : ℤ) :
    (weightedProductComplex K ε hc hs p).X i ≅ ∏ᶜ weightedFamily K p i :=
  Iso.refl _

/-- **Original row input with the identity product chart.**

Let $C$ be preadditive, let $K_w$ be cochain complexes and let closed degree-$-1$ maps
$\epsilon_w:K_w\to K_{w+1}$ satisfy $\epsilon_{w+1}\epsilon_w=0$. Put $X_{i,n}=K_{p+n}^{i-2n}$
and $N_p^i=\prod_{n\ge0}X_{i,n}$ with its internal-plus-mixed differential; assume the displayed
products exist. Here $b$ is an internal entry and $a$ an incoming mixed entry. The maps
$\pi_{i,n}$ are the original product projections. Define $b_{i,j,n}$ by the original internal
differential when $j=i+1$, and $a_{i,j;n,k}$ by the original mixed map when $j=i+1$ and $n=k+1$,
and zero otherwise, using the canonical weight-degree identifications. Let $\chi_i$ be the
identity product-term comparison.

The term-chart row is
$\pi_{j,n}\chi_jd_{N_p}^{i,j}=(b_{i,j,n}\pi_{i,n}+\sum_{k<n}a_{i,j;n,k}\pi_{i,k})\chi_i$.

Source: derived here. -/
theorem negativeCyclicPrefixRow_chart (i j : ℤ) (n : ℕ) :
    (weightedProductComplex K ε hc hs p).d i j ≫
        (negativeCyclicPrefixChart K ε p hc hs j).hom ≫ Pi.π (weightedFamily K p j) n =
      (negativeCyclicPrefixChart K ε p hc hs i).hom ≫
        (Pi.π (weightedFamily K p i) n ≫ negativePrefixInternal K p i j n +
          ∑ k : Fin n, Pi.π (weightedFamily K p i) k.val ≫
            negativePrefixEntry K ε p i j n k) := by
  simpa only [negativeCyclicPrefixChart, Iso.refl_hom, Category.id_comp] using
    negativeCyclicPrefixRow K ε p hc hs i j n

end CochainComplex.NegativeCyclic
