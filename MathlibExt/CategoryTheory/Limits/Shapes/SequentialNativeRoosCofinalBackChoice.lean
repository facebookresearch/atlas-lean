/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalHomotopyEquivalence

/-!
# Actual finite native cochain homotopies between original cofinal back choices

The already public finite product homotopy between two back schedules
gives a native cochain homotopy between their actual back-maps. Thus every
monotone upper back-choice is an actual native homotopy inverse of the
original cofinal map. Native homology maps are independent of that choice.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **The original native degree-zero reader retains addition of cochain maps.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $A,B$ are inverse sequences and
$\phi,\psi:\mathcal R(A)\to\mathcal R(B)$ are actual maps. Then $R_{\phi+\psi}=R_\phi+R_\psi$.

Source: derived here.
-/
theorem originalRoosReadZero_add {A B : ℕᵒᵖ ⥤ C}
    (φ ψ : originalRoosComplex A ⟶ originalRoosComplex B) :
    originalRoosReadZero (φ + ψ) = originalRoosReadZero φ + originalRoosReadZero ψ := by
  simp only [originalRoosReadZero, HomologicalComplex.add_f_apply,
    Preadditive.comp_add, Preadditive.add_comp]

/-- **The original native degree-one reader retains addition of cochain maps.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,\phi,\psi$ have the preceding data. Then $Q_{\phi+\psi}=Q_\phi+Q_\psi$.

Source: derived here.
-/
theorem originalRoosReadOne_add {A B : ℕᵒᵖ ⥤ C}
    (φ ψ : originalRoosComplex A ⟶ originalRoosComplex B) :
    originalRoosReadOne (φ + ψ) = originalRoosReadOne φ + originalRoosReadOne ψ := by
  simp only [originalRoosReadOne, HomologicalComplex.add_f_apply,
    Preadditive.comp_add, Preadditive.add_comp]

/-- **The actual native null map has the original degree-zero homotopy derivative.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B$ have the preceding data and $H:P(A)\to P(B)$ is actual.
Then $R_{N(H)}=D_A;H$ on the original products.

Source: derived here.
-/
theorem originalRoosReadZero_null {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosReadZero (originalRoosNullMap H) = sequentialDifference A ≫ H := by
  simp only [originalRoosReadZero, originalRoosNullMap_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **The actual native null map has the original degree-one homotopy derivative.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,H$ have the preceding data. Then $Q_{N(H)}=H;D_B$ on the original defect products.

Source: derived here.
-/
theorem originalRoosReadOne_null {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosReadOne (originalRoosNullMap H) = H ≫ sequentialDifference B := by
  simp only [originalRoosReadOne, originalRoosNullMap_one, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **Two actual original native cochain back-maps differ by the native finite null map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $A$ is an inverse sequence and $s,t,u$ are monotone
with $n\le s(t(n)),s(u(n))$. Let $K_{t,u}$ be the public finite original back-choice homotopy.
Then $\beta_{s,u}=\beta_{s,t}+N(K_{t,u})$ as actual native cochain maps.

Source: derived here.
-/
theorem nativeRoosBackChoice_eq_add_null (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (hT : ∀ n, n ≤ s (t n)) (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C) :
    nativeRoosBack s u hs hu hU A = nativeRoosBack s t hs ht hT A +
      originalRoosNullMap (cofinalBackChoiceHomotopy s t u hs ht hu hT hU A) := by
  apply originalRoosRead_faithful
  · simp only [nativeRoosBack_read_zero, originalRoosReadZero_add, originalRoosReadZero_null]
    rw [cofinalBackChoiceHomotopy_left]
    abel
  · simp only [nativeRoosBack_read_one, originalRoosReadOne_add, originalRoosReadOne_null]
    rw [cofinalBackChoiceHomotopy_right]
    abel

/-- **Actual finite native cochain homotopy between arbitrary original upper back-choices.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,u,h_T,h_U$ have the preceding data. The actual native maps
$\beta_{s,u}$ and $\beta_{s,t}$ are homotopic, using their actual finite product datum.

Source: derived here.
-/
def nativeRoosBackChoiceHomotopy (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (hT : ∀ n, n ≤ s (t n)) (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C) :
    Homotopy (nativeRoosBack s u hs hu hU A) (nativeRoosBack s t hs ht hT A) :=
  (Homotopy.ofEq (nativeRoosBackChoice_eq_add_null s t u hs ht hu hT hU A)).trans
    (((Homotopy.refl (nativeRoosBack s t hs ht hT A)).add
      (Homotopy.nullHomotopy'
        (originalRoosHomotopyDatum (cofinalBackChoiceHomotopy s t u hs ht hu hT hU A)))).trans
      (Homotopy.ofEq (add_zero (nativeRoosBack s t hs ht hT A))))

/-- **All actual native cochain homology back-maps are independent of the upper choice.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t,u,h_T,h_U$ have the preceding data and native homology in degree $n$ exists.
Then $H^n(\beta_{s,u})=H^n(\beta_{s,t})$ on the actual chosen cochain homology objects.

Source: derived here.
-/
theorem nativeRoosBackChoice_homology (s t u : ℕ → ℕ)
    (hs : Monotone s) (ht : Monotone t) (hu : Monotone u)
    (hT : ∀ n, n ≤ s (t n)) (hU : ∀ n, n ≤ s (u n)) (A : ℕᵒᵖ ⥤ C) (n : ℤ)
    [(originalRoosComplex A).HasHomology n]
    [(originalRoosComplex (hs.functor.op ⋙ A)).HasHomology n] :
    HomologicalComplex.homologyMap (nativeRoosBack s u hs hu hU A) n =
      HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT A) n :=
  (nativeRoosBackChoiceHomotopy s t u hs ht hu hT hU A).homologyMap_eq n

/-- **Every actual monotone upper choice is a native cochain homotopy inverse.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure, $s$ is monotone and cofinal, $A$ is an inverse
sequence and $t$ is any monotone schedule with $n\le s(t(n))$.
The actual homotopy equivalence has forward map $\rho_s$ and original back-map $\beta_{s,t}$.

Source: derived here.
-/
def nativeRoosCofinalAnyBackHomotopyEquiv (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hc : ∀ n, ∃ k, n ≤ s k) (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    HomotopyEquiv (originalRoosComplex A) (originalRoosComplex (hs.functor.op ⋙ A)) where
  hom := nativeRoosRestriction s hs A
  inv := nativeRoosBack s t hs ht hT A
  homotopyHomInvId :=
    ((nativeRoosBackChoiceHomotopy s (leastCofinalIndex s hc) t hs
      (leastCofinalIndex_monotone s hc) ht (leastCofinalIndex_spec s hc) hT A).compLeft
        (nativeRoosRestriction s hs A)).trans (nativeCofinalSourceReturnHomotopyData s hs hc A)
  homotopyInvHomId :=
    ((nativeRoosBackChoiceHomotopy s (leastCofinalIndex s hc) t hs
      (leastCofinalIndex_monotone s hc) ht (leastCofinalIndex_spec s hc) hT A).compRight
        (nativeRoosRestriction s hs A)).trans (nativeCofinalSelectedReturnHomotopyData s hs hc A)

/-- **Every actual monotone upper back-map of a cofinal schedule is a quasi-isomorphism.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ also has native homology and $A,s,t,h_c,h_T$ have the preceding data.
The actual back-map $\beta_{s,t}$ is the inverse field of the constructed homotopy equivalence.

Source: derived here.
-/
theorem nativeRoosAnyBack_quasiIso [CategoryWithHomology C]
    (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hc : ∀ n, ∃ k, n ≤ s k) (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.QuasiIso (nativeRoosBack s t hs ht hT A) := by
  let e := nativeRoosCofinalAnyBackHomotopyEquiv s t hs ht hc hT A
  change HomologicalComplex.QuasiIso e.inv
  infer_instance

end CategoryTheory.Limits
