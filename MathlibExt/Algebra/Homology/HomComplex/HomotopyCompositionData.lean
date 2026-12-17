/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.FunctorCoefficientNaturality

/-!
# Native chain-homotopy composition data on Hom complexes

The native differential convention is
\(\delta(xy)=x\delta(y)+(-1)^{\deg y}\delta(x)y\).
For an actual homotopy, its minus-one cochain has differential \(f-g\).
Postcomposition therefore supplies unsigned Hom-complex homotopy terms.
Precomposition supplies the displayed degree-dependent differential identity;
its signed homotopy terms use the same native sign. All formulas retain actual
cochain compositions and maps, without an assumed homotopy or vanishing output.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
    {D : Type uD} [Category.{vD} D] [Preadditive D]
    {K K' L L' : CochainComplex C ℤ} {n m n' : ℤ}

namespace Cochain

/-- **Actual postcomposition homotopy terms have no degree sign.**

For \(h:f\simeq g\), \(f,g:L\to L'\), use \(x h\) in degree \(m\) with
\(n+(-1)=m\). The native composition differential convention fixes this choice.

Source: derived here.
-/
def postHomotopyTerm {f g : L ⟶ L'} (h : Homotopy f g)
    (x : Cochain K L n) (m : ℤ) (hnm : n + (-1) = m) : Cochain K L' m :=
  x.comp (Cochain.ofHomotopy h) hnm

/-- **Actual precomposition terms retain their original order.**

For \(h:f\simeq g\), \(f,g:K'\to K\), use \(h x\) in degree \(m\) with
\((-1)+n=m\). Its differential identity records the native \(n\)-sign explicitly.

Source: derived here.
-/
def preHomotopyTerm {f g : K' ⟶ K} (h : Homotopy f g)
    (x : Cochain K L n) (m : ℤ) (hnm : (-1) + n = m) : Cochain K' L m :=
  (Cochain.ofHomotopy h).comp x hnm

/-- **The signed precomposition term is determined by the native convention.**

The actual degree-\(n\) term is \((-1)^n h x\), with no change of composition
order or shift convention.

Source: derived here.
-/
def signedPreHomotopyTerm {f g : K' ⟶ K} (h : Homotopy f g)
    (x : Cochain K L n) (m : ℤ) (hnm : (-1) + n = m) : Cochain K' L m :=
  n.negOnePow • preHomotopyTerm h x m hnm

/-- **Actual postcomposition terms satisfy the Hom-complex homotopy identity.**

For \(m+1=n\), \(n+1=n'\), the two actual terms give
\(\delta(xh)+(\delta x)h=x f-x g\). No cocycle condition on \(x\) is used.

Source: derived here.
-/
theorem postHomotopyTerm_differential {f g : L ⟶ L'} (h : Homotopy f g)
    (x : Cochain K L n) (hmn : m + 1 = n) (hnn' : n + 1 = n') :
    δ m n (postHomotopyTerm h x m (by omega)) +
        postHomotopyTerm h (δ n n' x) n (by omega) =
      x.comp (Cochain.ofHom f) (add_zero n) -
        x.comp (Cochain.ofHom g) (add_zero n) := by
  have hd := δ_comp x (Cochain.ofHomotopy h) (by omega : n + (-1) = m)
    n' 0 n hmn hnn' (by omega)
  have hs : (-1 : ℤ).negOnePow = (-1 : ℤˣ) := by decide
  change δ m n (x.comp (Cochain.ofHomotopy h) (by omega)) +
      (δ n n' x).comp (Cochain.ofHomotopy h) (by omega) = _
  rw [hd, hs, Units.neg_smul, one_smul, δ_ofHomotopy, Cochain.comp_sub]
  abel

/-- **Actual precomposition terms satisfy the native signed differential identity.**

For \(m+1=n\), \(n+1=n'\), the original terms satisfy
\(\delta(hx)-h(\delta x)=(-1)^n(fx-gx)\). The sign belongs to the second
cochain degree in the native composition formula.

Source: derived here.
-/
theorem preHomotopyTerm_differential {f g : K' ⟶ K} (h : Homotopy f g)
    (x : Cochain K L n) (hmn : m + 1 = n) (hnn' : n + 1 = n') :
    δ m n (preHomotopyTerm h x m (by omega)) -
        preHomotopyTerm h (δ n n' x) n (by omega) =
      n.negOnePow •
        ((Cochain.ofHom f).comp x (zero_add n) -
          (Cochain.ofHom g).comp x (zero_add n)) := by
  have hd := δ_comp (Cochain.ofHomotopy h) x (by omega : (-1) + n = m)
    0 n' n hmn (by omega) hnn'
  change δ m n ((Cochain.ofHomotopy h).comp x (by omega)) -
      (Cochain.ofHomotopy h).comp (δ n n' x) (by omega) = _
  rw [hd, δ_ofHomotopy, Cochain.sub_comp, smul_sub]
  abel

/-- **Additive functors retain the actual postcomposition homotopy terms.**

Mapping both the cochain and actual native homotopy gives the same target term.

Source: derived here.
-/
theorem map_postHomotopyTerm (Φ : C ⥤ D) [Φ.Additive]
    {f g : L ⟶ L'} (h : Homotopy f g) (x : Cochain K L n)
    (m : ℤ) (hnm : n + (-1) = m) :
    (postHomotopyTerm h x m hnm).map Φ =
      postHomotopyTerm (Φ.mapHomotopy h) (x.map Φ) m hnm := by
  unfold postHomotopyTerm
  rw [Cochain.map_comp, Cochain.map_ofHomotopy]

/-- **Additive functors retain the actual precomposition homotopy terms.**

The mapped term has the same left-then-right order and original degrees.

Source: derived here.
-/
theorem map_preHomotopyTerm (Φ : C ⥤ D) [Φ.Additive]
    {f g : K' ⟶ K} (h : Homotopy f g) (x : Cochain K L n)
    (m : ℤ) (hnm : (-1) + n = m) :
    (preHomotopyTerm h x m hnm).map Φ =
      preHomotopyTerm (Φ.mapHomotopy h) (x.map Φ) m hnm := by
  unfold preHomotopyTerm
  rw [Cochain.map_comp, Cochain.map_ofHomotopy]

end Cochain

end CochainComplex.HomComplex

