/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PrefixTower
public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnSplitExact
meta import Lean.Elab.Tactic.Omega

/-!
# Original initial-weight readers of nonempty negative-cyclic prefixes

Every nonempty original finite prefix retains column zero. Its native
finite-product projection therefore maps to the original complex $K_p$.
Precomposing with the original epic completed-prefix projection proves
the differential square and retains the original initial-weight map.

No isomorphism of a finite prefix or its homology is supplied as data.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "T" => negativePrefixFunctor K ε p hc hs
local notation "c" => negativePrefixCone K ε p hc hs
local notation "N" => weightedProductComplex K ε hc hs p

/-- **Original initial-weight component of a nonempty finite prefix.**

For original mixed cochains over an Abelian category with countable
products and $0<N$, the actual term reader
$h_N^i:P_N^i\to K_p^i$ is its original column-zero product projection,
followed by the original weight-degree identification.

Source: derived here. -/
def negativePrefixHeadComponent (n : ℕ) (hn : 0 < n) (i : ℤ) :
    (T.obj (op n)).X i ⟶ (K p).X i :=
  Pi.π (fun j : Fin n => weightedFamily K p i j.val) ⟨0, hn⟩ ≫
    (weightedHeadCoordinateIso K p i).hom

/-- **Original completed projection factors through each nonempty prefix head.**

For the original completed-prefix projection $p_N:N_p\to P_N$ and
$0<N$, the actual term equation is $h_N^ip_N^i=\pi_p^i$,
where $\pi_p:N_p\to K_p$ is the original initial-weight projection.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem negativePrefixHeadComponent_projection (n : ℕ) (hn : 0 < n) (i : ℤ) :
    (c.π.app (op n)).f i ≫ negativePrefixHeadComponent K ε p hc hs n hn i =
      (weightedProjection K ε hc hs p).f i := by
  change Pi.finitePrefixProjection n (weightedFamily K p i) ≫
      (Pi.π (fun j : Fin n => weightedFamily K p i j.val) ⟨0, hn⟩ ≫
        (weightedHeadCoordinateIso K p i).hom) = weightedFirstProjection K p i
  rw [← Category.assoc, Pi.finitePrefixProjection, Pi.map'_comp_π]
  simp only [Category.id_comp, weightedHeadProjection_eq]

/-- **Actual original head cochain map of a nonempty prefix.**

For $0<N$, the original column-zero components give an actual cochain
map $h_N:P_N\to K_p$. Its differential square follows by precomposing
the original epic prefix map and using the original initial projection.

Source: derived here. -/
def negativePrefixHeadReader (n : ℕ) (hn : 0 < n) : T.obj (op n) ⟶ K p :=
  CochainComplex.ofHom (negativePrefixHeadComponent K ε p hc hs n hn)
    (fun i => by
      let f := c.π.app (op n)
      have hE : Epi (f.f i) := by
        dsimp [f]
        infer_instance
      letI := hE
      apply (cancel_epi (f.f i)).1
      rw [← Category.assoc, negativePrefixHeadComponent_projection,
        ← Category.assoc, f.comm i (i + 1), Category.assoc,
        negativePrefixHeadComponent_projection]
      exact (weightedProjection K ε hc hs p).comm i (i + 1))

/-- **Original initial-weight map retained by the nonempty prefix reader.**

For the actual original maps $p_N:N_p\to P_N$ and $h_N:P_N\to K_p$,
$0<N$ gives the literal cochain equality $h_Np_N=\pi_p$.
The equality holds before any cohomology or limit comparison.

Source: derived here. -/
@[reassoc]
theorem negativePrefixHeadReader_projection (n : ℕ) (hn : 0 < n) :
    c.π.app (op n) ≫ negativePrefixHeadReader K ε p hc hs n hn =
      weightedProjection K ε hc hs p := by
  apply HomologicalComplex.hom_ext
  intro i
  exact negativePrefixHeadComponent_projection K ε p hc hs n hn i

/-- **Original initial cohomology reader of every nonempty prefix.**

For the original completed-prefix and head maps with $0<N$,
$H^i(h_N)H^i(p_N)=H^i(\pi_p)$ in every integer cochain degree.
All maps remain the original finite-product coordinate maps.

Source: derived here. -/
@[reassoc]
theorem negativePrefixHeadReader_homology (n : ℕ) (hn : 0 < n) (i : ℤ) :
    HomologicalComplex.homologyMap (c.π.app (op n)) i ≫
        HomologicalComplex.homologyMap (negativePrefixHeadReader K ε p hc hs n hn) i =
      HomologicalComplex.homologyMap (weightedProjection K ε hc hs p) i := by
  rw [← HomologicalComplex.homologyMap_comp, negativePrefixHeadReader_projection]

end CochainComplex.NegativeCyclic
