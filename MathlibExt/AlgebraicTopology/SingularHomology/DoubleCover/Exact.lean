/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DoubleCover.Coordinates
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences

/-!
# The two exact singular chain sequences of a double cover

The sign quotient identifies the two lifts with opposite signs. It is obtained here as
the cokernel of $1+\tau$ on the ordinary singular chain complex. The difference $1-\tau$
identifies it with the kernel of projection, without a hypothesis on $2$.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.H, Example 3H.3, printed pp. 329–330.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u

namespace DoubleCover.Exchange

variable {E X : TopCat.{u}} {p : E ⟶ X} (c : DoubleCover.Exchange p)
variable {R : Type*} [Ring R] (V : ModuleCat.{u} R)

abbrev signed (p : E ⟶ X) := kernel (projectChains V p)
abbrev inclusion (p : E ⟶ X) := kernel.ι (projectChains V p)

include c in
/-- **Projection sequence for the double cover.** The ordinary singular chain projection
from the cover onto its base is surjective in each degree. Its kernel is the subcomplex
of anti-invariant chains: its inclusion, followed by the projection, gives a short exact
sequence of chain complexes. In integral sign coefficients this places the signed chains
before the chains of the cover and the ordinary base chains after them.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for integer coefficients.
The same exact sequence for module coefficients is derived here. -/
theorem projection_shortExact : (ShortComplex.kernelSequence (projectChains V p)).ShortExact := by
  have : Epi (projectChains V p) := epi_of_epi_f _ fun n =>
    (ModuleCat.epi_iff_surjective _).mpr (c.project_surj V n)
  exact ShortComplex.kernelSequence_shortExact _

include c in
private lemma incl_inj (n : ℕ) : Function.Injective ((inclusion V p).f n) :=
  (ModuleCat.mono_iff_injective _).mp
    (((shortExact_iff_degreewise_shortExact _).mp (c.projection_shortExact V) n).mono_f)

private lemma incl_pr (n : ℕ) (z : (signed V p).X n) :
    (projectChains V p).f n ((inclusion V p).f n z) = 0 :=
  ConcreteCategory.congr_hom (congr_hom (kernel.condition (projectChains V p)) n) z

private lemma swap_proj : c.swapChains V ≫ projectChains V p = projectChains V p := by
  apply HomologicalComplex.Hom.ext; funext n; apply SSet.chainComplex_hom_ext; intro t
  change _ ≫ ((c.swapChains V).f n ≫ (projectChains V p).f n) = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
    SSet.ι_chainComplexMap_f]; exact congrArg _ (c.project_mate t)

/-- **Taking the signed difference of the two sheets.** For the deck exchange $\tau$ of
a double cover, $z-\tau z$ projects to zero. The difference therefore defines a chain map
from ordinary upstairs chains into the anti-invariant subcomplex.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the integral difference map.
The coefficient-module version is derived here. -/
def difference : chains V E ⟶ signed V p :=
  kernel.lift _ (𝟙 _ - c.swapChains V) (by rw [Preadditive.sub_comp, Category.id_comp,
    swap_proj, sub_self])

lemma difference_apply (n : ℕ) (z : (chains V E).X n) :
    (inclusion V p).f n ((c.difference V).f n z) = z - (c.swapChains V).f n z :=
  ConcreteCategory.congr_hom (congr_hom (kernel.lift_ι _ _ _) n) z

private lemma diff_zero (n : ℕ) (z : (chains V E).X n) :
    (c.difference V).f n z = 0 ↔ (c.swapChains V).f n z = z := by
  rw [← (c.incl_inj V n).eq_iff, difference_apply, map_zero, sub_eq_zero, eq_comm]

private lemma lift_diff : c.invariantLift V ≫ c.difference V = 0 := by
  apply HomologicalComplex.Hom.ext; funext n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (c.diff_zero V n _).mpr
    (((c.invariants V n).2 _).mp ⟨x, rfl⟩))

def differenceSequence := ShortComplex.mk (c.invariantLift V) (c.difference V) (c.lift_diff V)

private lemma diff_surj (n : ℕ) : Function.Surjective ((c.difference V).f n) := by
  intro z
  let y := (inclusion V p).f n z
  let e := c.paired V n
  let x := e.symm ((e y).1, 0)
  refine ⟨x, c.incl_inj V n (e.injective ?_)⟩
  rw [c.difference_apply, map_sub, c.paired_swap]
  change e x - (e x).swap = e y
  have hx : e x = ((e y).1, 0) := e.apply_symm_apply _
  have hv := (c.paired_project V n y).symm.trans (incl_pr V n z)
  rw [hx]; apply Prod.ext
  · exact sub_zero _
  · change 0 - (e y).1 = (e y).2
    rw [zero_sub]; exact (eq_neg_of_add_eq_zero_right hv).symm

/-- **Difference sequence for the double cover.** The sum-of-lifts inclusion of ordinary
base chains into upstairs chains, followed by the difference map to anti-invariant chains,
is short exact as a sequence of complexes. In particular every anti-invariant chain is an
actual difference $z-\tau z$, not just a rational multiple of such a difference.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330. The proof for modules over
an arbitrary ring extends the integral case in the source. -/
theorem difference_shortExact : (c.differenceSequence V).ShortExact := by
  apply shortExact_of_degreewise_shortExact; intro n
  apply ModuleCat.shortComplex_shortExact
  · intro z; exact (c.diff_zero V n z).trans ((c.invariants V n).2 z).symm
  · exact (c.invariants V n).1
  · exact c.diff_surj V n

/-- **Signed relations on integral lifts.** Impose on upstairs chains the relations
$z+\tau z=0$, so that reversing the sheet negates a coefficient. The resulting quotient
complex is canonically isomorphic to the anti-invariant subcomplex. The isomorphism sends
the class of $z$ to the difference $z-\tau z$; it works without inverting two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed pp. 329–330, for the sign relations
and the resulting integral chain identification. The module extension is derived here. -/
def signQuotientIso : cokernel (𝟙 (chains V E) + c.swapChains V) ≅ signed V p := by
  have : Epi (projectChains V p) := (c.projection_shortExact V).epi_g
  have hn : 𝟙 (chains V E) + c.swapChains V = projectChains V p ≫ c.invariantLift V := by
    apply HomologicalComplex.Hom.ext; funext n
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (c.norm_formula V n z).symm)
  exact cokernelIsoOfEq hn ≪≫ cokernelEpiComp _ _ ≪≫
    (cokernelIsCokernel (c.invariantLift V)).coconePointUniqueUpToIso
      (c.difference_shortExact V).gIsCokernel

lemma signQuotientIso_π : cokernel.π (𝟙 (chains V E) + c.swapChains V) ≫
    (c.signQuotientIso V).hom = c.difference V := by
  unfold signQuotientIso
  simp only [Iso.trans_hom, π_comp_cokernelIsoOfEq_hom_assoc]
  have : Epi (projectChains V p) := (c.projection_shortExact V).epi_g
  change cokernel.π _ ≫ cokernel.desc _ (cokernel.π (c.invariantLift V)) _ ≫ _ = _
  rw [cokernel.π_desc_assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (c.invariantLift V))
    (c.difference_shortExact V).gIsCokernel WalkingParallelPair.one

lemma difference_swap (n : ℕ) (z : (chains V E).X n) :
    (c.difference V).f n ((c.swapChains V).f n z) = -(c.difference V).f n z := by
  apply c.incl_inj V n
  rw [difference_apply, map_neg, difference_apply, neg_sub]
  congr 1; apply (c.paired V n).injective; rw [paired_swap, paired_swap, Prod.swap_swap]

lemma difference_zero_iff_norm (n : ℕ) (z : (chains V E).X n) :
    (c.difference V).f n z = 0 ↔ ∃ y : (chains V E).X n, y + (c.swapChains V).f n y = z := by
  rw [diff_zero, ← (c.invariants V n).2 z]
  constructor
  · rintro ⟨b, rfl⟩; obtain ⟨y, rfl⟩ := c.project_surj V n b
    exact ⟨y, (c.norm_formula V n y).symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨_, c.norm_formula V n y⟩

lemma difference_surjective (n : ℕ) : Function.Surjective ((c.difference V).f n) := c.diff_surj V n

private lemma pair_signed (n : ℕ) (z : (signed V p).X n) :
    let a := c.paired V n ((inclusion V p).f n z)
    a.2 = -a.1 := eq_neg_of_add_eq_zero_right
      ((c.paired_project V n _).symm.trans (incl_pr V n z))

/-- **Coordinates in the anti-invariant chain group.** Choose one lift of each base simplex
in a fixed degree. Reading the coefficients there identifies the anti-invariant group with
one copy of the ordinary base chain group. On the other lifts the coefficients are the
negatives of the chosen coefficients. This identification is degreewise, not a claim that
the twisted and ordinary complexes have the same boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 329, for the integral basis of
differences of paired lifts. The general coefficient form is derived here. -/
def signedCoordinate (n : ℕ) : (signed V p).X n ≃ₗ[R] (chains V X).X n :=
  let e := c.paired V n
  let f := (LinearMap.fst R _ _).comp (e.toLinearMap.comp ((inclusion V p).f n).hom)
  LinearEquiv.ofBijective f ⟨by
    intro x y h
    apply c.incl_inj V n; apply e.injective; refine Prod.ext h ?_
    exact (c.pair_signed V n x).trans ((congrArg Neg.neg h).trans (c.pair_signed V n y).symm), by
    intro a
    let z := e.symm (a, 0)
    refine ⟨(c.difference V).f n z, ?_⟩
    change (e ((inclusion V p).f n ((c.difference V).f n z))).1 = a
    rw [difference_apply, map_sub, c.paired_swap, e.apply_symm_apply]; exact sub_zero _⟩

lemma signedCoordinate_difference (n : ℕ) (z : (chains V E).X n) :
    c.signedCoordinate V n ((c.difference V).f n z) = (c.paired V n z).1 - (c.paired V n z).2 := by
  change (c.paired V n ((inclusion V p).f n ((c.difference V).f n z))).1 = _
  rw [difference_apply, map_sub, paired_swap]; rfl

/-- **Homology sequence of the sign cover.** For a double cover $E\to X$, projecting chains
and taking the boundary in the anti-invariant subcomplex gives an exact fragment from
$H_{n+1}(E)$ to $H_{n+1}(X)$ to $H_n(C^-)$ to $H_n(E)$ to $H_n(X)$.
The outside maps are induced by the covering projection and the inclusion is the actual
inclusion of signed cycles. No orientability or division by two is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.3, printed p. 330, for the integral sign system.
The corresponding fragment with general module coefficients is derived here. -/
theorem homology_sequence (n : ℕ) :
    let h := c.projection_shortExact V
    let δ := h.δ (n + 1) n rfl
    Function.Exact (homologyMap (projectChains V p) (n + 1)) δ ∧
    Function.Exact δ (homologyMap (inclusion V p) n) ∧
    Function.Exact (homologyMap (inclusion V p) n) (homologyMap (projectChains V p) n) := by
  intro h δ
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₃ ..),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₁ ..),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.homology_exact₂ n)⟩

end DoubleCover.Exchange
