/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Extension-field probe classes and blind sites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §2.5, Problem 2.5, pp. 41–42. Vadhan treats
polynomial tests and asks about modular polynomial reduction. The fixed extension-site budget with
repeated minimal-polynomial classes is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ExtensionProbeDegreeBudget
open Finset Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]

/-- **Blind extension probes.** Count the selected algebraic extension points
at which a polynomial with base-field coefficients evaluates to zero. Points remain
separate probes even when they have the same minimal polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §2.5, Problem 2.5, pp. 41–42. Vadhan tests
polynomial identities by evaluation. Here the queried points can lie in an extension of the
coefficient field. -/
noncomputable def blind (S : Finset L) (f : K[X]) := S.filter fun x ↦ aeval x f=0

/-- **Sharp undetectable site count under a degree budget.** Group finitely many
algebraic probes in a field extension by their base-field minimal polynomials. Each class
costs its polynomial degree and earns the number of selected sites in that class. For
nonzero base-field messages of degree at most $d$, the greatest possible number of zero
reports equals the largest profit among class subsets of total cost at most $d$. A monic
message attains it. In fact the product for any selected class subset vanishes on exactly
its classes and has exactly their total degree. Empty probe and class sets are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, polynomial identity testing, pp. 13–14; §2.5, Problem 2.5, pp. 41–42. Vadhan uses field
evaluation and asks about polynomial tests modulo a random modulus. The fixed extension-probe
class budget and extremal witness are proved here. -/
theorem optimum [DecidableEq K] (S : Finset L) (algebraic : ∀ x ∈ S, IsIntegral K x) (d : ℕ) :
    let H := S.image (minpoly K); let cost := fun T : Finset K[X] ↦ ∑ g ∈ T,g.natDegree
    let sites := fun T : Finset K[X] ↦ S.filter (fun x ↦ minpoly K x ∈ T)
    let menu := H.powerset.filter (fun T ↦ cost T≤d); let M := menu.sup (fun T ↦ (sites T).card)
    (∀ T ⊆ H,let f := ∏ g ∈ T,g; f.Monic ∧ f.natDegree=cost T ∧ blind S f=sites T) ∧
      (∀ f : K[X],f≠0 → f.natDegree≤d → (blind S f).card≤M) ∧
      ∃ f : K[X],f.Monic ∧ f.natDegree≤d ∧ (blind S f).card=M := by
  classical
  intro H cost sites menu M
  have prop g (hg : g ∈ H) : g.Monic ∧ Irreducible g := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact ⟨minpoly.monic (algebraic _ hx),minpoly.irreducible (algebraic _ hx)⟩
  have identical g h (hg : g ∈ H) (hh : h ∈ H) (div : g ∣ h) : g=h :=
    eq_of_monic_of_associated (prop _ hg).1 (prop _ hh).1
      ((prop _ hg).2.associated_of_dvd (prop _ hh).2 div)
  have attain (T : Finset K[X]) (sub : T ⊆ H) :
      (∏ g ∈ T,g).Monic ∧ (∏ g ∈ T,g).natDegree=cost T ∧ blind S (∏ g ∈ T,g)=sites T := by
    refine ⟨monic_prod_of_monic _ _ (fun g hg ↦ (prop _ (sub hg)).1),
      natDegree_prod_of_monic _ _ (fun g hg ↦ (prop _ (sub hg)).1),?_⟩
    ext x; simp only [blind,sites,mem_filter]; constructor
    · rintro ⟨hx,z⟩; have px := prop _ (mem_image_of_mem (minpoly K) hx)
      have div := minpoly.dvd K x z
      obtain ⟨g,hg,dd⟩ := px.2.prime.exists_mem_finset_dvd div
      exact ⟨hx,(identical _ _ (mem_image_of_mem _ hx) (sub hg) dd).symm ▸ hg⟩
    · rintro ⟨hx,inT⟩; exact ⟨hx,minpoly.dvd_iff.mp (dvd_prod_of_mem id inT)⟩
  have bound (f : K[X]) (nz : f≠0) (deg : f.natDegree≤d) : (blind S f).card≤M := by
    let T := H.filter (fun g ↦ g ∣ f); have sub : T ⊆ H := filter_subset ..
    have joint : (∏ g ∈ T,g) ∣ f := prod_dvd_of_coprime (s := id) (by
      intro g hg h hh ne; exact (prop _ (sub hg)).2.coprime_iff_not_dvd.mpr
        (fun he ↦ ne (identical _ _ (sub hg) (sub hh) he))) (fun g hg ↦ (mem_filter.mp hg).2)
    have limit := (natDegree_le_of_dvd joint nz).trans deg; rw [(attain _ sub).2.1] at limit
    have equal : blind S f=sites T := by
      ext x; simp only [blind,sites,T,H,mem_filter]; constructor
      · rintro ⟨hx,z⟩; exact ⟨hx,mem_image_of_mem _ hx,minpoly.dvd K x z⟩
      · rintro ⟨hx,_,dd⟩; exact ⟨hx,minpoly.dvd_iff.mp dd⟩
    rw [equal]; exact Finset.le_sup (f := fun T ↦ (sites T).card)
      (mem_filter.mpr ⟨mem_powerset.mpr sub,limit⟩)
  have non : menu.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [cost]⟩⟩
  obtain ⟨T,hT,great⟩ := exists_max_image menu (fun T ↦ (sites T).card) non
  have entry := mem_filter.mp hT; have wit := attain T (mem_powerset.mp entry.1)
  refine ⟨attain,bound,∏ g ∈ T,g,wit.1,wit.2.1.trans_le entry.2,?_⟩; rw [wit.2.2]
  exact le_antisymm (Finset.le_sup (f := fun T ↦ (sites T).card) hT) (Finset.sup_le great)

end MathlibExt.Combinatorics.ExtensionProbeDegreeBudget
