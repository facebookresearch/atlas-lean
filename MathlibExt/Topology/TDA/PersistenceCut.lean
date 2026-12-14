/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Cut subspaces of a persistence module

A cut of a linear order is specified by its lower set; its complement is the upper side.
For each fibre, the incoming images are nested, as are the outgoing kernels. A cut gives two
subspaces from each of these filtrations. The structure maps carry the image subspaces onto
their counterparts, and take the kernel subspaces to their counterparts by preimage.

We impose the descending chain condition only on the family where a minimum is needed, using
well-foundedness under strict subspace inclusion. In particular these results apply to modules
with finite-dimensional fibres. No countability assumption enters the cut constructions.

## References

* J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
  [arXiv:1605.09726v4](https://arxiv.org/pdf/1605.09726v4), §3, equation (4), p. 6; Lemma 3.1, p. 7;
  the sentence before equation (5), pp. 7–8;
  Corollary 3.5, p. 10. The source treats coordinate cuts and rectangle transport for bimodules;
  the local chain-condition versions over an arbitrary linear order are derived here.
-/

public section

open CategoryTheory Set

noncomputable section

namespace MathlibExt.Topology.TDA
namespace PersistenceCut

universe u

variable {T : Type*} [LinearOrder T] {k : Type u} [Field k] (V : T ⥤ ModuleCat.{u} k)

private abbrev ρ {s t : T} (h : s ≤ t) := (V.map (homOfLE h)).hom

private lemma comp_ρ {r s t : T} (hrs : r ≤ s) (hst : s ≤ t) :
    (ρ V hst).comp (ρ V hrs) = ρ V (hrs.trans hst) := by
  change (V.map (homOfLE hrs) ≫ V.map (homOfLE hst)).hom = _
  rw [← V.map_comp]
  rfl

private lemma lower_lt_upper (c : LowerSet T) {s t : T} (hs : s ∈ c) (ht : t ∉ c) : s < t :=
  lt_of_not_ge fun h ↦ ht (c.lower h hs)

private lemma range_mono (t : T) : Monotone (fun s : Iic t ↦ LinearMap.range (ρ V s.2)) := by
  intro a b hab
  change (ρ V a.2).range ≤ (ρ V b.2).range
  rw [← comp_ρ V (show a.val ≤ b.val from hab) b.2]
  exact LinearMap.range_comp_le_range ..

private lemma ker_mono (t : T) : Monotone (fun r : Ici t ↦ LinearMap.ker (ρ V r.2)) := by
  intro a b hab
  change (ρ V a.2).ker ≤ (ρ V b.2).ker
  rw [← comp_ρ V a.2 (show a.val ≤ b.val from hab)]
  exact LinearMap.ker_le_ker_comp ..

private lemma exists_iInf_eq {I L : Type*} [LinearOrder I] [Nonempty I] [CompleteLattice L]
    (f : I → L) (hm : Monotone f) (h : (range f).IsWF) : ∃ i, (⨅ j, f j) = f i := by
  obtain ⟨m, ⟨⟨i, rfl⟩, hmin⟩⟩ := h.exists_minimal (range_nonempty f)
  refine ⟨i, le_antisymm (iInf_le _ _) (le_iInf fun j ↦ ?_)⟩
  rcases le_total i j with hij | hji
  · exact hm hij
  · exact hmin (mem_range_self j) (hm hji)

variable (c : LowerSet T)

/-- **Upper cut image.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^+$, $\operatorname{Im}^+_{ct}$ is the intersection in $V_t$ of the images of
the maps $V_s\to V_t$ with $s\in c^+$ and $s\le t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the upper cut image along a real coordinate line of a bimodule. The same
formula is used here for a cut of an arbitrary linear order. -/
@[expose] def imagePlus (t : {t : T // t ∉ c}) : Submodule k (V.obj t.val) :=
  ⨅ s : {s : T // s ∉ c ∧ s ≤ t.val}, LinearMap.range (V.map (homOfLE s.2.2)).hom

/-- **Upper cut kernel.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^-$, $\operatorname{Ker}^+_{ct}$ is the intersection in $V_t$ of the kernels
of the maps $V_t\to V_r$ with $r\in c^+$. If $c^+$ is empty this is all of $V_t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the upper cut kernel along a real coordinate line of a bimodule. The same
formula is used here for a cut of an arbitrary linear order. -/
@[expose] def kernelPlus (t : c) : Submodule k (V.obj t.val) :=
  ⨅ r : {r : T // r ∉ c}, LinearMap.ker (V.map (homOfLE (le_of_not_ge
    (fun h ↦ r.2 (c.lower h t.2))))).hom

/-- **Lower cut image.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^+$, $\operatorname{Im}^-_{ct}$ is the sum in $V_t$ of the images of the maps
$V_s\to V_t$ with $s\in c^-$. It is zero if $c^-$ is empty.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the lower cut image along a real coordinate line of a bimodule. The same
formula is used here for a cut of an arbitrary linear order. -/
@[expose] def imageMinus (t : {t : T // t ∉ c}) : Submodule k (V.obj t.val) :=
  ⨆ s : c, LinearMap.range (V.map (homOfLE (le_of_not_ge (fun h ↦ t.2 (c.lower h s.2))))).hom

/-- **Lower cut kernel.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^-$, $\operatorname{Ker}^-_{ct}$ is the sum in $V_t$ of the kernels of the
maps $V_t\to V_r$ with $r\in c^-$ and $t\le r$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the lower cut kernel along a real coordinate line of a bimodule. The same
formula is used here for a cut of an arbitrary linear order. -/
@[expose] def kernelMinus (t : c) : Submodule k (V.obj t.val) :=
  ⨆ r : {r : T // r ∈ c ∧ t.val ≤ r}, LinearMap.ker (V.map (homOfLE r.2.2)).hom

/-- **Attainment of the upper cut image.** Let $V$ be a persistence module over a linearly
ordered set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement
$c^+$, either possibly empty) and let $t\in c^+$. If the images of the maps $V_r\to V_t$,
$r\le t$, have no infinite strictly descending chain, then the intersection of the images of
the maps $V_r\to V_t$ over $r\in c^+$ with $r\le t$ is the image of $V_s\to V_t$ for some
$s\in c^+$ with $s\le t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Lemma 3.1, p. 7](https://arxiv.org/pdf/1605.09726v4#page=7),
for realization of the upper coordinate image of a pointwise finite-dimensional
bimodule. The result for a general linear order with the chain condition only on the
incoming images in the chosen fibre is derived here. -/
theorem exists_imagePlus_eq_range (t : {t : T // t ∉ c})
    (hw : (range fun s : Iic t.val ↦ LinearMap.range (V.map (homOfLE s.2)).hom).IsWF) :
    ∃ (s : T) (_ : s ∉ c) (hst : s ≤ t.val),
      imagePlus V c t = LinearMap.range (V.map (homOfLE hst)).hom := by
  let I := {s : T // s ∉ c ∧ s ≤ t.val}
  have : Nonempty I := ⟨⟨t.val, t.2, le_rfl⟩⟩
  let f (s : I) := LinearMap.range (ρ V s.2.2)
  obtain ⟨s, hs⟩ := exists_iInf_eq f (fun a b hab ↦ range_mono V t.val (a := ⟨a.val, a.2.2⟩)
    (b := ⟨b.val, b.2.2⟩) hab) (hw.mono (by rintro _ ⟨s, rfl⟩; exact ⟨⟨s.val, s.2.2⟩, rfl⟩))
  exact ⟨s.val, s.2.1, s.2.2, hs⟩

/-- **Attainment of the upper cut kernel.** Let $V$ be a persistence module over a linearly
ordered set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement
$c^+$) with $c^+$ nonempty, and let $t\in c^-$. If the kernels of the maps $V_t\to V_r$,
$t\le r$, have no infinite strictly descending chain, then the intersection of the kernels of
the maps $V_t\to V_r$ over $r\in c^+$ is the kernel of $V_t\to V_r$ for some $r\in c^+$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Lemma 3.1, p. 7](https://arxiv.org/pdf/1605.09726v4#page=7),
for realization of the upper coordinate kernel of a pointwise finite-dimensional
bimodule. The result for a general linear order with the chain condition only on the
outgoing kernels in the chosen fibre is derived here. -/
theorem exists_kernelPlus_eq_ker (t : c) (hn : ((c : Set T)ᶜ).Nonempty)
    (hw : (range fun r : Ici t.val ↦ LinearMap.ker (V.map (homOfLE r.2)).hom).IsWF) :
    ∃ (r : T) (_ : r ∉ c) (htr : t.val ≤ r),
      kernelPlus V c t = LinearMap.ker (V.map (homOfLE htr)).hom := by
  have : Nonempty {r : T // r ∉ c} := hn.to_subtype
  let f (r : {r : T // r ∉ c}) := LinearMap.ker (ρ V (lower_lt_upper c t.2 r.2).le)
  obtain ⟨r, hr⟩ := exists_iInf_eq f (fun a b hab ↦ ker_mono V t.val
    (a := ⟨a.val, (lower_lt_upper c t.2 a.2).le⟩) (b := ⟨b.val, (lower_lt_upper c t.2 b.2).le⟩) hab)
    (hw.mono (by rintro _ ⟨r, rfl⟩; exact ⟨⟨r.val, (lower_lt_upper c t.2 r.2).le⟩, rfl⟩))
  exact ⟨r.val, r.2, (lower_lt_upper c t.2 r.2).le, hr⟩

/-- **Nested cut images.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^+$, the sum of the images in $V_t$ of the maps $V_s\to V_t$ with $s\in c^-$
is contained in the intersection of the images of the maps $V_s\to V_t$ with $s\in c^+$ and
$s\le t$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the two coordinate image filtrations. The sentence before
[equation (5), pp. 7–8](https://arxiv.org/pdf/1605.09726v4#page=8) gives their inclusion
on a coordinate line. The inclusion over an arbitrary linear order is derived here. -/
theorem imageMinus_le_imagePlus (t : {t : T // t ∉ c}) : imageMinus V c t ≤ imagePlus V c t := by
  refine iSup_le fun s ↦ le_iInf fun r ↦ ?_
  exact range_mono V t.val (a := ⟨s.val, (lower_lt_upper c s.2 t.2).le⟩)
    (b := ⟨r.val, r.2.2⟩) (lower_lt_upper c s.2 r.2.1).le

/-- **Nested cut kernels.** For a persistence module $V$ over a linearly ordered set, a cut
$c=(c^-,c^+)$ (a lower set $c^-$ of the index set and its complement $c^+$, either possibly
empty) and $t\in c^-$, the sum of the kernels of the maps $V_t\to V_r$ with $r\in c^-$ and
$t\le r$ is contained in the intersection of the kernels of the maps $V_t\to V_r$ with
$r\in c^+$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, equation (4), p. 6](https://arxiv.org/pdf/1605.09726v4#page=6),
for the two coordinate kernel filtrations. The sentence before
[equation (5), pp. 7–8](https://arxiv.org/pdf/1605.09726v4#page=8) gives their inclusion
on a coordinate line. The inclusion over an arbitrary linear order is derived here. -/
theorem kernelMinus_le_kernelPlus (t : c) : kernelMinus V c t ≤ kernelPlus V c t := by
  refine iSup_le fun r ↦ le_iInf fun s ↦ ?_
  exact ker_mono V t.val (a := ⟨r.val, r.2.2⟩) (b := ⟨s.val, (lower_lt_upper c t.2 s.2).le⟩)
    (lower_lt_upper c r.2.1 s.2).le

private theorem map_range_ρ {r s t : T} (hrs : r ≤ s) (hst : s ≤ t) :
    (LinearMap.range (ρ V hrs)).map (ρ V hst) = LinearMap.range (ρ V (hrs.trans hst)) := by
  rw [← LinearMap.range_comp, comp_ρ]

/-- **Transport of the lower cut image.** For a persistence module $V$ over a linearly ordered
set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement $c^+$,
either possibly empty), write $\rho_{ts}:V_s\to V_t$ for the structure maps of $V$, and for
$u\in c^+$ let $\operatorname{Im}^-_{cu}$ be the sum in $V_u$ of the images of $\rho_{ur}$ over
$r\in c^-$ (zero if $c^-$ is empty). For $s\le t$ in $c^+$,
$\rho_{ts}(\operatorname{Im}^-_{cs})=\operatorname{Im}^-_{ct}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Corollary 3.5, p. 10](https://arxiv.org/pdf/1605.09726v4#page=10),
for image transport of rectangle spaces of pointwise finite-dimensional bimodules
satisfying (2). The one-parameter assertion without a finiteness or chain condition
is derived here. -/
theorem map_imageMinus (s t : {t : T // t ∉ c}) (hst : s.val ≤ t.val) :
    (imageMinus V c s).map (V.map (homOfLE hst)).hom = imageMinus V c t := by
  unfold imageMinus
  rw [Submodule.map_iSup]
  exact congrArg iSup (funext fun r ↦ map_range_ρ V (lower_lt_upper c r.2 s.2).le hst)

/-- **Transport of the upper cut image.** For a persistence module $V$ over a linearly ordered
set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement $c^+$,
either possibly empty), write $\rho_{ts}:V_s\to V_t$ for the structure maps of $V$, and for
$u\in c^+$ let $\operatorname{Im}^+_{cu}$ be the intersection in $V_u$ of the images of
$\rho_{ur}$ over $r\in c^+$ with $r\le u$. For $s\le t$ in $c^+$, if there is no infinite
strictly descending chain of images in $V_s$ from indices at most $s$, then
$\rho_{ts}(\operatorname{Im}^+_{cs})=\operatorname{Im}^+_{ct}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Corollary 3.5, p. 10](https://arxiv.org/pdf/1605.09726v4#page=10),
for image transport of rectangle spaces of pointwise finite-dimensional bimodules
satisfying (2). The one-parameter assertion with only the chain condition on the images
in $V_s$ is derived here. -/
theorem map_imagePlus (s t : {t : T // t ∉ c}) (hst : s.val ≤ t.val)
    (hw : (range fun r : Iic s.val ↦ LinearMap.range (V.map (homOfLE r.2)).hom).IsWF) :
    (imagePlus V c s).map (V.map (homOfLE hst)).hom = imagePlus V c t := by
  obtain ⟨r, hr, hrs, heq⟩ := exists_imagePlus_eq_range V c s hw
  rw [heq, map_range_ρ V hrs hst]
  apply le_antisymm _ (iInf_le (fun q : {u : T // u ∉ c ∧ u ≤ t.val} ↦
    LinearMap.range (ρ V q.2.2)) ⟨r, hr, hrs.trans hst⟩)
  apply le_iInf
  intro q
  rcases le_total s.val q.val with hsq | hqs
  · exact range_mono V t.val (a := ⟨r, hrs.trans hst⟩) (b := ⟨q.val, q.2.2⟩) (hrs.trans hsq)
  · have hle : imagePlus V c s ≤ LinearMap.range (ρ V hqs) :=
      iInf_le _ (⟨q.val, q.2.1, hqs⟩ : {u : T // u ∉ c ∧ u ≤ s.val})
    rw [← map_range_ρ V hrs hst, ← map_range_ρ V hqs hst, ← heq]
    exact Submodule.map_mono hle

/-- **Pullback of the upper cut kernel.** For a persistence module $V$ over a linearly ordered
set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement $c^+$,
either possibly empty), write $\rho_{ts}:V_s\to V_t$ for the structure maps of $V$, and for
$u\in c^-$ let $\operatorname{Ker}^+_{cu}$ be the intersection in $V_u$ of the kernels of
$\rho_{ru}$ over $r\in c^+$ (all of $V_u$ if $c^+$ is empty). For $s\le t$ in $c^-$,
$\rho_{ts}^{-1}(\operatorname{Ker}^+_{ct})=\operatorname{Ker}^+_{cs}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Corollary 3.5, p. 10](https://arxiv.org/pdf/1605.09726v4#page=10),
for kernel pullback of rectangle spaces of pointwise finite-dimensional bimodules
satisfying (2). The one-parameter assertion without a finiteness or chain condition
is derived here. -/
theorem comap_kernelPlus (s t : c) (hst : s.val ≤ t.val) :
    (kernelPlus V c t).comap (V.map (homOfLE hst)).hom = kernelPlus V c s := by
  unfold kernelPlus
  rw [Submodule.comap_iInf]
  apply congrArg iInf
  funext r
  rw [← LinearMap.ker_comp, comp_ρ]

private theorem mem_kernelMinus (t : c) (x : V.obj t.val) :
    x ∈ kernelMinus V c t ↔ ∃ (r : T) (_ : r ∈ c) (htr : t.val ≤ r), ρ V htr x = 0 := by
  let I := {r : T // r ∈ c ∧ t.val ≤ r}
  have : Nonempty I := ⟨⟨t.val, t.2, le_rfl⟩⟩
  let f (r : I) := LinearMap.ker (ρ V r.2.2)
  have hf : Monotone f := fun a b hab ↦
    ker_mono V t.val (a := ⟨a.val, a.2.2⟩) (b := ⟨b.val, b.2.2⟩) hab
  change x ∈ ⨆ r, f r ↔ _
  rw [Submodule.mem_iSup_of_directed f hf.directed_le]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.val, r.2.1, r.2.2, hr⟩
  · rintro ⟨r, hr, htr, hx⟩
    exact ⟨⟨r, hr, htr⟩, hx⟩

/-- **Pullback of the lower cut kernel.** For a persistence module $V$ over a linearly ordered
set, let $c=(c^-,c^+)$ be a cut (a lower set $c^-$ of the index set and its complement $c^+$,
either possibly empty), write $\rho_{ts}:V_s\to V_t$ for the structure maps of $V$, and for
$u\in c^-$ let $\operatorname{Ker}^-_{cu}$ be the sum in $V_u$ of the kernels of $\rho_{ru}$
over $r\in c^-$ with $u\le r$. For $s\le t$ in $c^-$,
$\rho_{ts}^{-1}(\operatorname{Ker}^-_{ct})=\operatorname{Ker}^-_{cs}$.

Source: J. Cochoy and S. Oudot, *Decomposition of exact pfd persistence bimodules*,
[§3, Corollary 3.5, p. 10](https://arxiv.org/pdf/1605.09726v4#page=10),
for kernel pullback of rectangle spaces of pointwise finite-dimensional bimodules
satisfying (2). The one-parameter assertion without a finiteness or chain condition
is derived here. -/
theorem comap_kernelMinus (s t : c) (hst : s.val ≤ t.val) :
    (kernelMinus V c t).comap (V.map (homOfLE hst)).hom = kernelMinus V c s := by
  ext x
  change ρ V hst x ∈ kernelMinus V c t ↔ x ∈ kernelMinus V c s
  rw [mem_kernelMinus, mem_kernelMinus]
  constructor
  · rintro ⟨r, hr, htr, hx⟩
    exact ⟨r, hr, hst.trans htr, by rw [← comp_ρ V hst htr]; exact hx⟩
  · rintro ⟨r, hr, hsr, hx⟩
    rcases le_total t.val r with htr | hrt
    · exact ⟨r, hr, htr, by rw [← comp_ρ V hst htr] at hx; exact hx⟩
    · refine ⟨t.val, t.2, le_rfl, ?_⟩
      have hz : ρ V hst x = 0 := by
        rw [← comp_ρ V hsr hrt, LinearMap.comp_apply, hx, map_zero]
      rw [hz, map_zero]

end PersistenceCut
end MathlibExt.Topology.TDA
