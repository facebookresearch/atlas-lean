/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Intersections of compact sets in Hausdorff spaces

An open set containing an intersection of compact sets already contains a finite subintersection.
For a decreasing sequence this places a whole term inside the open set, a fact used to rule out a
separation of the intersection when all the terms are connected.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **Finite detection of containment in an open set.** Let $(K_i)_{i\in I}$ be a family of
compact subsets of a Hausdorff space and let $U$ be open. If $\bigcap_{i\in I}K_i\subseteq U$,
then $\bigcap_{i\in F}K_i\subseteq U$ for some finite $F\subseteq I$. An empty intersection
means the whole space.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov, *Elementary Topology Problem Textbook*
(authors' web version), Problem 17.11, p. 94. -/
theorem IsOpen.exists_finset_biInter_subset_of_isCompact {ι : Type*} {K : ι → Set X} {U : Set X}
    (hU : IsOpen U) (hK : ∀ i, IsCompact (K i)) (hsub : (⋂ i, K i) ⊆ U) :
    ∃ F : Finset ι, (⋂ i ∈ F, K i) ⊆ U := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨∅, by simpa using hsub⟩
  | inr h =>
    obtain ⟨i₀⟩ := h
    have hd : Disjoint (K i₀ \ U) (⋂ i, K i) := disjoint_left.mpr fun _ hx hy ↦ hx.2 (hsub hy)
    obtain ⟨F, hF⟩ := ((hK i₀).diff hU).elim_finite_subfamily_closed K (fun i ↦ (hK i).isClosed) hd
    refine ⟨insert i₀ F, fun x hx ↦ by_contra fun hxU ↦ ?_⟩
    have hxK := mem_iInter₂.mp hx
    exact disjoint_left.mp hF ⟨hxK i₀ (Finset.mem_insert_self ..), hxU⟩
      (mem_iInter₂.mpr fun i hi ↦ hxK i (Finset.mem_insert_of_mem hi))

/-- **Connectedness of a nested compact intersection.** In a Hausdorff space, let
$K_0\supseteq K_1\supseteq\cdots$ be nonempty compact connected sets. Their intersection is
nonempty and connected.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov, *Elementary Topology Problem Textbook*
(authors' web version), Problem 17.12, p. 94. -/
theorem isConnected_iInter_of_antitone_isCompact {K : ℕ → Set X} (hanti : Antitone K)
    (hK : ∀ n, IsCompact (K n)) (hconn : ∀ n, IsConnected (K n)) : IsConnected (⋂ n, K n) := by
  have hclosed := fun n ↦ (hK n).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hanti.directed_ge
    (fun n ↦ (hconn n).nonempty) hK hclosed, isPreconnected_closed_iff.mpr ?_⟩
  let S := ⋂ n, K n
  have hS : IsCompact S := (hK 0).of_isClosed_subset (isClosed_iInter hclosed) (iInter_subset K 0)
  intro A B hA hB hcover hSA hSB
  by_contra hempty
  have hd : Disjoint (S ∩ A) (S ∩ B) := disjoint_left.mpr fun x hx hy ↦
    hempty ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hS.inter_right hA) (hS.inter_right hB) hd
  have hsub : S ⊆ U ∪ V := fun x hx ↦ (hcover hx).elim
    (fun ha ↦ Or.inl (hAU ⟨hx, ha⟩)) (fun hb ↦ Or.inr (hBV ⟨hx, hb⟩))
  obtain ⟨F, hF⟩ := (hU.union hV).exists_finset_biInter_subset_of_isCompact hK hsub
  let n := F.sup id
  have hn : K n ⊆ U ∪ V := fun x hx ↦ hF (mem_iInter₂.mpr fun i hi ↦ hanti (Finset.le_sup hi) hx)
  obtain ⟨a, ha, haA⟩ := hSA
  obtain ⟨b, hb, hbB⟩ := hSB
  obtain ⟨x, _, hxU, hxV⟩ := (hconn n).isPreconnected U V hU hV hn
    ⟨a, iInter_subset K n ha, hAU ⟨ha, haA⟩⟩ ⟨b, iInter_subset K n hb, hBV ⟨hb, hbB⟩⟩
  exact disjoint_left.mp hUV hxU hxV
