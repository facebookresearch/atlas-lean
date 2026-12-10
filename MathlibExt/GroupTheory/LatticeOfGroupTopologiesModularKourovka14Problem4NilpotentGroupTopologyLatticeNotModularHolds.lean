/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Topology.Algebra.FilterBasis

/-!
# A nilpotent group with a non-modular lattice of group topologies

The witness is the group of finitely supported sequences in the eight-element dihedral group.
Tail subgroups define group topologies, and two reflection subgroups together with a Klein four
subgroup give a failure of the modular law.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 14.4 (V. I. Arnautov); resolution:
V. Arnautov and A. Topală, Bul. Acad. Ştiinţe Repub. Mold. Mat. 1998, no. 2(27), 130-131.
UnsolvedMath record UM-00700989 (`KOU-14.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4Wanted

/-- **Kourovka Problem 14.4(a) (nilpotent groups with non-modular topology lattice).** This
proposition states that some nilpotent group $G$ has a non-modular lattice $\mathcal{L}(G)$ of all
(not necessarily Hausdorff) group topologies. -/
def nilpotentGroupTopologyLatticeNotModular : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsNilpotent G ∧ ¬ IsModularLattice (GroupTopology G)

open Filter
open scoped Pointwise Topology

private def eventuallyOne (F : Type) [Group F] : Subgroup (ℕ → F) where
  carrier := {f | ∃ n, ∀ i, n ≤ i → f i = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun i hi => by
      simp [hn i ((le_max_left n m).trans hi), hm i ((le_max_right n m).trans hi)]⟩
  inv_mem' := by
    rintro f ⟨n, hn⟩
    exact ⟨n, fun i hi => by simp [hn i hi]⟩

private abbrev SequenceGroup := eventuallyOne (DihedralGroup 4)

private def tail (H : Subgroup (DihedralGroup 4)) (n : ℕ) : Subgroup SequenceGroup where
  carrier := {f | (∀ i, f.val i ∈ H) ∧ ∀ i, i < n → f.val i = 1}
  one_mem' := ⟨fun _ => H.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    exact ⟨fun i => H.mul_mem (hf i) (hg i), fun i hi => by simp [hf0 i hi, hg0 i hi]⟩
  inv_mem' := by
    rintro f ⟨hf, hf0⟩
    exact ⟨fun i => H.inv_mem (hf i), fun i hi => by simp [hf0 i hi]⟩

private theorem tail_mono {H K : Subgroup (DihedralGroup 4)} (h : H ≤ K)
    {n m : ℕ} (hn : n ≤ m) : tail H m ≤ tail K n := by
  rintro f ⟨hf, hf0⟩
  exact ⟨fun i => h (hf i), fun i hi => hf0 i (hi.trans_le hn)⟩

@[instance_reducible]
private def tailBasis (H : Subgroup (DihedralGroup 4)) : GroupFilterBasis SequenceGroup where
  sets := {U | ∃ n, U = (tail H n : Set SequenceGroup)}
  nonempty := ⟨_, 0, rfl⟩
  inter_sets := by
    rintro U V ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨_, ⟨max n m, rfl⟩, fun f hf =>
      ⟨tail_mono le_rfl (le_max_left n m) hf, tail_mono le_rfl (le_max_right n m) hf⟩⟩
  one' := by
    rintro U ⟨n, rfl⟩
    exact (tail H n).one_mem
  mul' := by
    rintro U ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact (tail H n).mul_mem hf hg
  inv' := by
    rintro U ⟨n, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, fun f hf => (tail H n).inv_mem hf⟩
  conj' := by
    rintro f U ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := f.property
    refine ⟨_, ⟨max n m, rfl⟩, ?_⟩
    rintro g ⟨hg, hg0⟩
    change (∀ i, f.val i * g.val i * (f.val i)⁻¹ ∈ H) ∧
      ∀ i, i < n → f.val i * g.val i * (f.val i)⁻¹ = 1
    constructor
    · intro i
      by_cases hi : i < max n m
      · simp [hg0 i hi, H.one_mem]
      · simp [hm i ((le_max_right n m).trans (Nat.le_of_not_gt hi)), hg i]
    · intro i hi
      simp [hg0 i (hi.trans_le (le_max_left n m))]

private def tailTopology (H : Subgroup (DihedralGroup 4)) : GroupTopology SequenceGroup :=
  { toTopologicalSpace := (tailBasis H).topology
    toIsTopologicalGroup := (tailBasis H).isTopologicalGroup }

private theorem tail_nhds (H : Subgroup (DihedralGroup 4)) :
    HasBasis (@nhds SequenceGroup (tailTopology H).toTopologicalSpace 1)
      (fun _ : ℕ => True) (fun n => (tail H n : Set SequenceGroup)) := by
  refine (tailBasis H).nhds_one_hasBasis.to_hasBasis ?_ ?_
  · rintro U ⟨n, rfl⟩
    exact ⟨n, trivial, Set.Subset.rfl⟩
  · intro n _
    exact ⟨_, ⟨n, rfl⟩, Set.Subset.rfl⟩

private theorem tailTopology_mono {H K : Subgroup (DihedralGroup 4)} (h : H ≤ K) :
    tailTopology H ≤ tailTopology K := by
  have h1 := ((tail_nhds H).le_basis_iff (tail_nhds K)).2
    (fun n _ => ⟨n, trivial, tail_mono h le_rfl⟩)
  change @nhds SequenceGroup (tailBasis H).topology 1 ≤
    @nhds SequenceGroup (tailBasis K).topology 1 at h1
  rw [(tailBasis H).nhds_one_eq, (tailBasis K).nhds_one_eq] at h1
  rw [← GroupTopology.toTopologicalSpace_le, le_iff_nhds]
  intro x
  change @nhds SequenceGroup (tailBasis H).topology x ≤
    @nhds SequenceGroup (tailBasis K).topology x
  rw [(tailBasis H).nhds_eq, (tailBasis K).nhds_eq]
  exact map_mono h1

private def reflection (i : ZMod 4) : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.sr i}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

private def kleinFour : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = DihedralGroup.r 2 ∨
    g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 2}
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide

private theorem reflection_le : reflection 0 ≤ kleinFour := by
  rintro g (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))

private theorem disjoint_reflection :
    ∀ g : DihedralGroup 4, g ∈ reflection 1 → g ∈ kleinFour → g = 1 := by
  change ∀ g : DihedralGroup 4, (g = 1 ∨ g = DihedralGroup.sr 1) →
    (g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 0 ∨
      g = DihedralGroup.sr 2) → g = 1
  decide

private def factor (i : ZMod 4) (b : Bool) : DihedralGroup 4 :=
  if b then DihedralGroup.sr i else 1

private theorem factor_mem (i : ZMod 4) (b : Bool) : factor i b ∈ reflection i := by
  cases b <;> simp [factor, reflection]

private theorem factors_exist : ∀ x : DihedralGroup 4,
    ∃ p : Bool × Bool × Bool × Bool,
      x = factor 0 p.1 * factor 1 p.2.1 * factor 0 p.2.2.1 * factor 1 p.2.2.2 ∧
      (x = 1 → p = (false, false, false, false)) := by
  unfold factor
  decide

private def liftFactor {n : ℕ} (f : tail ⊤ n) (j : ZMod 4)
    (b : DihedralGroup 4 → Bool) (hb : b 1 = false) : tail (reflection j) n := by
  refine ⟨⟨fun i => factor j (b (f.val.val i)), ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := f.val.property
    exact ⟨m, fun i hi => by simp [hm i hi, hb, factor]⟩
  · exact ⟨fun i => factor_mem j _, fun i hi => by simp [f.property.2 i hi, hb, factor]⟩

private theorem tail_factorization (n : ℕ) (f : tail ⊤ n) :
    ∃ a ∈ tail (reflection 0) n, ∃ b ∈ tail (reflection 1) n,
      ∃ c ∈ tail (reflection 0) n, ∃ d ∈ tail (reflection 1) n,
        (f : SequenceGroup) = a * b * c * d := by
  classical
  let p := fun x => Classical.choose (factors_exist x)
  have hp (x) := Classical.choose_spec (factors_exist x)
  have hp1 : p 1 = (false, false, false, false) := (hp 1).2 rfl
  let a := liftFactor f 0 (fun x => (p x).1) (congrArg Prod.fst hp1)
  let b := liftFactor f 1 (fun x => (p x).2.1) (congrArg (fun q => q.2.1) hp1)
  let c := liftFactor f 0 (fun x => (p x).2.2.1) (congrArg (fun q => q.2.2.1) hp1)
  let d := liftFactor f 1 (fun x => (p x).2.2.2) (congrArg (fun q => q.2.2.2) hp1)
  refine ⟨a, a.property, b, b.property, c, c.property, d, d.property, ?_⟩
  apply Subtype.ext
  funext i
  exact (hp (f.val.val i)).1

private theorem tail_join :
    tailTopology ⊤ ≤ tailTopology (reflection 0) ⊔ tailTopology (reflection 1) := by
  let τ := tailTopology (reflection 0) ⊔ tailTopology (reflection 1)
  let := τ.toTopologicalSpace
  have := τ.toIsTopologicalGroup
  have h1 : @nhds SequenceGroup (tailTopology ⊤).toTopologicalSpace 1 ≤ 𝓝 1 := by
    intro U hU
    obtain ⟨V, hVo, hV1, hVU⟩ := exists_open_nhds_one_mul_subset hU
    obtain ⟨W, hWo, hW1, hWV⟩ := exists_open_nhds_one_mul_subset (hVo.mem_nhds hV1)
    have hA : @nhds SequenceGroup (tailTopology (reflection 0)).toTopologicalSpace 1 ≤
        𝓝 1 := ((le_iff_nhds _ _).1 (GroupTopology.toTopologicalSpace_le.2 le_sup_left)) 1
    have hB : @nhds SequenceGroup (tailTopology (reflection 1)).toTopologicalSpace 1 ≤
        𝓝 1 := ((le_iff_nhds _ _).1 (GroupTopology.toTopologicalSpace_le.2 le_sup_right)) 1
    obtain ⟨n, _, hn⟩ := (tail_nhds (reflection 0)).mem_iff.1 (hA (hWo.mem_nhds hW1))
    obtain ⟨m, _, hm⟩ := (tail_nhds (reflection 1)).mem_iff.1 (hB (hWo.mem_nhds hW1))
    refine (tail_nhds ⊤).mem_iff.2 ⟨max n m, trivial, ?_⟩
    intro f hf
    obtain ⟨a, ha, b, hb, c, hc, d, hd, heq⟩ := tail_factorization (max n m) ⟨f, hf⟩
    have hab : a * b ∈ V := hWV ⟨a, hn (tail_mono le_rfl (le_max_left n m) ha),
      b, hm (tail_mono le_rfl (le_max_right n m) hb), rfl⟩
    have hcd : c * d ∈ V := hWV ⟨c, hn (tail_mono le_rfl (le_max_left n m) hc),
      d, hm (tail_mono le_rfl (le_max_right n m) hd), rfl⟩
    change f = a * b * c * d at heq
    rw [heq]
    simpa only [mul_assoc] using hVU ⟨a * b, hab, c * d, hcd, rfl⟩
  rw [← GroupTopology.toTopologicalSpace_le, le_iff_nhds]
  intro x
  rw [← @map_mul_left_nhds_one SequenceGroup (tailTopology ⊤).toTopologicalSpace _
    (tailTopology ⊤).toIsTopologicalGroup x,
    ← @map_mul_left_nhds_one SequenceGroup τ.toTopologicalSpace _ τ.toIsTopologicalGroup x]
  exact map_mono h1

private theorem tail_inf : tailTopology (reflection 1) ⊓ tailTopology kleinFour = ⊥ := by
  let τ := tailTopology (reflection 1) ⊓ tailTopology kleinFour
  let := τ.toTopologicalSpace
  have := τ.toIsTopologicalGroup
  have hs : ({1} : Set SequenceGroup) ∈ 𝓝 (1 : SequenceGroup) := by
    change {1} ∈ @nhds SequenceGroup
      (tailTopology (reflection 1) ⊓ tailTopology kleinFour).toTopologicalSpace 1
    rw [GroupTopology.toTopologicalSpace_inf,
      @nhds_inf SequenceGroup (tailTopology (reflection 1)).toTopologicalSpace
        (tailTopology kleinFour).toTopologicalSpace 1]
    refine mem_of_superset (inter_mem_inf
      ((tail_nhds (reflection 1)).mem_iff.2 ⟨0, trivial, Set.Subset.rfl⟩)
      ((tail_nhds kleinFour).mem_iff.2 ⟨0, trivial, Set.Subset.rfl⟩)) ?_
    rintro f ⟨hf, hg⟩
    apply Set.mem_singleton_iff.2
    apply Subtype.ext
    funext i
    exact disjoint_reflection (f.val i) (hf.1 i) (hg.1 i)
  have hd : DiscreteTopology SequenceGroup := discreteTopology_of_isOpen_singleton_one
    (isOpen_iff_mem_nhds.2 (by rintro x (rfl); exact hs))
  apply GroupTopology.toTopologicalSpace_injective
  exact hd.eq_bot

private theorem tail_not_le : ¬ tailTopology kleinFour ≤ tailTopology (reflection 0) := by
  intro h
  have h1 := ((le_iff_nhds _ _).1 (GroupTopology.toTopologicalSpace_le.2 h)) 1
  have hA : (tail (reflection 0) 0 : Set SequenceGroup) ∈
      @nhds SequenceGroup (tailTopology kleinFour).toTopologicalSpace 1 :=
    h1 ((tail_nhds (reflection 0)).mem_of_superset trivial Set.Subset.rfl)
  obtain ⟨n, _, hn⟩ := (tail_nhds kleinFour).mem_iff.1 hA
  let f : SequenceGroup := ⟨fun i => if i = n then DihedralGroup.r 2 else 1,
    ⟨n + 1, fun i hi => by
      have hne : i ≠ n := Nat.ne_of_gt hi
      simp [hne]⟩⟩
  have hf : f ∈ tail kleinFour n := by
    constructor
    · intro i
      by_cases hi : i = n
      · exact Or.inr (Or.inl (by simp [f, hi]))
      · exact Or.inl (by simp [f, hi])
    · intro i hi
      simp [f, Nat.ne_of_lt hi]
  have hbad : DihedralGroup.r 2 ∈ reflection 0 := by
    simpa [f] using (hn hf).1 n
  have hne : ¬ DihedralGroup.r 2 ∈ reflection 0 := by
    change ¬ (DihedralGroup.r (2 : ZMod 4) = 1 ∨
      DihedralGroup.r (2 : ZMod 4) = DihedralGroup.sr 0)
    decide
  exact hne hbad

/--
**A nilpotent group with non-modular lattice of group topologies.** There is a nilpotent group $G$
whose lattice of all (not necessarily Hausdorff) group topologies is not modular.

Arnautov and Topală found such a group; the Kourovka Notebook (21st issue) answers 14.4(a) "Yes".

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Problem 14.4 (V. I. Arnautov); resolution: (a) V. Arnautov and A. Topală,
Bul. Acad. Ştiinţe Repub. Mold. Mat. 1998, no. 2(27), 130-131; (b) D. Peng, On the lattice of group
topologies, preprint, arXiv:2310.08269 (2023), (b) Theorem 1.1: there is a countably infinite
non-abelian nilpotent group whose lattice of all (not necessarily Hausdorff) group topologies is
modular; the Kourovka Notebook (21st issue) marks 14.4 solved: a) Yes; b) No, there are such groups
with modular L(G), https://arxiv.org/abs/2310.08269.
-/
public theorem nilpotentGroupTopologyLatticeNotModular_holds :
    nilpotentGroupTopologyLatticeNotModular := by
  have hF : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    rfl)
  have := hF.isNilpotent
  have : Group.IsNilpotent (ℕ → DihedralGroup 4) :=
    Group.isNilpotent_pi_of_bounded_class (Group.nilpotencyClass (DihedralGroup 4))
      (fun _ => le_rfl)
  refine ⟨SequenceGroup, inferInstance, inferInstance, ?_⟩
  intro hmod
  have := hmod
  have h := sup_inf_le_assoc_of_le (tailTopology (reflection 1))
    (tailTopology_mono reflection_le)
  have hc : tailTopology kleinFour ≤
      (tailTopology (reflection 0) ⊔ tailTopology (reflection 1)) ⊓ tailTopology kleinFour :=
    le_inf ((tailTopology_mono le_top).trans tail_join) le_rfl
  apply tail_not_le
  simpa only [tail_inf, sup_bot_eq] using hc.trans h

end MathlibExt.GroupTheory.LatticeOfGroupTopologiesModularKourovka14Problem4Wanted
