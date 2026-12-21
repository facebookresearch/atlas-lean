/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! # Openness at a tuple in a finite Vietoris subset space -/

public section

open Function Set Filter Topology TopologicalSpace

namespace FiniteVietoris

attribute [local instance] TopologicalSpace.vietoris

local notation "Subsets(" n "," X ")" =>
  Subtype (fun s : Set X ↦ Set.Nonempty s ∧ Set.Finite s ∧ Set.ncard s ≤ n)

variable {X : Type*} {n : ℕ} [NeZero n]

/-- **The support of an ordered tuple as a finite Vietoris subset.**

Send an ordered $n$-tuple, $n>0$, to its set of distinct values. The codomain consists of
nonempty finite subsets of cardinality at most $n$, with the subspace topology from the
Vietoris powerset. All multiplicities, as well as the ordering, are forgotten.

Source: J. Mostovoy, [*Finite subset spaces of spheres*](https://arxiv.org/html/2603.01439v1)
(2026), §1, opening paragraph, describes the classical equal-support quotient of the Cartesian
power. The codomain here is equipped directly with the Vietoris subspace topology. -/
@[expose]
def support (t : Fin n → X) : Subsets(n,X) :=
  ⟨range t, range_nonempty _, finite_range _, by
    simpa [Set.ncard] using Nat.card_le_card_of_surjective (rangeFactorization t)
      (rangeFactorization_surjective (f := t))⟩

private lemma enumerate {A B : Type*} [Finite A] [Finite B] [Nonempty B]
    (h : Nat.card B ≤ Nat.card A) : ∃ f : A → B, Surjective f := by
  classical
  let := Fintype.ofFinite A; let := Fintype.ofFinite B
  obtain ⟨e : B ↪ A⟩ := Embedding.nonempty_iff_card_le.mpr (by simpa using h)
  exact ⟨invFun e, invFun_surjective e.injective⟩

private lemma onto : Surjective (support (X := X) (n := n)) := by
  intro ⟨S,hs,hf,hc⟩
  let := hf.to_subtype; let := hs.to_subtype
  obtain ⟨e, he⟩ := enumerate (A := Fin n) (B := S) (by simpa using hc)
  refine ⟨Subtype.val ∘ e, Subtype.ext ?_⟩
  exact (range_comp _ _).trans (by rw [he.range_eq, image_univ, Subtype.range_coe])

variable [TopologicalSpace X]

private lemma cont : Continuous (support (X := X) (n := n)) :=
  vietoris.continuous_range_of_finite.subtype_mk _

-- In a surjection onto k labels all other labels consume at least one slot.
private lemma count_cell {A B : Type*} [Finite A] [Finite B] {c : A → B}
    (hc : Surjective c) (b : B) : (c ⁻¹' {b}).ncard + Nat.card B ≤ Nat.card A + 1 := by
  classical
  let g : ↥((c ⁻¹' {b})ᶜ : Set A) → ↥({b}ᶜ : Set B) := fun x ↦ ⟨c x, x.prop⟩
  have hg : Surjective g := by
    rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := hc y; exact ⟨⟨x, hy⟩, rfl⟩
  have h : ({b}ᶜ : Set B).ncard ≤ (c ⁻¹' {b})ᶜ.ncard := Nat.card_le_card_of_surjective g hg
  have hb := ncard_add_ncard_compl ({b} : Set B)
  have ha := ncard_add_ncard_compl (c ⁻¹' {b})
  rw [ncard_singleton] at hb; omega

private lemma hit_nhds (t : Fin n → X) (U : range t → Set X)
    (ho : ∀ a, IsOpen (U a)) (hm : ∀ a, a.val ∈ U a) :
    {s : Subsets(n,X) | s.val ⊆ ⋃ a, U a ∧ ∀ a, (s.val ∩ U a).Nonempty} ∈ 𝓝 (support t) := by
  apply IsOpen.mem_nhds
  · have hU := (isOpen_iUnion ho).powerset_vietoris.inter <| isOpen_iInter_of_finite
      fun a ↦ vietoris.isOpen_inter_nonempty_of_isOpen (ho a)
    simpa only [preimage_ofPred_eq, Set.inter_def, mem_iInter, mem_powerset_iff, mem_ofPred]
      using hU.preimage (continuous_subtype_val : Continuous (Subtype.val : Subsets(n,X) → Set X))
  · exact ⟨fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩, hm _⟩, fun a ↦ ⟨a.val,a.prop,hm a⟩⟩

omit [NeZero n] in
private lemma box {t : Fin n → X} {N : Set (Fin n → X)} (hN : N ∈ 𝓝 t) :
    ∃ O : Fin n → Set X, (∀ i, t i ∈ O i ∧ IsOpen (O i)) ∧ ∀ u, (∀ i, u i ∈ O i) → u ∈ N := by
  rw [nhds_pi, Filter.mem_pi] at hN
  obtain ⟨I, _, W, hW, hWN⟩ := hN
  choose O hOW ho hmem using fun i ↦ mem_nhds_iff.mp (hW i)
  exact ⟨O, fun i ↦ ⟨hmem i, ho i⟩, fun _ hu ↦ hWN (fun i _ ↦ hOW i (hu i))⟩

omit [TopologicalSpace X] in
private lemma fiber_finite (s : Subsets(n,X)) : (support ⁻¹' {s}).Finite := by
  let := s.prop.2.1.to_subtype
  let f (u : ↥(support ⁻¹' {s})) (i : Fin n) : s.val :=
    ⟨u.val i, (show range u.val = s.val from congrArg Subtype.val u.prop).le (mem_range_self i)⟩
  exact Finite.of_injective f fun u v h ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

private lemma closed_map [T2Space X] : IsClosedMap (support (X := X) (n := n)) := by
  classical
  intro F hF; apply isOpen_compl_iff.mp; rw [isOpen_iff_mem_nhds]
  intro s hs; obtain ⟨t,rfl⟩ := onto s
  let E := support ⁻¹' {support t}
  let := (fiber_finite (support t)).to_subtype
  have outside (e : E) : e.val ∈ Fᶜ := fun h ↦ hs ⟨e.val,h,e.prop⟩
  choose O ho hbox using fun e : E ↦ box (hF.isOpen_compl.mem_nhds (outside e))
  obtain ⟨V,hV,hd⟩ := (finite_range t).t2_separation
  let U (a : range t) := V a.val ∩ ⋂ (e : E) (i : ↥(e.val ⁻¹' {a.val})), O e i.val
  have op (a : range t) : IsOpen (U a) := (hV _).2.inter <| isOpen_iInter_of_finite fun e : E ↦
    isOpen_iInter_of_finite fun i : ↥(e.val ⁻¹' {a.val}) ↦ (ho e i.val).2
  have mem (a : range t) : a.val ∈ U a := by
    refine ⟨(hV _).1, mem_iInter.mpr fun e ↦ mem_iInter.mpr fun i ↦ ?_⟩
    simpa only [show e.val i.val = a.val from i.prop] using (ho e i.val).1
  apply mem_of_superset (hit_nhds t U op mem); rintro _ ⟨cover,hit⟩ ⟨v,hv,rfl⟩
  choose c hc using fun i ↦ mem_iUnion.mp (cover (mem_range_self i))
  have sur : Surjective c := by
    intro a; obtain ⟨_,⟨i,rfl⟩,hi⟩ := hit a; refine ⟨i,?_⟩; by_contra h
    exact disjoint_left.mp (hd (c i).prop a.prop (Subtype.coe_ne_coe.mpr h)) (hc i).1 hi.1
  let e : E := ⟨fun i ↦ (c i).val, Subtype.ext <| (range_comp Subtype.val c).trans
    (by rw [sur.range_eq, image_univ, Subtype.range_coe]; rfl)⟩
  exact hbox e v (fun i ↦ mem_iInter.mp (mem_iInter.mp (hc i).2 e) ⟨i,rfl⟩) hv

/-- **The finite Vietoris support map is a proper quotient.**

For any Hausdorff space $X$ and $n>0$, the support map from $X^n$ onto the nonempty subsets
of size at most $n$, with the Vietoris subspace topology, is proper and is a quotient map.
In particular it is closed, whether or not $X$ is compact. The topology is the quotient
topology for equality of the underlying sets, not generally of multisets.

Source: The classical quotient construction is described by J. Mostovoy,
[*Finite subset spaces of spheres*](https://arxiv.org/html/2603.01439v1) (2026), §1, opening
paragraph. Properness in this Vietoris model is derived here. O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy, §21, 21.9x, p. 116, treats closed partitions in general. -/
theorem proper_quotient [T2Space X] :
    IsProperMap (support (X := X) (n := n)) ∧ IsQuotientMap (support (X := X) (n := n)) :=
  ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨cont, closed_map, fun s ↦ (fiber_finite s).isCompact⟩, closed_map.isQuotientMap cont onto⟩

-- Allocate the new values in each cluster to old tuple positions of its label.
private lemma fill {t : Fin n → X} {S : Subsets(n,X)} {U : range t → Set X}
    (cover : S.val ⊆ ⋃ a, U a) (hits : ∀ a, (S.val ∩ U a).Nonempty)
    (disj : Pairwise (Disjoint on U))
    (small : ∀ a, IsOpen {a.val} → U a ⊆ {a.val})
    (cap : ∀ a : range t, ¬IsOpen {a.val} → n + 1 ≤ (range t).ncard + (t ⁻¹' {a.val}).ncard) :
    ∃ u : Fin n → X, support u = S ∧ ∀ i, u i ∈ U (rangeFactorization t i) := by
  classical
  let := S.prop.2.1.to_subtype
  choose c hc using fun z : S.val ↦ mem_iUnion.mp (cover z.prop)
  have unique {a : range t} {z : S.val} (hz : z.val ∈ U a) : c z = a := by
    by_contra h; exact Set.disjoint_left.mp (disj h) (hc z) hz
  have sur : Surjective c := by
    intro a; obtain ⟨y, hy, hU⟩ := hits a; exact ⟨⟨y,hy⟩, unique hU⟩
  have alloc (a : range t) : ∃ e : (t ⁻¹' {a.val}) → (c ⁻¹' {a}), Surjective e := by
    obtain ⟨z,hz⟩ := sur a
    let : Nonempty ↥(c ⁻¹' {a}) := ⟨⟨z,hz⟩⟩
    apply enumerate
    change (c ⁻¹' {a}).ncard ≤ (t ⁻¹' {a.val}).ncard
    by_cases h : IsOpen {a.val}
    · have he : (c ⁻¹' {a}).Subsingleton := by
        intro x hx y hy
        apply Subtype.ext
        have em {p : S.val} (hh : c p = a) : p.val = a.val := small a h (hh ▸ hc p)
        exact (em hx).trans (em hy).symm
      have ha : (t ⁻¹' {a.val}).Nonempty := by obtain ⟨i,hi⟩ := a.prop; exact ⟨i,hi⟩
      have h₁ := ncard_le_one_iff_subsingleton.mpr he
      have h₂ := ha.ncard_pos (t ⁻¹' {a.val}).toFinite
      omega
    · have hb := count_cell sur a
      change (c ⁻¹' {a}).ncard + (range t).ncard ≤ S.val.ncard + 1 at hb
      have ht := cap a h; have hn := S.prop.2.2; omega
  choose e he using alloc
  let u : Fin n → X := fun i ↦ ((e (rangeFactorization t i) ⟨i,rfl⟩).val).val
  refine ⟨u, Subtype.ext (Subset.antisymm ?_ ?_), ?_⟩
  · rintro _ ⟨i,rfl⟩; exact (e (rangeFactorization t i) ⟨i,rfl⟩).val.prop
  · intro z hz; let p : S.val := ⟨z,hz⟩; let a := c p
    obtain ⟨⟨i,hi⟩,heq⟩ := he a ⟨p,rfl⟩
    have ev (b : range t) (j : ↥(t ⁻¹' {b.val})) : u j.val = (e b j).val.val := by
      rcases j with ⟨j,hj⟩; have eq : rangeFactorization t j = b := Subtype.ext hj
      subst b; rfl
    exact ⟨i,(ev a ⟨i,hi⟩).trans (congrArg (fun w : ↥(c ⁻¹' {a}) ↦ w.val.val) heq)⟩
  · intro i; have h := (e (rangeFactorization t i) ⟨i,rfl⟩).prop
    exact h ▸ hc _

private lemma sufficient [T2Space X] (t : Fin n → X)
    (cap : ∀ a : range t, ¬IsOpen {a.val} → n + 1 ≤ (range t).ncard + (t ⁻¹' {a.val}).ncard) :
    𝓝 (support t) ≤ map support (𝓝 t) := by
  classical
  apply le_map_iff.mpr; intro N hN
  obtain ⟨O,hO,hON⟩ := box hN
  obtain ⟨V,hV,hd⟩ := (finite_range t).t2_separation
  let U (a : range t) := V a.val ∩ (if IsOpen {a.val} then {a.val} else univ) ∩
    ⋂ i : ↥(t ⁻¹' {a.val}), O i.val
  have op (a : range t) : IsOpen (U a) := by
    unfold U; apply IsOpen.inter _ (isOpen_iInter_of_finite fun i : ↥(t ⁻¹' {a.val}) ↦ (hO i.val).2)
    apply (hV _).2.inter; split_ifs with hh <;> simp_all
  have mem (a : range t) : a.val ∈ U a := by
    refine ⟨⟨(hV _).1, by split_ifs <;> simp⟩, mem_iInter.mpr fun i ↦ ?_⟩
    simpa only [show t i.val = a.val from i.prop] using (hO i.val).1
  apply mem_of_superset (hit_nhds t U op mem); rintro S ⟨cover,hit⟩
  obtain ⟨u, hu, huU⟩ := fill cover hit (fun {a b} h ↦ (hd a.prop b.prop
    (Subtype.coe_ne_coe.mpr h)).mono (fun _ hx ↦ hx.1.1) (fun _ hx ↦ hx.1.1))
    (fun a h _ hx ↦ by simpa [h] using hx.1.2) cap
  exact ⟨u, hON u (fun i ↦ mem_iInter.mp (huU i).2 ⟨i,rfl⟩), hu⟩

-- Enlarging a finite set preserves all Vietoris hit conditions; only the upper open matters.
omit [NeZero n] in
private lemma enlarge {s : Subsets(n,X)} {N : Set Subsets(n,X)} (h : N ∈ 𝓝 s) :
    ∃ V : Set X, IsOpen V ∧ s.val ⊆ V ∧ ∀ z : Subsets(n,X), s.val ⊆ z.val → z.val ⊆ V → z ∈ N := by
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨W,hW,hs⟩ := Filter.mem_comap.mp h
  obtain ⟨_,⟨v,⟨_,hv⟩,rfl⟩,hm,hle⟩ := vietoris.isTopologicalBasis.mem_nhds_iff.mp hW
  refine ⟨⋃₀ v, isOpen_sUnion hv, hm.1, fun z hz hz' ↦ hs (hle ⟨hz', ?_⟩)⟩
  intro O hO; exact (hm.2 O hO).mono (inter_subset_inter_left _ hz)

private lemma necessary [T2Space X] (t : Fin n → X) (h : 𝓝 (support t) ≤ map support (𝓝 t))
    (a : range t) (ha : ¬IsOpen {a.val}) : n + 1 ≤ (range t).ncard + (t ⁻¹' {a.val}).ncard := by
  classical
  let S := range t
  have hS : S.Finite := finite_range t
  obtain ⟨V,hV,hd⟩ := hS.t2_separation
  let B := univ.pi (fun i ↦ V (t i))
  have hB : B ∈ 𝓝 t := set_pi_mem_nhds finite_univ fun i _ ↦ (hV _).2.mem_nhds (hV _).1
  obtain ⟨W,hWo,hsW,hW⟩ := enlarge (le_map_iff.mp h B hB)
  have he : W ∩ V a.val ∈ 𝓝 a.val := inter_mem (hWo.mem_nhds (hsW a.prop))
    ((hV _).2.mem_nhds (hV _).1)
  have hinf : (W ∩ V a.val).Infinite := fun hf ↦ ha (isOpen_singleton_of_finite_mem_nhds _ he hf)
  obtain ⟨P,hP,hpf,hpc⟩ := (hinf.sdiff hS).exists_subset_ncard_eq (n - S.ncard)
  have hsle : S.ncard ≤ n := (support t).prop.2.2
  let T : Subsets(n,X) := ⟨S ∪ P, (range_nonempty t).mono subset_union_left, hS.union hpf,
    (ncard_union_le S P).trans (by omega)⟩
  obtain ⟨u, hu, heq⟩ := hW T subset_union_left (union_subset hsW fun z hz ↦ (hP hz).1.1)
  have eq : range u = S ∪ P := congrArg Subtype.val heq
  have app : insert a.val P ⊆ u '' (t ⁻¹' {a.val}) := by
    intro y hy
    have hs : y ∈ S ∪ P := by rcases hy with rfl | hh; exacts [.inl a.prop,.inr hh]
    have hv : y ∈ V a.val := by rcases hy with rfl | hh; exacts [(hV _).1,(hP hh).1.2]
    obtain ⟨i, rfl⟩ := eq.symm ▸ hs
    refine ⟨i, ?_, rfl⟩; by_contra hne
    exact disjoint_left.mp (hd (mem_range_self i) a.prop hne) (hu i trivial) hv
  have bound := (ncard_le_ncard app ((t ⁻¹' {a.val}).toFinite.image u)).trans
    (ncard_image_le (s := t ⁻¹' {a.val}) (f := u))
  rw [ncard_insert_of_notMem (fun hh ↦ (hP hh).2 a.prop) hpf, hpc] at bound
  change n + 1 ≤ S.ncard + (t ⁻¹' {a.val}).ncard; omega

/-- **When forgetting multiplicities is open at an individual tuple.**

Let $X$ be Hausdorff and $t$ an ordered $n$-tuple with $n>0$ and $k$ distinct values. Every
neighborhood of $t$ has image a neighborhood of its support in the finite Vietoris subset
space if and only if every nonisolated value occurring in $t$ occurs at least $n-k+1$ times.
Isolation is in $X$, not in the finite support. No compactness is required.

Source: The local multiplicity criterion is derived here. J. Mostovoy,
[*Finite subset spaces of spheres*](https://arxiv.org/html/2603.01439v1) (2026), §1, defines the
classical equal-support quotient, not this criterion. -/
theorem open_at_iff [T2Space X] (t : Fin n → X) : map support (𝓝 t) = 𝓝 (support t) ↔
    ∀ a ∈ range t, ¬ IsOpen {a} → n + 1 ≤ (range t).ncard + (t ⁻¹' {a}).ncard := by
  refine ⟨fun h a ha ↦ necessary t h.ge ⟨a,ha⟩, fun h ↦ ?_⟩
  exact cont.continuousAt.tendsto.antisymm (sufficient t fun a ↦ h a.val a.prop)

/-- **Global openness of the map from tuples to finite subsets.**

For a Hausdorff space $X$ and a positive integer $n$, the support map from ordered $n$-tuples
onto the nonempty subsets of size at most $n$ with the Vietoris topology is open if and only
if $n\le 2$ or $X$ is discrete. In particular the support map on ordered triples of real
numbers is not open.

Source: Derived here for the classical finite subset space of J. Mostovoy,
[*Finite subset spaces of spheres*](https://arxiv.org/html/2603.01439v1) (2026), §1.
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy, §21, 21.11x, p. 116, characterizes open partitions by open projections in
general. -/
theorem open_map_iff [T2Space X] : IsOpenMap (support (X := X) (n := n)) ↔
    n ≤ 2 ∨ DiscreteTopology X := by
  classical
  constructor
  · intro h; by_cases hn : n ≤ 2
    · exact .inl hn
    right; apply discreteTopology_iff_isOpen_singleton.mpr; intro a; by_contra ha
    obtain ⟨b, hb⟩ : ∃ b : X, b ≠ a := by
      by_contra! he; exact ha ((eq_univ_of_forall he : ({a} : Set X) = univ) ▸ isOpen_univ)
    let t (i : Fin n) := if i = 0 then a else b
    have ra : a ∈ range t := ⟨0, by simp [t]⟩
    let j : Fin n := ⟨1,by omega⟩
    have hj : j ≠ 0 := fun e ↦ Nat.one_ne_zero (congrArg Fin.val e)
    have rb : b ∈ range t := ⟨j, by simp [t,hj]⟩
    have hr : range t = {a,b} := by
      apply Subset.antisymm _ (insert_subset ra (singleton_subset_iff.mpr rb))
      rintro _ ⟨i,rfl⟩; dsimp [t]; split_ifs <;> simp
    have hf : t ⁻¹' {a} = {0} := by ext i; by_cases e : i = 0 <;> simp [t,e,hb]
    have hc := (open_at_iff t).mp (h.map_nhds_eq cont.continuousAt) a ra ha
    rw [hr, ncard_pair hb.symm, hf, ncard_singleton] at hc; omega
  · rintro (hn | hd)
    · apply IsOpenMap.of_nhds_le; intro t; apply sufficient; intro a _
      have hm : (t ⁻¹' {a.val}).Nonempty := by obtain ⟨i,hi⟩ := a.prop; exact ⟨i,hi⟩
      have hm' := hm.ncard_pos (t ⁻¹' {a.val}).toFinite
      by_cases hs : (range t).ncard ≤ 1
      · have he := ncard_le_one_iff_subsingleton.mp hs
        have hf : t ⁻¹' {a.val} = univ := eq_univ_of_forall fun i ↦ he (mem_range_self i) a.prop
        have hr := (range_nonempty t).ncard_pos (finite_range t)
        rw [hf, ncard_univ, Nat.card_fin]; omega
      · omega
    · apply IsOpenMap.of_nhds_le; intro t; apply sufficient; intro a h
      exact (h (isOpen_discrete _)).elim

end FiniteVietoris
