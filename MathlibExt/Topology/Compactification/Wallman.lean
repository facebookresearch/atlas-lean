/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Order.HullKernel
public import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-! # Wallman points of the lattice of closed sets -/

public noncomputable section

open Set Order Topology TopologicalSpace Filter
open OrderDual

namespace Wallman

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
local notation "I(" X ")" => Order.Ideal (Closeds X)ᵒᵈ
local notation "W(" X ")" =>
  Subtype (fun p : WithLower I(X) ↦ Order.Ideal.IsMaximal (WithLower.ofLower p))
local notation "val(" p ")" => WithLower.ofLower (Subtype.val p)

/-- **Closed-set hull at Wallman points.**

A Wallman point is a maximal proper filter of closed sets, represented as a maximal ideal
in the dual closed-set lattice. The hull of $F$ is the set of points containing $F$.
The point space uses the relative lower topology on the ideal lattice.

Source: Classical Wallman construction as described by K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2. -/
@[expose] def hull (F : Closeds X) : Set W(X) := {p | toDual F ∈ val(p)}

private lemma miss {p : I(X)} (hm : p.IsMaximal) {F : Closeds X} (no : toDual F ∉ p) :
    ∃ C : Closeds X, toDual C ∈ p ∧ Disjoint (C : Set X) F := by
  have eq := hm.maximal_proper (Order.Ideal.lt_sup_principal_of_notMem no)
  obtain ⟨i, hi, j, hj, le⟩ := Order.Ideal.mem_sup.mp (Set.eq_univ_iff_forall.mp eq ⊤)
  refine ⟨ofDual i, hi, disjoint_left.mpr (fun x hx hF ↦ ?_)⟩
  have h : F ≤ ofDual j := Order.Ideal.mem_principal.mp hj
  have b : (ofDual i ⊓ ofDual j : Closeds X) ≤ ⊥ := le
  exact (b (show x ∈ (ofDual i ⊓ ofDual j : Closeds X) from ⟨hx, h hF⟩) : x ∈ (⊥ : Closeds X))

private lemma proper {p : I(X)} (h : p.IsProper) {F : Closeds X} (m : toDual F ∈ p) :
    (F : Set X).Nonempty := by
  apply Closeds.coe_nonempty.mpr; rintro rfl; exact (Order.Ideal.isProper_iff_top_notMem.mp h) m

private lemma max_of_miss {p : I(X)} (pr : p.IsProper)
    (h : ∀ F : Closeds X, toDual F ∉ p → ∃ C : Closeds X, toDual C ∈ p ∧ Disjoint (C : Set X) F) :
    p.IsMaximal := by
  let := pr
  refine { maximal_proper := fun J lt ↦ ?_ }
  by_contra ne; have pj : J.IsProper := ⟨ne⟩
  obtain ⟨i, hi, no⟩ := Set.exists_of_ssubset (Order.Ideal.coe_ssubset_coe.mpr lt)
  obtain ⟨C, mc, d⟩ := h (ofDual i) no
  obtain ⟨x, hc, hf⟩ := proper (F := C ⊓ ofDual i) pj (J.sup_mem (lt.le mc) hi)
  exact disjoint_left.mp d hc hf

private def pack (P : Closeds X → Prop) (top : P ⊤)
    (up : ∀ ⦃C F⦄, C ≤ F → P C → P F) (meet : ∀ ⦃C F⦄, P C → P F → P (C ⊓ F)) : I(X) where
  carrier := {d | P (ofDual d)}
  lower' := fun _ _ le h ↦ up le h
  nonempty' := ⟨toDual ⊤, top⟩
  directed' := fun i hi j hj ↦ ⟨i ⊔ j, meet hi hj, le_sup_left, le_sup_right⟩

private lemma prime_points {p : I(X)} (hp : p.IsMaximal) : InfPrime p := by
  let := hp
  refine ⟨fun h ↦ hp.isCoatom.1 (isMax_iff_eq_top.mp h), ?_⟩
  intro i j le; by_contra! h
  obtain ⟨x, hx, np⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hy, nq⟩ := Set.not_subset.mp h.2
  exact (Order.Ideal.IsPrime.mem_or_mem (inferInstance : p.IsPrime)
    (le (show x ⊓ y ∈ i ⊓ j from ⟨i.lower inf_le_left hx, j.lower inf_le_right hy⟩))).elim np nq

/-- **Wallman hulls give a closed base.**

Complements of single closed-set hulls form a basis of the point topology. Each hull is
closed, and finite binary intersections and unions of closed sets become, respectively,
intersections and unions of their hulls.

Source: Classical Wallman hull basis and lattice operations as described in K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2. -/
theorem closed_basis (X : Type*) [TopologicalSpace X] :
    IsTopologicalBasis (range (fun F : Closeds X ↦ (hull F)ᶜ)) ∧
    (∀ F : Closeds X, IsClosed (hull F)) ∧ ∀ F G : Closeds X,
      hull (F ⊓ G) = hull F ∩ hull G ∧ hull (F ⊔ G) = hull F ∪ hull G := by
  let t : TopologicalSpace I(X) := Topology.lower _
  let _ : IsLower I(X) := ⟨rfl⟩
  let T : Set I(X) := {p | p.IsMaximal}
  have big := PrimitiveSpectrum.isTopologicalBasis_relativeLower (T := T) fun _ h ↦ prime_points h
  have closed (F : Closeds X) : IsClosed (hull F) := by
    have ht : IsOpen (PrimitiveSpectrum.hull T (Order.Ideal.principal (toDual F)))ᶜ :=
      big.isOpen ⟨_, rfl⟩
    apply isOpen_compl_iff.mp
    change IsOpen[TopologicalSpace.induced Subtype.val t] {p : T | toDual F ∉ p.val}
    convert ht using 1; ext p; exact not_congr Order.Ideal.principal_le_iff.symm
  refine ⟨?_, closed, fun F G ↦ ⟨?_, ?_⟩⟩
  · apply isTopologicalBasis_of_isOpen_of_nhds
      (s := range (fun F : Closeds X ↦ (hull F)ᶜ)) (fun _ ⟨F, eq⟩ ↦ eq ▸ (closed F).isOpen_compl)
    intro p U hp op
    change IsOpen[TopologicalSpace.induced Subtype.val t] U at op
    obtain ⟨B, ⟨J, rfl⟩, np, sub⟩ := big.isOpen_iff.mp op p hp
    obtain ⟨j, hj, miss⟩ := Set.not_subset.mp (show ¬ J ≤ val(p) from np)
    exact ⟨(hull (ofDual j))ᶜ, mem_range_self _, miss, fun q hq ↦ sub (fun hJ ↦ hq (hJ hj))⟩
  · ext p; exact Order.Ideal.sup_mem_iff
  · ext p; let := p.prop
    exact ⟨Order.Ideal.IsPrime.mem_or_mem (inferInstance : val(p).IsPrime),
      fun h ↦ h.elim (val(p).lower inf_le_left) (val(p).lower inf_le_right)⟩

/-- **The closed-lattice Wallman space is compact and T₁.**

The space of maximal proper closed-set filters with its hull topology is compact, and its
singletons are closed. No separation axiom or compactness is assumed of the original space.

Source: Classical Wallman compact T₁ representation, K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2. -/
theorem compact_t1 (X : Type*) [TopologicalSpace X] : CompactSpace W(X) ∧ T1Space W(X) := by
  obtain ⟨basis, closed, meet⟩ := closed_basis X
  constructor
  · apply isCompact_univ_iff.mp; apply isCompact_iff_ultrafilter_le_nhds'.mpr; intro u _
    let I := pack (fun C : Closeds X ↦ hull C ∈ u) (by
      have e : hull (⊤ : Closeds X) = univ := eq_univ_of_forall fun p ↦ val(p).bot_mem
      rw [e]; exact univ_mem)
      (fun {C F} le m ↦ mem_of_superset m fun (p : W(X)) hp ↦ val(p).lower le hp)
      (fun {C F} h k ↦ (meet C F).1 ▸ inter_mem h k)
    have pr : I.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr (by
      change hull (⊥ : Closeds X) ∉ u
      have eq : hull (⊥ : Closeds X) = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦
        Order.Ideal.isProper_iff_top_notMem.mp p.prop.toIsProper
      rw [eq]; exact empty_notMem _)
    obtain ⟨p, inc, mp⟩ := pr.exists_le_maximal
    let z : W(X) := ⟨WithLower.toLower p, mp⟩
    refine ⟨z, trivial, (basis.nhds_hasBasis).ge_iff.mpr ?_⟩
    rintro _ ⟨⟨F, rfl⟩, nz⟩; apply Ultrafilter.compl_mem_iff_notMem.mpr
    exact fun hm ↦ nz (inc (show toDual F ∈ I from hm))
  · constructor; intro p
    have eq : ({p} : Set W(X)) = ⋂ i : {C : Closeds X // p ∈ hull C}, hull i.val := by
      ext q; constructor
      · rintro rfl; exact mem_iInter.mpr fun i ↦ i.prop
      · intro h; have le : val(p) ≤ val(q) := fun i hi ↦ mem_iInter.mp h ⟨ofDual i, hi⟩
        have eq : val(p) = val(q) := le.eq_of_not_lt fun lt ↦
          q.prop.toIsProper.ne_univ (p.prop.maximal_proper lt)
        exact Subtype.ext (WithLower.ofLower.injective eq.symm)
    rw [eq]; exact isClosed_iInter fun i ↦ closed i.val

private def point [T1Space X] (x : X) : W(X) := by
  let I := pack (fun C : Closeds X ↦ x ∈ C) trivial (fun {C F} le h ↦ le h)
    (fun {C F} h k ↦ ⟨h, k⟩)
  refine ⟨WithLower.toLower I, max_of_miss (Order.Ideal.isProper_iff_top_notMem.mpr (by
    exact (notMem_empty x))) (fun F no ↦ ?_)⟩
  refine ⟨{x}, by change x ∈ ({x} : Closeds X); exact mem_singleton _, ?_⟩
  apply disjoint_left.mpr; rintro y eq hy; exact no (show x ∈ F from (show y = x from eq) ▸ hy)

/-- **Dense point embedding and the closure of every closed-set image.**

In a T₁ space, sending a point to the family of closed sets containing it embeds the
space densely in its Wallman space. For every original closed set $F$, its Wallman
hull is exactly the closure of its image under that same embedding.

Source: Classical Wallman representation by closed sets; see K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2,
for the closed hulls in the lattice construction. -/
theorem marking (X : Type*) [TopologicalSpace X] [T1Space X] :
    ∃ e : X → W(X), IsEmbedding e ∧ DenseRange e ∧
      (∀ (x : X) (F : Closeds X), e x ∈ hull F ↔ x ∈ F) ∧
      ∀ F : Closeds X, closure (e '' (F : Set X)) = hull F := by
  obtain ⟨base, closed, _⟩ := closed_basis X
  let e := point (X := X)
  have mark (x : X) (F : Closeds X) : e x ∈ hull F ↔ x ∈ F := Iff.rfl
  have cont : Continuous e := base.continuous_iff.mpr fun _ ⟨F, eq⟩ ↦ eq ▸ F.isClosed.isOpen_compl
  have embedding : IsEmbedding e := by
    refine ⟨⟨TopologicalSpace.ext (funext fun U ↦ propext ⟨?_, ?_⟩)⟩, ?_⟩
    · intro op; let C : Closeds X := ⟨Uᶜ, op.isClosed_compl⟩
      exact isOpen_induced_iff.mpr ⟨(hull C)ᶜ, (closed C).isOpen_compl, compl_compl U⟩
    · intro h; obtain ⟨O, op, rfl⟩ := isOpen_induced_iff.mp h; exact op.preimage cont
    · intro x y eq; have h : e x ∈ hull ({x} : Closeds X) := (mark ..).mpr (mem_singleton _)
      rw [eq] at h; exact ((mark ..).mp h : y = x).symm
  have cl (F : Closeds X) : closure (e '' (F : Set X)) = hull F := by
    refine (closure_minimal (image_subset_iff.mpr Subset.rfl) (closed F)).antisymm ?_
    intro p hF; apply mem_closure_iff.mpr; intro U op hp
    obtain ⟨_, ⟨G, rfl⟩, no, sub⟩ := base.isOpen_iff.mp op p hp
    obtain ⟨C, mc, d⟩ := miss p.prop no
    obtain ⟨x, hx, hy⟩ := proper (F := F ⊓ C) p.prop.toIsProper (val(p).sup_mem hF mc)
    exact ⟨e x, sub (fun h ↦ disjoint_left.mp d hy ((mark ..).mp h)), x, hx, rfl⟩
  refine ⟨e, embedding, ?_, mark, cl⟩; intro p
  have hm : p ∈ closure (e '' ((⊤ : Closeds X) : Set X)) := (cl _) ▸ val(p).bot_mem
  simpa using hm

/-- **Hausdorffness of the Wallman compactification detects normality.**

For a T₁ space $X$, the Wallman space of the lattice of all closed sets of $X$ is
Hausdorff if and only if disjoint closed subsets of $X$ have disjoint open neighborhoods.

Source: Classical Wallman Hausdorff/normal lattice criterion as reported in K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2,
here expressed for the full closed-set lattice of a T₁ space. -/
theorem hausdorff_iff (X : Type*) [TopologicalSpace X] [T1Space X] :
    T2Space W(X) ↔ NormalSpace X := by
  obtain ⟨_, closed, meet⟩ := closed_basis X
  have hbot : hull (⊥ : Closeds X) = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦
    Order.Ideal.isProper_iff_top_notMem.mp p.prop.toIsProper
  constructor
  · intro t2; let := (compact_t1 X).1
    obtain ⟨e, emb, _, m, _⟩ := marking X
    constructor; intro A B ca cb d
    let F : Closeds X := ⟨A, ca⟩; let G : Closeds X := ⟨B, cb⟩
    have dis : Disjoint (hull F) (hull G) := by
      rw [disjoint_iff_inter_eq_empty, ← (meet F G).1, show F ⊓ G = ⊥ from SetLike.coe_injective
        (show A ∩ B = ∅ from disjoint_iff_inter_eq_empty.mp d), hbot]
    exact ((normal_separation (closed F) (closed G) dis).preimage emb.continuous).mono
      (fun x hx ↦ (m x F).mpr hx) (fun x hx ↦ (m x G).mpr hx)
  · intro norm; constructor; intro p q ne
    have notle : ¬ val(p) ≤ val(q) := fun le ↦ ne <| Subtype.ext <| WithLower.ofLower.injective
      (le.eq_of_not_lt fun lt ↦ q.prop.toIsProper.ne_univ (p.prop.maximal_proper lt))
    obtain ⟨i, pi, qi⟩ := Set.not_subset.mp notle; let F := ofDual i
    obtain ⟨G, qg, d⟩ := miss q.prop qi
    obtain ⟨U, V, ou, ov, gu, fv, dj⟩ := normal_separation G.isClosed F.isClosed d
    let C : Closeds X := ⟨Vᶜ, ov.isClosed_compl⟩; let D : Closeds X := ⟨Uᶜ, ou.isClosed_compl⟩
    have notin {p : W(X)} {F C : Closeds X} (m : p ∈ hull F)
        (d : Disjoint (F : Set X) C) : p ∉ hull C := by
      intro n; obtain ⟨x, hx, hC⟩ := proper (F := F ⊓ C) p.prop.toIsProper (val(p).sup_mem m n)
      exact disjoint_left.mp d hx hC
    refine ⟨(hull C)ᶜ, (hull D)ᶜ, (closed C).isOpen_compl, (closed D).isOpen_compl,
      notin pi (disjoint_left.mpr (fun x h n ↦ n (fv h))),
      notin qg (disjoint_left.mpr (fun x h n ↦ n (gu h))), ?_⟩
    have top : C ⊔ D = ⊤ := Closeds.coe_eq_univ.mp <| eq_univ_of_forall fun x ↦
      or_iff_not_imp_left.mpr fun h ↦ fun u ↦ h fun v ↦ disjoint_left.mp dj u v
    apply disjoint_left.mpr; intro z hc hd
    have m : z ∈ hull (C ⊔ D) := top ▸ val(z).bot_mem
    exact ((meet C D).2 ▸ m : z ∈ hull C ∪ hull D).elim hc hd

/-- **The raw closed-set trace of a Wallman point.**

For a continuous $f:X\to Y$ and a Wallman point $p$ of $X$, take all closed $G$ in $Y$
such that $f^{-1}(G)$ belongs to $p$. This is an ideal of the dual closed-set lattice.
The definition does not enlarge the trace to a maximal one.

Source: Raw-trace construction derived here. For the underlying Wallman points see
K. P. Hart, [*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2. -/
@[expose] def trace (f : C(X, Y)) (p : W(X)) : I(Y) where
  carrier := {i | toDual ((ofDual i).preimage f.continuous) ∈ val(p)}
  lower' := fun _ _ le h ↦ val(p).lower (show _ ≤ _ from preimage_mono le) h
  nonempty' := ⟨⊥, val(p).bot_mem⟩
  directed' := fun i hi j hj ↦ ⟨i ⊔ j, val(p).sup_mem hi hj, le_sup_left, le_sup_right⟩

private lemma trace_proper (f : C(X, Y)) (p : W(X)) : (trace f p).IsProper := by
  apply Order.Ideal.isProper_iff_top_notMem.mpr
  change (⊤ : (Closeds X)ᵒᵈ) ∉ val(p)
  exact Order.Ideal.isProper_iff_top_notMem.mp p.prop.toIsProper

private lemma trace_max {f : C(X, Y)} (hc : IsClosedMap f) (p : W(X)) : (trace f p).IsMaximal := by
  apply max_of_miss (trace_proper f p); intro G no
  obtain ⟨C, pc, dis⟩ := miss p.prop (show toDual (G.preimage f.continuous) ∉ val(p) from no)
  let D : Closeds Y := ⟨f '' (C : Set X), hc _ C.isClosed⟩
  refine ⟨D, val(p).lower (show C ≤ D.preimage f.continuous from subset_preimage_image ..) pc, ?_⟩
  exact disjoint_left.mpr fun _ ⟨x, hx, eq⟩ hG ↦ disjoint_left.mp dis hx (show f x ∈ G from eq ▸ hG)

private lemma lift_above (f : C(X, Y)) (C : Closeds X) (q : I(Y))
    (compatible : ∀ G : Closeds Y, toDual G ∈ q → ∃ x ∈ C, f x ∈ G) :
    ∃ p : W(X), p ∈ hull C ∧ q ≤ trace f p := by
  let pull (G : Closeds Y) := C ⊓ G.preimage f.continuous
  let J := pack (fun F : Closeds X ↦ ∃ G : Closeds Y, toDual G ∈ q ∧ pull G ≤ F)
    ⟨⊤, q.bot_mem, le_top⟩ (fun {A B} le ⟨G, m, h⟩ ↦ ⟨G, m, h.trans le⟩) (by
      rintro A B ⟨G, mg, ga⟩ ⟨H, mh, hb⟩; refine ⟨G ⊓ H, q.sup_mem mg mh, ?_⟩
      exact fun x ⟨xc, yg, yh⟩ ↦ ⟨ga ⟨xc, yg⟩, hb ⟨xc, yh⟩⟩)
  have pr : J.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr (by
    rintro ⟨G,m,le⟩; obtain ⟨x,hx,hy⟩ := compatible G m; exact le (show x ∈ pull G from ⟨hx,hy⟩))
  obtain ⟨I, inc, hm⟩ := pr.exists_le_maximal
  refine ⟨⟨WithLower.toLower I, hm⟩, inc (show toDual C ∈ J from ⟨⊤, q.bot_mem, inf_le_left⟩), ?_⟩
  intro i hi
  exact inc (show toDual ((ofDual i).preimage f.continuous) ∈ J from ⟨ofDual i, hi, inf_le_right⟩)

/-- **Closedness is detected by maximality of every raw trace.**

For a continuous map into a regular Hausdorff space, closedness is equivalent to the
following: for every maximal proper closed-set filter on the source, its raw closed-set
trace on the target is itself maximal proper. This tests the actual inverse-image trace,
not just the existence of a maximal filter containing it. There is no separation hypothesis
on the source, and no surjectivity or compactness-of-fibers requirement.

Source: Closed-map recognition criterion derived here. K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2,
describes the classical Wallman representation, not this criterion. -/
theorem closed_iff [T3Space Y] (f : C(X, Y)) :
    IsClosedMap f ↔ ∀ p : W(X), (trace f p).IsMaximal := by
  refine ⟨trace_max, ?_⟩; intro all C cl; apply isClosed_of_closure_subset; intro y hy
  let F : Closeds X := ⟨C, cl⟩
  let q := pack (fun G : Closeds Y ↦ (G : Set Y) ∈ 𝓝 y) univ_mem
    (fun {_ _} le h ↦ mem_of_superset h le) (fun {_ _} h k ↦ inter_mem h k)
  have compat (G : Closeds Y) (mg : toDual G ∈ q) : ∃ x ∈ F, f x ∈ G := by
    obtain ⟨_, inG, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hy (G : Set Y) mg; exact ⟨x, hx, inG⟩
  obtain ⟨p, pF, inc⟩ := lift_above f F q compat
  let R := trace f p
  have through (G : Closeds Y) (mg : toDual G ∈ R) : y ∈ G := by
    by_contra no
    obtain ⟨K, nh, closed, sub⟩ := exists_mem_nhds_isClosed_subset
      (G.isClosed.isOpen_compl.mem_nhds no)
    let B : Closeds Y := ⟨K, closed⟩
    obtain ⟨z, hz, zk⟩ := proper (F := G ⊓ B) (trace_proper f p)
      (R.sup_mem mg (inc (show toDual B ∈ q from nh)))
    exact sub zk hz
  have single : toDual ({y} : Closeds Y) ∈ R := by
    by_contra no; obtain ⟨K, m, d⟩ := miss (all p) no
    exact disjoint_left.mp d (through K m) (mem_singleton y)
  obtain ⟨x, hx, xy⟩ := proper (F := F ⊓ ({y} : Closeds Y).preimage f.continuous) p.prop.toIsProper
    (val(p).sup_mem pF single)
  exact ⟨x, hx, xy⟩

/-- **A continuous closed map lifts whole closed hulls onto their image hulls.**

For a continuous closed map $f:X\to Y$, the raw trace defines a continuous map of Wallman
spaces. For every closed $C\subseteq X$ the image of the entire hull of $C$ is exactly the
hull of the closed set $f(C)$. Thus every target Wallman point containing $f(C)$ has a lift
containing $C$. This conclusion does not require either original space to be Hausdorff.

Source: Marked trace and image-of-hull statements derived here. K. P. Hart,
[*Elementarity and dimensions*](https://arxiv.org/pdf/math/0307086v1), §2.2, p. 2,
is cited for Wallman's closed hulls only. -/
theorem map_hulls (f : C(X, Y)) (hc : IsClosedMap f) : ∃ g : C(W(X), W(Y)),
    (∀ p, val(g p) = trace f p) ∧
    ∀ C : Closeds X, g '' hull C = hull (⟨f '' (C : Set X), hc _ C.isClosed⟩ : Closeds Y) := by
  let g (p : W(X)) : W(Y) := ⟨WithLower.toLower (trace f p), trace_max hc p⟩
  have cg : Continuous g := (closed_basis Y).1.continuous_iff.mpr fun _ ⟨G, e⟩ ↦ e ▸
    ((closed_basis X).2.1 (G.preimage f.continuous)).isOpen_compl
  refine ⟨⟨g, cg⟩, fun _ ↦ rfl, fun C ↦ ?_⟩; ext q; constructor
  · rintro ⟨p, pc, rfl⟩; exact val(p).lower (subset_preimage_image f _) pc
  · intro mem; let D : Closeds Y := ⟨f '' (C : Set X), hc _ C.isClosed⟩
    have compat (G : Closeds Y) (m : toDual G ∈ val(q)) : ∃ x ∈ C, f x ∈ G := by
      obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := proper (F := D ⊓ G) q.prop.toIsProper (val(q).sup_mem mem m)
      exact ⟨x, hx, hy⟩
    obtain ⟨p, hp, inc⟩ := lift_above f C val(q) compat
    have eq : val(q) = trace f p := inc.eq_of_not_lt fun lt ↦
      (trace_proper f p).ne_univ (q.prop.maximal_proper lt)
    exact ⟨p, hp, Subtype.ext (WithLower.ofLower.injective eq.symm)⟩

end Wallman
