/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SerreFibration
public import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.PartitionOfUnity

/-!
# Disk homotopy lifting for fiber bundles

Local trivializations lift a path segment by keeping its fiber coordinate fixed. To lift a
compact family of paths, subdivide time and use finitely many bump functions to advance on
each time interval. Where a base path is constant the lifted point stays fixed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.2,
  Proposition 4.48 and its proof, pp. 379–380; p. 376 for the disk lifting criterion.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set Filter Topology Bundle ContinuousMap
open scoped unitInterval

namespace Bundle.Trivialization

variable {B F Z X : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
    [TopologicalSpace X] {p : Z → B}

-- In a single chart change the base coordinate. Off its domain nothing moves: the change
-- is supported in a closed subset of the chart's parameter patch, so the two lifts glue.
private theorem move (e : Trivialization F p) (k : C(X, Z)) (b : C(X, B))
    {K V : Set X} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    (ho : ∀ x ∈ V, p (k x) ∈ e.baseSet) (hn : ∀ x ∈ V, b x ∈ e.baseSet)
    (hoff : ∀ x ∉ K, b x = p (k x)) :
    ∃ k' : C(X, Z), (∀ x, p (k' x) = b x) ∧ ∀ x, b x = p (k x) → k' x = k x := by
  classical
  let g x := if x ∈ V then e.lift (k x) (b x) else k x
  have hfix x (h : b x = p (k x)) : g x = k x := by
    by_cases hx : x ∈ V
    · simp [g, hx, h, e.lift_self (ho x hx)]
    · simp [g, hx]
  have hc : ContinuousOn (fun x ↦ e.lift (k x) (b x)) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : C(V, e.source × e.baseSet) :=
      ⟨fun x ↦ (⟨k x, e.mem_source.mpr (ho x x.2)⟩, ⟨b x, hn x x.2⟩),
        ((k.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          ((b.continuous.comp continuous_subtype_val).subtype_mk _)⟩
    exact continuous_subtype_val.comp (e.liftCM.continuous.comp j.continuous)
  refine ⟨⟨g, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩, ?_, hfix⟩
  · by_cases hx : x ∈ V
    · apply (continuousAt_congr _).2 (hc.continuousAt (hV.mem_nhds hx))
      filter_upwards [hV.mem_nhds hx] with y hy using ite_eq_left hy
    · apply (continuousAt_congr _).2 k.continuous.continuousAt
      filter_upwards [hK.isOpen_compl.mem_nhds (fun h ↦ hx (hKV h))] with y hy
      exact hfix y (hoff y hy)
  · intro x; change p (g x) = b x
    by_cases hx : x ∈ V
    · simp only [g, ite_eq_left hx]; exact e.proj_lift (hn x hx)
    · rw [hfix x (hoff x (fun h ↦ hx (hKV h)))]; exact (hoff x (fun h ↦ hx (hKV h))).symm

private def Window (H : C(I × X, B)) (O : Set I) : Prop :=
  ∃ (s : Finset X) (V : X → Set X) (e : X → Trivialization F p),
    (∀ x, IsOpen (V x)) ∧ (univ : Set X) ⊆ ⋃ x ∈ s, V x ∧
      ∀ i ∈ s, ∀ t ∈ O, ∀ x ∈ V i, H (t, x) ∈ (e i).baseSet

private theorem window_at [CompactSpace X] (chart : B → Trivialization F p)
    (hchart : ∀ b, b ∈ (chart b).baseSet) (H : C(I × X, B)) (t : I) :
    ∃ O, IsOpen O ∧ t ∈ O ∧ Window (p := p) (F := F) H O := by
  let e x := chart (H (t, x))
  have rect x := mem_nhds_prod_iff'.mp
    (((e x).open_baseSet.preimage H.continuous).mem_nhds (hchart (H (t, x))))
  choose T V hT ht hV hx hrect using rect
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨⋂ i ∈ s, T i, isOpen_biInter_finset (fun i _ ↦ hT i), by simpa using fun i _ ↦ ht i,
    s, V, e, hV, hs, ?_⟩
  exact fun i hi u hu x hx' ↦ hrect i ⟨mem_iInter₂.mp hu i hi, hx'⟩

-- A finite family of bumps advances the lift across one time slab. At each parameter at
-- least one bump attains one, so the last time reached is the right end of the slab.
private theorem advance [CompactSpace X] [T2Space X] {H : C(I × X, B)} {O : Set I}
    (hO : Window (p := p) (F := F) H O) {a b : I} (hab : a ≤ b) (hsub : Icc a b ⊆ O)
    (g : C(X, Z)) (hg : ∀ x, p (g x) = H (a, x)) :
    ∃ k : C(X, Z), (∀ x, p (k x) = H (b, x)) ∧
      ∀ x, (∀ t, H (t, x) = H (0, x)) → k x = g x := by
  classical
  obtain ⟨s, V, e, hV, cover, maps⟩ := hO
  obtain ⟨ρ, hρ⟩ := BumpCovering.exists_isSubordinate (X := X) isClosed_univ
    (fun i : s ↦ V i.val) (fun i ↦ hV i) (by simpa [iUnion_subtype] using cover)
  let w (i : s) : C(X, I) := ⟨fun x ↦ ⟨ρ i x, ρ.nonneg i x, ρ.le_one i x⟩,
    (ρ i).continuous.subtype_mk _⟩
  have step (J : Finset s) : ∃ (τ : C(X, I)) (k : C(X, Z)),
      (∀ x, τ x ∈ Icc a b) ∧ (∀ x, p (k x) = H (τ x, x)) ∧
      (∀ x, (∀ t, H (t, x) = H (0, x)) → k x = g x) ∧
      ∀ i ∈ J, ∀ x, ρ i x = 1 → τ x = b := by
    induction J using Finset.induction_on with
    | empty => exact ⟨.const _ a, g, fun _ ↦ ⟨le_rfl, hab⟩, hg, fun _ _ ↦ rfl, by simp⟩
    | insert i J _ ih =>
      obtain ⟨τ, k, hτ, hk, hfix, done⟩ := ih
      let τ' : C(X, I) := ⟨fun x ↦ max (τ x) (Icc.convexComb a b (w i x)),
        τ.continuous.max (Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_const.prodMk (w i).continuous)))⟩
      have hτ' x : τ' x ∈ Icc a b := ⟨(hτ x).1.trans (le_max_left ..),
        max_le (hτ x).2 (Icc.convexComb_le hab _)⟩
      let base := H.comp (τ'.prodMk (.id X))
      have hoff x (hx : x ∉ tsupport (ρ i)) : τ' x = τ x := by
        have h : w i x = 0 := Subtype.ext (show ρ i x = 0 from image_eq_zero_of_notMem_tsupport hx)
        change max _ (Icc.convexComb a b (w i x)) = _
        rw [h, Icc.convexComb_zero, max_eq_left (hτ x).1]
      obtain ⟨k', hk', hf⟩ := move (e i.val) k base (isClosed_tsupport _) (hV i) (hρ i)
        (fun x hx ↦ (hk x) ▸ maps i i.2 _ (hsub (hτ x)) x hx)
        (fun x hx ↦ maps i i.2 _ (hsub (hτ' x)) x hx)
        (fun x hx ↦ by change H (τ' x, x) = _; rw [hoff x hx, hk])
      refine ⟨τ', k', hτ', hk', fun x h ↦ (hf x ((h _).trans ((h _).symm.trans (hk x).symm))).trans
        (hfix x h), ?_⟩
      intro j hj x h; rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        have hw : w i x = 1 := Subtype.ext h
        change max _ (Icc.convexComb a b (w i x)) = _
        rw [hw, Icc.convexComb_one, max_eq_right (hτ x).2]
      · exact le_antisymm (hτ' x).2 ((done j hj x h) ▸ (le_max_left ..))
  obtain ⟨τ, k, _, hk, hfix, done⟩ := step Finset.univ
  refine ⟨k, fun x ↦ ?_, hfix⟩
  obtain ⟨i, hi⟩ := ρ.eventuallyEq_one' x (mem_univ _)
  rw [hk, done i (Finset.mem_univ _) x hi.self_of_nhds]

private theorem transport [CompactSpace X] [T2Space X] (chart : B → Trivialization F p)
    (hchart : ∀ b, b ∈ (chart b).baseSet) (H : C(I × X, B)) (g : C(X, Z))
    (hg : ∀ x, p (g x) = H (0, x)) : ∃ k : C(X, Z), (∀ x, p (k x) = H (1, x)) ∧
      ∀ x, (∀ t, H (t, x) = H (0, x)) → k x = g x := by
  choose O ho ht hW using window_at chart hchart H
  obtain ⟨t, h₀, hm, ⟨N, hN⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun s _ ↦ mem_iUnion.mpr ⟨s, ht s⟩)
  have progress (n : ℕ) : ∃ k : C(X, Z), (∀ x, p (k x) = H (t n, x)) ∧
      ∀ x, (∀ s, H (s, x) = H (0, x)) → k x = g x := by
    induction n with
    | zero => exact ⟨g, fun x ↦ h₀ ▸ hg x, fun _ _ ↦ rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, hfix⟩ := ih
      obtain ⟨i, hi⟩ := hs n
      obtain ⟨k', hk', hfix'⟩ := advance (hW i) (hm (Nat.le_succ n)) hi k hk
      exact ⟨k', hk', fun x hx ↦ (hfix' x hx).trans (hfix x hx)⟩
  simpa [hN N le_rfl] using progress N

/-- **Compact families of paths lift in a fiber bundle.** Given local bundle charts, a
homotopy parametrized by a compact Hausdorff space lifts from any prescribed initial lift.
At each parameter where the entire base path is constant, the lifted path is constant too.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.2, proof of Proposition 4.48, pp. 379–380, for disk homotopies in a
fiber bundle. Here the parameter is any compact Hausdorff space and constant tracks are fixed. -/
theorem exists_regularLift [CompactSpace X] [T2Space X] (chart : B → Trivialization F p)
    (hchart : ∀ b, b ∈ (chart b).baseSet) (H : C(I × X, B)) (g : C(X, Z))
    (hg : ∀ x, p (g x) = H (0, x)) :
    ∃ L : C(I × X, Z), (∀ x, L (0, x) = g x) ∧ (∀ z, p (L z) = H z) ∧
      ∀ x, (∀ s, H (s, x) = H (0, x)) → ∀ t, L (t, x) = g x := by
  let K : C(I × (I × X), B) := H.comp ⟨fun z ↦ (Icc.convexComb 0 z.2.1 z.1, z.2.2),
    (Icc.continuous_convexComb_prod.comp (continuous_const.prodMk
      (continuous_snd.fst.prodMk continuous_fst))).prodMk continuous_snd.snd⟩
  obtain ⟨L, hL, hfix⟩ := transport chart hchart K (g.comp .snd) (fun z ↦ by
    simpa [K] using hg z.2)
  refine ⟨L, fun x ↦ hfix (0, x) (fun s ↦ by simp [K]), fun z ↦ ?_, ?_⟩
  · simpa [K] using hL z
  · intro x h t; apply hfix
    intro s; exact (h _).trans (h _).symm

-- A lift prescribed on a strong deformation retract extends over a compact Hausdorff space.
-- Stationarity of the transport is what preserves the lift itself on the retract.
theorem exists_lift_extending_of_deformationRetract [CompactSpace X] [T2Space X]
    (chart : B → Trivialization F p) (hchart : ∀ b, b ∈ (chart b).baseSet) {A : Set X}
    (r : C(X, A)) (hr : Function.LeftInverse r Subtype.val)
    (h : (ContinuousMap.id X).HomotopicRel ((subtypeVal A).comp r) A)
    (f : C(X, B)) (g : C(A, Z)) (hg : ∀ x : A, p (g x) = f x) :
    ∃ L : C(X, Z), (∀ x, p (L x) = f x) ∧ ∀ x : A, L x = g x := by
  obtain ⟨R⟩ := h.symm
  let H := f.comp R.toHomotopy.toContinuousMap
  have h₀ x : H (0, x) = f (r x) := congrArg f (R.apply_zero x)
  have h₁ x : H (1, x) = f x := congrArg f (R.apply_one x)
  obtain ⟨L, hL, hfix⟩ := transport chart hchart H (g.comp r)
    (fun x ↦ (hg (r x)).trans (h₀ x).symm)
  refine ⟨L, fun x ↦ (hL x).trans (h₁ x), fun x ↦ ?_⟩
  exact (hfix x (fun t ↦ (congrArg f (R.prop' t x x.2)).trans (h₀ x).symm)).trans
    (congrArg g (hr x))

end Bundle.Trivialization

namespace FiberBundle

variable {B : Type*} [TopologicalSpace B] (F : Type*) [TopologicalSpace F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- **Fiber bundle projections are Serre fibrations.** For a locally trivial fiber bundle,
every homotopy parametrized by a disk lifts continuously from any prescribed initial lift,
including in dimension zero. The base need not be paracompact.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.2, Proposition 4.48 and its proof, pp. 379–380; p. 376 for the equivalent
disk formulation used here. -/
theorem isSerreFibration_proj :
    (⟨π F E, continuous_proj F E⟩ : C(TotalSpace F E, B)).IsSerreFibration := by
  intro n g H h
  let : T2Space (TopCat.disk.{0} n) := by unfold TopCat.disk; infer_instance
  let : CompactSpace (TopCat.disk.{0} n) := by unfold TopCat.disk; infer_instance
  obtain ⟨L, h₀, hL, -⟩ := Trivialization.exists_regularLift (trivializationAt F E)
    (mem_baseSet_trivializationAt F E) H g (fun x ↦ (h x).symm)
  exact ⟨L, h₀, hL⟩

end FiberBundle
