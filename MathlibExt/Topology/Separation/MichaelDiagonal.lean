/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.MichaelMetric
public import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-! # Diagonal tests with a metrizable second factor -/

public noncomputable section

open Set Filter Function Metric Topology TopologicalSpace

namespace MichaelModification

variable {X : Type*} [TopologicalSpace X]
local notation "M(" A ")" => WithTopology _ (topology A)
local notation "up(" A ")" => WithTopology.toTopology (topology A)
local notation "diag(" A "," S ")" =>
  Set.ofPred (fun p : M(A) × S ↦ WithTopology.ofTopology (Prod.fst p) =
  Subtype.val (Prod.snd p))
local notation "wall(" A "," S ")" =>
  Set.ofPred (fun p : M(A) × S ↦ WithTopology.ofTopology (Prod.fst p) ∉ A)

private lemma closed_pair [T2Space X] (A S : Set X) (sub : S ⊆ A) :
    IsClosed diag(A,S) ∧ IsClosed wall(A,S) ∧ Disjoint diag(A,S) wall(A,S) := by
  refine ⟨isClosed_eq ((neighborhoods A).1.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd), ?_, ?_⟩
  · have op : IsOpen {x : M(A) | x.ofTopology ∈ A} := fun _ hx hn ↦ (hn hx).elim
    exact op.isClosed_compl.preimage continuous_fst
  · exact disjoint_left.mpr fun p eq no ↦ no (eq ▸ sub p.2.prop)

private lemma envelope_of_separation [MetrizableSpace X] (A S : Set X)
    (sep : SeparatedNhds diag(A,S) wall(A,S)) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S ⊆ ⋃ n, F n ∧ ⋃ n, F n ⊆ A := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨U, V, op, ov, diag, wall, dj⟩ := sep
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have pos (n) : 0 < r n := by dsimp [r]; positivity
  let L (n : ℕ) := {x : X | x ∈ S ∧ ∀ z : S, dist x z.val < r n → (up(A) x, z) ∈ U}
  refine ⟨fun n ↦ closure (L n), fun _ ↦ isClosed_closure, ?_, ?_⟩
  · intro x hx; let a : S := ⟨x, hx⟩
    have loc := (op.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (show (up(A) x, a) ∈ U from diag rfl)
    obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp loc; obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    apply mem_iUnion.mpr; refine ⟨n, subset_closure ⟨hx, fun z hz ↦ sub ?_⟩⟩
    change dist z.val x < ε; rw [dist_comm]; exact hz.trans hn
  · intro b hb; obtain ⟨n, mem⟩ := mem_iUnion.mp hb; by_contra nb
    obtain ⟨z, hz, near⟩ := Metric.mem_closure_iff.mp mem (r n / 2) (half_pos (pos n))
    let a : S := ⟨z, hz.1⟩
    have vb : (up(A) b, a) ∈ V := wall nb
    have nv := (ov.preimage (continuous_id.prodMk continuous_const)).mem_nhds vb
    have orig := ((neighborhoods A).2.2 b nb _).mp nv
    obtain ⟨c, hc, cc⟩ := (mem_closure_iff_nhds.mp mem) _ (inter_mem orig
      (ball_mem_nhds b (half_pos (pos n))))
    have cb : dist c b < r n / 2 := hc.2
    have cz : dist c z < r n := by linarith [dist_triangle c b z]
    exact disjoint_left.mp dj (cc.2 a cz) hc.1

private lemma metrizable_layers (F : ℕ → Set X) [MetrizableSpace X] (cl : ∀ n, IsClosed (F n)) :
    MetrizableSpace M(⋃ n, F n) := by
  let := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨_, m, hm, _⟩ := weighted_metric F cl
  rw [← hm]; let := m; infer_instance

/-- **A closed envelope detects separation of the diagonal from the wall.**

Let $S\subseteq A$ in a metrizable space $X$. In $X_A\times S$, use the Michael topology
on the first factor and the original subspace topology on the second. The diagonal over $S$
and the wall $(X\setminus A)\times S$ are disjoint closed sets. They have disjoint open
neighborhoods exactly when some countable union $H$ of originally closed sets satisfies
$S\subseteq H\subseteq A$. For a proper probe $S$ this tests this particular pair only.

Source: The marked-pair criterion is derived here. A. W. Miller,
[*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1), p. 3,
introduces the modification before Proposition 3; that proposition concerns metrizability. -/
theorem envelope [MetrizableSpace X] (A S : Set X) (sub : S ⊆ A) :
    (IsClosed diag(A,S) ∧ IsClosed wall(A,S) ∧ Disjoint diag(A,S) wall(A,S)) ∧
    (SeparatedNhds diag(A,S) wall(A,S) ↔
       ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S ⊆ ⋃ n, F n ∧ ⋃ n, F n ⊆ A) := by
  refine ⟨closed_pair A S sub, envelope_of_separation A S, ?_⟩
  rintro ⟨F, closed, lo, hi⟩; let H := ⋃ n, F n
  let := metrizable_layers F closed
  obtain ⟨dc, wc, dj⟩ := closed_pair H S lo
  have sep := normal_separation dc wc dj
  let forget : M(A) → M(H) := fun x ↦ up(H) x.ofTopology
  have cf : Continuous forget := ⟨fun _ op x hx n ↦ op x hx (fun h ↦ n (hi h))⟩
  have pre := sep.preimage (cf.prodMap (continuous_id (X := S)))
  exact pre.mono Subset.rfl (fun _ h ↦ fun z ↦ h (hi z))

/-- **Normality of $X_A\times A$ and metrizability of $X_A$.**

Let $X$ be metrizable, $A\subseteq X$, and $X_A$ the Michael modification of $X$ along $A$,
with the second factor $A$ carrying its subspace topology from $X$. The following are
equivalent: $X_A\times A$ is normal; the diagonal $\{(a,a):a\in A\}$ and the wall
$(X\setminus A)\times A$ have disjoint open neighborhoods in $X_A\times A$; $A$ is a
countable union of closed subsets of $X$; $X_A$ is metrizable.

Source: Metrizability versus the $F_\sigma$ condition is Proposition 3 of A. W. Miller,
[*On squares of spaces and $F_\sigma$-sets*](https://arxiv.org/pdf/math/0404421v1), p. 3,
attributed there to Engelking, Exercise 5.5.2. The diagonal and product equivalences are
derived here. -/
theorem full_probe [MetrizableSpace X] (A : Set X) :
    (NormalSpace (M(A) × A) ↔ SeparatedNhds diag(A,A) wall(A,A)) ∧
    (SeparatedNhds diag(A,A) wall(A,A) ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = A) ∧
    ((∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = A) ↔ MetrizableSpace M(A)) := by
  obtain ⟨⟨cd, cw, dj⟩, sep⟩ := envelope A A Subset.rfl
  have eq : SeparatedNhds diag(A,A) wall(A,A) ↔
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = A := by
    rw [sep]; constructor
    · rintro ⟨F, cl, lo, hi⟩; exact ⟨F, cl, hi.antisymm lo⟩
    · rintro ⟨F, cl, e⟩; exact ⟨F, cl, e.ge, e.le⟩
  have met : SeparatedNhds diag(A,A) wall(A,A) → MetrizableSpace M(A) := by
    intro s; obtain ⟨F, cl, e⟩ := eq.mp s; exact e ▸ metrizable_layers F cl
  exact ⟨⟨fun _ ↦ normal_separation cd cw dj, fun s ↦ by let := met s; infer_instance⟩, eq,
    ⟨fun h ↦ met (eq.mpr h), fun _ ↦ eq.mp (normal_separation cd cw dj)⟩⟩

end MichaelModification
