/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Constructions
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.Order.Filter.AtTopBot.Finset

/-! # Sequential closure and countable support in a binary product -/

public section
open Set Filter Topology
namespace CantorCubeSupport
variable {ι : Type*}

/-- **The countable-support part of a Cantor cube.**
For an index set $I$, take the product of copies of the discrete two-point space $\{0,1\}$.
Its countable-support part consists of the functions $x:I\to\{0,1\}$ for which the set of
indices where $x$ is one is countable. It carries the subspace topology of the product.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.18, p. 90. The exercise does not specify this space. -/
@[expose]
def countablePart (ι : Type*) : Set (ι → Bool) := {x | (x ⁻¹' {true}).Countable}

private lemma exhaust {S : Set ι} (hs : S.Countable) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ ∀ i ∈ S, ∃ n, i ∈ F n := by
  let K := hs.finiteExhaustion
  refine ⟨fun n => (K.finite n).toFinset, fun m n h i hi => ?_, fun i hi => ?_⟩
  · exact (K.finite n).mem_toFinset.mpr (K.mono h ((K.finite m).mem_toFinset.mp hi))
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (K.iUnion_eq.symm ▸ hi : i ∈ ⋃ n, K n)
    exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

private noncomputable def mask (x : ι → Bool) (F : Finset ι) (i : ι) : Bool := by
  classical exact if i ∈ F then x i else false

private lemma mask_finite (x : ι → Bool) (F : Finset ι) : ((mask x F) ⁻¹' {true}).Finite := by
  classical
  apply F.finite_toSet.subset; intro i hi; by_contra h
  change i ∉ F at h; change mask x F i = true at hi; simp [mask, h] at hi

lemma seqClosed_countablePart : IsSeqClosed (countablePart ι) := by
  intro u x hu lim
  change (x ⁻¹' {true}).Countable
  apply Set.Countable.mono _ (countable_iUnion (t := fun n => u n ⁻¹' {true}) hu)
  intro i hi
  have he : ∀ᶠ n in atTop, u n i = x i := (tendsto_pi_nhds.mp lim i) (isOpen_discrete _ |>.mem_nhds
    (show x i ∈ {x i} from rfl))
  obtain ⟨n, hn⟩ := he.exists
  exact mem_iUnion.mpr ⟨n, hn.trans hi⟩

/-- **Finite-support points are dense, but their sequential closure is the countable-support part.**
In the product $\{0,1\}^I$ of discrete two-point spaces, the points taking the value one at
only finitely many indices are dense. Their sequential closure, the set of limits of sequences
of such points, consists exactly of the points taking the value one at at most countably many
indices. There is no restriction on the index set $I$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.18, p. 90. -/
theorem closures (ι : Type*) :
    let A := {x : ι → Bool | (x ⁻¹' {true}).Finite}
    Dense A ∧ seqClosure A = countablePart ι := by
  classical
  intro A; constructor
  · intro x
    apply mem_closure_of_tendsto (f := mask x) (b := atTop) ?_ (.of_forall (mask_finite x))
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_nhds_of_eventually_eq; filter_upwards [eventually_finset_mem_atTop i] with F hi
    simp [mask, hi]
  · ext x; constructor
    · rintro ⟨u, hu, lim⟩; exact seqClosed_countablePart (fun n => (hu n).countable) lim
    · intro hx; obtain ⟨F, mono, cover⟩ := exhaust hx
      refine ⟨fun n => mask x (F n), fun n => mask_finite x _, tendsto_pi_nhds.mpr ?_⟩
      intro i; apply tendsto_nhds_of_eventually_eq
      cases eq : x i with
      | false => exact .of_forall fun n => by simp [mask, eq]
      | true =>
        obtain ⟨k, hk⟩ := cover i eq
        filter_upwards [eventually_ge_atTop k] with n hn; simp [mask, mono hn hk, eq]

/-- **The countable-support part of a Cantor cube is Fréchet–Urysohn.**
Let $S$ be the subspace of the product $\{0,1\}^I$ consisting of the points whose set of one
coordinates is countable; each factor is discrete. For every subset $A$ of $S$ and each point
of its closure in $S$, a sequence of points of $A$ converges to that point. This holds for
arbitrary $I$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.18, p. 90. The exercise does not assert this subspace result. -/
theorem frechetUrysohn (ι : Type*) : FrechetUrysohnSpace (countablePart ι) := by
  classical
  constructor; intro A x hx
  have pick (F : Finset ι) : ∃ y ∈ A, ∀ i ∈ F, (y : countablePart ι).val i = x.val i := by
    have hn : ∀ᶠ y : countablePart ι in 𝓝 x, ∀ i ∈ F, y.val i = x.val i := by
      apply (eventually_all_finset F).mpr; intro i _
      exact (((continuous_apply i).comp continuous_subtype_val).tendsto x)
        ((isOpen_discrete _).mem_nhds (show x.val i ∈ {x.val i} from rfl))
    exact ((mem_closure_iff_frequently.mp hx).and_eventually hn).exists
  choose y hy agree using pick
  choose cut mono covers using fun z : countablePart ι => exhaust z.property
  let F : ℕ → ℕ → Finset ι := fun n => Nat.rec (cut x)
    (fun k G j => G j ∪ cut (y (G k)) j) n
  let u (n : ℕ) := y (F n n)
  have step (n j : ℕ) : F (n + 1) j = F n j ∪ cut (u n) j := rfl
  have rows (j : ℕ) : Monotone (fun n => F n j) :=
    monotone_nat_of_le_succ fun n => Finset.subset_union_left
  have cols (n : ℕ) : Monotone (F n) := by
    induction n with
    | zero => exact mono x
    | succ n ih => exact fun a b hab => Finset.union_subset_union (ih hab) (mono (u n) hab)
  refine ⟨u, fun n => hy _, tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => (u n).val) atTop (𝓝 x.val)
  apply tendsto_pi_nhds.mpr; intro i; apply tendsto_nhds_of_eventually_eq
  change ∀ᶠ n : ℕ in atTop, (u n).val i = x.val i
  rcases Classical.em (∃ k j : ℕ, i ∈ F k j) with hseen | hseen
  · obtain ⟨k, j, h⟩ := hseen
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop j] with n hk hj
    exact agree _ i ((cols n hj) ((rows j hk) h))
  · have hzero : x.val i = false := by
      cases e : x.val i with
      | false => rfl
      | true => obtain ⟨j, hj⟩ := covers x i e; exact (hseen ⟨0, j, hj⟩).elim
    apply Eventually.of_forall; intro n; rw [hzero]
    cases e : (u n).val i with
    | false => rfl
    | true =>
      obtain ⟨j, hj⟩ := covers (u n) i e
      exact (hseen ⟨n + 1, j, step n j ▸ Finset.mem_union_right _ hj⟩).elim

/-- **Uncountable support gives a sequentially continuous discontinuous map from a Cantor cube.**
On the product $\{0,1\}^I$ with $I$ uncountable and discrete factors, send a point to true
if its set of one coordinates is uncountable and to false otherwise. Give the target the
Sierpiński topology in which the true singleton is open. This map preserves limits of
convergent sequences but is not continuous at the all-ones point.

Source: Constructing a discontinuous sequentially continuous map is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§16, Problem 16.18, p. 90. The cube example and its support description are derived here. -/
theorem detector (ι : Type*) [Uncountable ι] :
    SeqContinuous (fun x : ι → Bool => x ∉ countablePart ι) ∧
      ¬ ContinuousAt (fun x : ι → Bool => x ∉ countablePart ι) (fun _ => true) := by
  constructor
  · intro u x lim; apply tendsto_nhds_Prop.mpr; intro hx
    change ∀ᶠ n in atTop, u n ∉ countablePart ι
    by_contra h
    have hf : ∃ᶠ n in atTop, u n ∈ countablePart ι := h
    obtain ⟨φ, inc, hφ⟩ := extraction_of_frequently_atTop hf
    exact hx (seqClosed_countablePart hφ (lim.comp inc.tendsto_atTop))
  · intro hc
    have htop : (fun _ : ι => true) ∉ countablePart ι := by
      simpa [countablePart] using (not_countable_univ_iff.mpr (inferInstance : Uncountable ι))
    have hn := (tendsto_nhds_Prop.mp hc) htop
    obtain ⟨x, hfin, hout⟩ := (((closures ι).1).inter_nhds_nonempty hn)
    exact hout hfin.countable

end CantorCubeSupport
