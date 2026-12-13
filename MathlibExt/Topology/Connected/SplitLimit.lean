/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.UnitInterval

/-! # Components and clopen neighborhoods in a space with a split limit fiber -/

public section
open Set Filter Topology OnePoint
namespace SplitLimit
variable {Y : Type*}

/-- **A sequence of slices with a prescribed limit fiber.**
Let $Y$ be a space and $B\subseteq Y$. In the product of the convergent sequence
$\mathbb N\cup\{\infty\}$ with $Y$, retain all points at finite heights and precisely the
points $(\infty,b)$ with $b\in B$ at infinity. Give this subset the subspace topology.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.37, p. 72. The exercise asks for an example, not this family of spaces. -/
@[expose]
def space (B : Set Y) : Set (OnePoint ℕ × Y) := {p | p.1 = ∞ → p.2 ∈ B}

variable [TopologicalSpace Y]

def height (B : Set Y) : C(space B, OnePoint ℕ) :=
  ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩

def slice (B : Set Y) (n : ℕ) : C(Y, space B) :=
  ⟨fun y => ⟨(n, y), fun h => (coe_ne_infty n h).elim⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

def rim (B : Set Y) : C(B, space B) :=
  ⟨fun b => ⟨(∞, b.val), fun _ => b.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

@[simp] lemma slice_val (B : Set Y) (n : ℕ) (y : Y) :
    (slice B n y).val = ((n : OnePoint ℕ), y) := by simp [slice]

@[simp] lemma rim_val (B : Set Y) (b : B) : (rim B b).val = (∞, b.val) := by simp [rim]

@[simp] lemma height_apply (B : Set Y) (p : space B) : height B p = p.val.1 := by simp [height]

private def sectionAt {B : Set Y} (b : B) : C(OnePoint ℕ, space B) :=
  ⟨fun t => ⟨(t, b.val), fun _ => b.property⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

lemma slice_tendsto {B : Set Y} (b : B) :
    Tendsto (fun n => slice B n b.val) atTop (𝓝 (rim B b)) :=
  (continuous_iff_from_nat (sectionAt b)).mp (sectionAt b).continuous

private lemma separate_heights (s t : OnePoint ℕ) (hne : s ≠ t) :
    ∃ V : Set (OnePoint ℕ), IsClopen V ∧ s ∈ V ∧ t ∉ V := by
  have finite_open (n : ℕ) : IsClopen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, by simpa using OnePoint.isOpenMap_coe _ (isOpen_discrete ({n} : Set ℕ))⟩
  cases s using OnePoint.rec with
  | coe n => exact ⟨_, finite_open n, rfl, hne.symm⟩
  | infty =>
    cases t using OnePoint.rec with
    | infty => exact (hne rfl).elim
    | coe n => exact ⟨_, (finite_open n).compl, infty_ne_coe n, fun h => h rfl⟩

private lemma height_eq_of_component {B : Set Y} {p q : space B} (hm : q ∈ connectedComponent p) :
    height B q = height B p := by
  by_contra ne
  obtain ⟨V, cl, hp, hq⟩ := separate_heights (height B p) (height B q) (Ne.symm ne)
  exact hq ((cl.preimage (height B).continuous).connectedComponent_subset hp hm)

lemma component_slice {B : Set Y} [PreconnectedSpace Y] (n : ℕ) (y : Y) :
    connectedComponent (slice B n y) = (height B) ⁻¹' {(n : OnePoint ℕ)} := by
  refine Subset.antisymm (fun _ h => height_eq_of_component h) ?_
  intro p hp; have eq : slice B n p.val.2 = p := Subtype.ext (Prod.ext (Eq.symm hp) rfl)
  exact (isPreconnected_range (slice B n).continuous).subset_connectedComponent (mem_range_self y)
    (eq ▸ mem_range_self p.val.2)

/-- **Components in the limit fiber are exactly the components of the retained subspace.**
In $(\mathbb N\times Y)\cup(\{\infty\}\times B)$ with the subspace topology from the convergent
sequence times $Y$, the component of $(\infty,b)$ is $\{\infty\}\times C_B(b)$ for every
$b\in B\subseteq Y$. Here $C_B(b)$ is the connected component in $B$ with its subspace topology.
No connectedness assumption on $Y$ is required.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.37, p. 72. -/
theorem component_rim {B : Set Y} (b : B) :
    connectedComponent (rim B b) = rim B '' connectedComponent b := by
  refine Subset.antisymm ?_ ((rim B).continuous.image_connectedComponent_subset b)
  let D := connectedComponent (rim B b)
  let snd (p : space B) := p.val.2
  have inc : snd '' D ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩; exact p.property (height_eq_of_component hp)
  have pc := isPreconnected_connectedComponent (x := rim B b) |>.image snd
    (continuous_snd.comp continuous_subtype_val).continuousOn
  have sub := pc.subset_connectedComponentIn (mem_image_of_mem snd mem_connectedComponent) inc
  change snd '' D ⊆ connectedComponentIn B b.val at sub
  rw [connectedComponentIn_eq_image b.property] at sub
  intro p hp; obtain ⟨c, hc, he⟩ := sub (mem_image_of_mem snd hp)
  exact ⟨c, hc, Subtype.ext (Prod.ext (height_eq_of_component hp).symm he)⟩

private lemma finite_sync {B : Set Y} [PreconnectedSpace Y] {U : Set (space B)} (hU : IsClopen U)
    (n : ℕ) (y z : Y) (hy : slice B n y ∈ U) : slice B n z ∈ U :=
  (isPreconnected_range (slice B n).continuous).subset_isClopen hU
    ⟨_, mem_range_self y, hy⟩ (mem_range_self z)

private lemma limit_sync {B : Set Y} [PreconnectedSpace Y] {U : Set (space B)} (hU : IsClopen U)
    (b c : B) (hb : rim B b ∈ U) : rim B c ∈ U := by
  have ev : ∀ᶠ n in atTop, slice B n b.val ∈ U := slice_tendsto b (hU.isOpen.mem_nhds hb)
  exact hU.isClosed.mem_of_tendsto (slice_tendsto c) (ev.mono fun n hn => finite_sync hU n _ _ hn)

/-- **Clopen sets of the split-limit space are exactly the clopen sets pulled back from height.**
Let $Y$ be connected and $B\subseteq Y$ nonempty. In the subspace
$(\mathbb N\times Y)\cup(\{\infty\}\times B)$ of $(\mathbb N\cup\{\infty\})\times Y$, with
$\mathbb N\cup\{\infty\}$ the convergent sequence, a set is clopen if and only if it is the
preimage of a clopen set under projection to the first coordinate.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.37, p. 72. -/
theorem clopen_iff {B : Set Y} [PreconnectedSpace Y] (hne : B.Nonempty) (U : Set (space B)) :
    IsClopen U ↔ ∃ V : Set (OnePoint ℕ), IsClopen V ∧ U = (height B) ⁻¹' V := by
  constructor
  · rintro h; obtain ⟨y, hy⟩ := hne; let b : B := ⟨y, hy⟩
    refine ⟨(sectionAt b) ⁻¹' U, h.preimage (sectionAt b).continuous, ?_⟩
    ext ⟨⟨t, z⟩, hz⟩; cases t using OnePoint.rec with
    | coe n => exact ⟨finite_sync h n z y, finite_sync h n y z⟩
    | infty => exact ⟨limit_sync h ⟨z, hz rfl⟩ b, limit_sync h b ⟨z, hz rfl⟩⟩
  · rintro ⟨V, hv, rfl⟩; exact hv.preimage (height B).continuous

/-- **The quasicomponents of the split-limit space are its full height fibers.**
Let $Y$ be connected and $B\subseteq Y$ nonempty. Give $(\mathbb N\times Y)\cup(\{\infty\}\times B)$
the subspace topology from the convergent sequence times $Y$. At every point, the intersection
of all clopen sets containing it is exactly its height fiber. In particular this intersection
at any $(\infty,b)$ is $\{\infty\}\times B$, whether or not $B$ is connected.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.37, p. 72. -/
lemma quasicomponent {B : Set Y} [PreconnectedSpace Y] (hne : B.Nonempty) (p : space B) :
    (⋂ U : {s : Set (space B) // IsClopen s ∧ p ∈ s}, (U.val : Set (space B))) =
      (height B) ⁻¹' {height B p} := by
  ext q; constructor
  · intro h; by_contra ne
    obtain ⟨V, hv, hp, hq⟩ := separate_heights (height B p) (height B q) (Ne.symm ne)
    exact hq (mem_iInter.mp h ⟨_, hv.preimage (height B).continuous, hp⟩)
  · intro eq; apply mem_iInter.mpr; intro U
    obtain ⟨V, _, he⟩ := (clopen_iff hne U.val).mp U.property.1
    have hp := U.property.2; rw [he] at hp ⊢
    change height B q ∈ V; rwa [show height B q = height B p from eq]

lemma component_classes_tendsto {B : Set Y} [PreconnectedSpace Y] (y : Y) (b : B) :
    Tendsto (fun n => ConnectedComponents.mk (slice B n y)) atTop
      (𝓝 (ConnectedComponents.mk (rim B b))) := by
  have lim := (ConnectedComponents.continuous_coe.tendsto (rim B b)).comp (slice_tendsto b)
  apply lim.congr; intro n; apply ConnectedComponents.coe_eq_coe'.mpr
  rw [component_slice]; rfl

/-- **Two singleton connected components can belong to the same quasicomponent.**
In the product of the convergent sequence $\mathbb N\cup\{\infty\}$ and the interval $[0,1]$,
keep every finite slice but only the two endpoints at infinity. This subspace is Hausdorff.
The points $(\infty,0)$ and $(\infty,1)$ are distinct singleton connected components, yet
every clopen set contains both or neither. The quotient by connected components is not Hausdorff.

Source: Finding two points in different components that no clopen set separates is posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§12, Problem 12.37, p. 72. The model and conclusion about the quotient are derived here. -/
theorem endpoint_example :
    let B : Set unitInterval := {0, 1}
    let p := rim B ⟨0, Or.inl rfl⟩
    let q := rim B ⟨1, Or.inr rfl⟩
    T2Space (space B) ∧ p ≠ q ∧ connectedComponent p = {p} ∧ connectedComponent q = {q} ∧
      (∀ U : Set (space B), IsClopen U → (p ∈ U ↔ q ∈ U)) ∧
      ¬ T2Space (ConnectedComponents (space B)) := by
  intro B p q
  let b : B := ⟨0, Or.inl rfl⟩
  let c : B := ⟨1, Or.inr rfl⟩
  have : Finite B := ((finite_singleton (1 : unitInterval)).insert 0).to_subtype
  have : WeaklyLocallyCompactSpace ℕ :=
    ⟨fun n => ⟨{n}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩⟩
  have : T4Space (OnePoint ℕ) := inferInstance
  have singleton (z : B) : connectedComponent (rim B z) = {rim B z} := by
    rw [component_rim, connectedComponent_eq_singleton, image_singleton]
  have ne : p ≠ q := fun e => (zero_ne_one : (0 : unitInterval) ≠ 1)
    (congrArg (fun t : space B => t.val.2) e)
  refine ⟨inferInstance, ne, singleton b, singleton c, fun U hU => ?_, ?_⟩
  · exact ⟨limit_sync hU b c, limit_sync hU c b⟩
  · intro h
    have e := tendsto_nhds_unique (component_classes_tendsto (0 : unitInterval) b)
      (component_classes_tendsto (0 : unitInterval) c)
    have hm := ConnectedComponents.coe_eq_coe'.mp e
    rw [singleton c] at hm; exact ne hm

end SplitLimit
