/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import MathlibExt.Probability.Configuration.ProductMeasure

/-!
# Independent branch choices at finite binary addresses

The sample space is one Bool choice per finite binary address
(`true` = branch, `false` = leaf), with independent Bernoulli(p)
choices at every address under `Measure.infinitePi`. Finite-address
cylinder probabilities are finite products, and prefix shifts reindex
to the subtree below a prefix.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Language.BinaryTreeAddressLaw

/-! ## the coordinate law and the address law -/

/-- **Configurations of branch choices at binary addresses.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. The space $\Omega$ is just this function type; it carries no tree or process
structure. -/
abbrev Ω : Type :=
  List Bool → Bool

/-- **Bernoulli law on one branch choice.**
For a real number $p$ with $0 \le p \le 1$, the Bernoulli($p$) measure on the two Booleans gives
mass $p$ to true (the node branches) and mass $1 - p$ to false (the node is a leaf). The bounds
$0 \le p$ and $p \le 1$ are arguments of the definition. -/
noncomputable def bernoulliBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  StatMech.bernoulliMeasure (ENNReal.toNNReal (ENNReal.ofReal p))
    (Real.toNNReal_le_one.mpr hp1)

/-- **Independent branch-choice law on binary addresses.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, the branch-choice law $\mu_p$ is
the product measure on $\Omega$ under which the choices at different addresses are independent and
each address branches with probability $p$ and is a leaf with probability $1 - p$. The bounds on $p$
are arguments of the definition. -/
noncomputable def law (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Ω :=
  StatMech.bernoulliProductMeasure (E := List Bool)
    (ENNReal.toNNReal (ENNReal.ofReal p))
    (Real.toNNReal_le_one.mpr hp1)

/-- **The branch-choice Bernoulli law is the unit-interval Bernoulli measure.**
For a real number $p$ with $0 \le p \le 1$, the Bernoulli($p$) measure on one branch choice equals
the Bernoulli measure with parameter $p$, viewed as an element of the unit interval, that puts mass
$p$ on true and $1 - p$ on false. -/
theorem bernoulliBool_eq_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 = ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩ := by
  unfold bernoulliBool StatMech.bernoulliMeasure
  congr 1
  apply Subtype.ext
  show (ENNReal.ofReal p).toReal = p
  rw [ENNReal.toReal_ofReal hp0]

/-- **Branch-choice law is a product of Bernoulli laws.**
For $0 \le p \le 1$, the independent branch-choice law on functions from binary addresses (finite
lists of bits) to $\{\text{true}, \text{false}\}$ equals the infinite product, over all addresses,
of the Bernoulli law with mass $p$ on true and $1 - p$ on false. -/
theorem law_eq_infinitePi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    law p hp0 hp1 = Measure.infinitePi (fun _ : List Bool => bernoulliBool p hp0 hp1) := by
  unfold law StatMech.bernoulliProductMeasure bernoulliBool
  rfl

theorem bernoulliBool_isProbabilityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBool p hp0 hp1) := by
  rw [bernoulliBool_eq_bernoulliMeasure hp0 hp1]
  infer_instance

/-- **A branch has Bernoulli mass p.**
For a real number $p$ with $0 \le p \le 1$, the Bernoulli($p$) measure on one branch choice gives
the singleton $\{\mathrm{true}\}$ mass $p$. -/
theorem bernoulliBool_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 {true} = ENNReal.ofReal p := by
  unfold bernoulliBool
  exact StatMech.bernoulliMeasure_apply_true p.toNNReal (Real.toNNReal_le_one.mpr hp1)

theorem bernoulliBool_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBool p hp0 hp1 {false} = ENNReal.ofReal (1 - p) := by
  have h0 : (0 : ℝ) ≤ 1 - p := by linarith
  rw [bernoulliBool_eq_bernoulliMeasure hp0 hp1,
    ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, ite_false, ite_true]
  exact (ENNReal.ofReal_eq_coe_nnreal h0).symm

theorem law_isProbabilityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (law p hp0 hp1) := by
  haveI : ∀ _ : List Bool, IsProbabilityMeasure (bernoulliBool p hp0 hp1) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  rw [law_eq_infinitePi hp0 hp1]
  infer_instance

/-- **Each address coordinate has the Bernoulli law.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. For every address $a$, the image of $\mu_p$ under the coordinate map
$\omega \mapsto \omega(a)$ is $\beta_p$. -/
theorem law_map_eval {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : List Bool) :
    (law p hp0 hp1).map (fun ω : Ω => ω a) = bernoulliBool p hp0 hp1 := by
  have hInst : ∀ i : List Bool, IsProbabilityMeasure ((fun _ : List Bool => bernoulliBool p hp0 hp1) i) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  rw [law_eq_infinitePi hp0 hp1]
  exact @Measure.infinitePi_map_eval (List Bool) (fun _ => Bool) _ (fun _ => bernoulliBool p hp0 hp1) hInst a

/-- **The branch-choice law is a Bernoulli product measure.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, the branch-choice law $\mu_p$
equals the Bernoulli product measure on configurations indexed by binary addresses with parameter
$p$. -/
theorem law_eq_bernoulliProductMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    law p hp0 hp1 = StatMech.bernoulliProductMeasure (E := List Bool)
      (ENNReal.toNNReal (ENNReal.ofReal p))
      (Real.toNNReal_le_one.mpr hp1) := by
  rfl

/-! ## finite-address cylinders and their masses -/

/-- **Finite-address cylinder events.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a finite set $s$ of addresses and an assignment $t$ of a Boolean to
every address, the cylinder $C(s, t)$ is the set of $\omega \in \Omega$ with $\omega(a) = t(a)$ for
every $a \in s$. Addresses outside $s$ are unrestricted, including the descendants of addresses that
$t$ marks as leaves. -/
def cylinder (s : Finset (List Bool)) (t : List Bool → Bool) : Set Ω :=
  {ω : Ω | ∀ a ∈ s, ω a = t a}

/-- **Product mass of a cylinder.**
For a real number $p$, a finite set $s$ of binary addresses and an assignment $t$ of a Boolean to
every address, the cylinder mass is the product $\prod_{a \in s} m(a)$ in $[0, \infty]$, where
$m(a)$ is $p$ when $t(a)$ is true and $1 - p$ when $t(a)$ is false, each converted to an extended
nonnegative real (a negative value becomes $0$). -/
noncomputable def cylinder_mass (p : ℝ) (s : Finset (List Bool)) (t : List Bool → Bool) :
    ℝ≥0∞ :=
  ∏ a ∈ s, (if t a then ENNReal.ofReal p else ENNReal.ofReal (1 - p))

theorem mem_cylinder {s : Finset (List Bool)} {t : List Bool → Bool} {ω : Ω} :
    ω ∈ cylinder s t ↔ ∀ a ∈ s, ω a = t a := by
  rfl

/-- **Probability of a finite product event.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. Let $s$ be a finite set of addresses and let $T$ assign to every address a set of
Booleans, measurable for each $a \in s$. Then the set of $\omega$ with $\omega(a) \in T(a)$ for all
$a \in s$ has $\mu_p$-measure $\prod_{a \in s} \beta_p(T(a))$. -/
theorem law_pi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset (List Bool))
    (T : List Bool → Set Bool) (hT : ∀ a ∈ s, MeasurableSet (T a)) :
    law p hp0 hp1 ((s : Set (List Bool)).pi T) = ∏ a ∈ s, bernoulliBool p hp0 hp1 (T a) := by
  have hInst : ∀ i : List Bool, IsProbabilityMeasure ((fun _ : List Bool => bernoulliBool p hp0 hp1) i) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  rw [law_eq_infinitePi hp0 hp1]
  exact @Measure.infinitePi_pi (List Bool) (fun _ => Bool) _ (fun _ => bernoulliBool p hp0 hp1) hInst s T hT

/-- **Probability of a measurable cylinder.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. Let $s$ be a finite set of addresses and $S$ a measurable set of maps from $s$ to the
Booleans. The set of $\omega$ whose restriction to $s$ lies in $S$ has $\mu_p$-measure equal to the
measure of $S$ under the product over $s$ of copies of $\beta_p$. -/
theorem law_mathlib_cylinder {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset (List Bool)) {S : Set (∀ _ : s, Bool)} (hS : MeasurableSet S) :
    law p hp0 hp1 (MeasureTheory.cylinder s S) =
      Measure.pi (fun _ : s => bernoulliBool p hp0 hp1) S := by
  have hInst : ∀ i : List Bool, IsProbabilityMeasure ((fun _ : List Bool => bernoulliBool p hp0 hp1) i) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  rw [law_eq_infinitePi hp0 hp1]
  exact @Measure.infinitePi_cylinder (List Bool) (fun _ => Bool) _ (fun _ => bernoulliBool p hp0 hp1) hInst s S hS

/-- **Probability of a cylinder under the binary-tree address law.**
For $0 \le p \le 1$, a finite set $s$ of binary addresses and an assignment $t$ of a bit to each
address, the law of independent Bernoulli($p$) bits indexed by binary addresses gives the cylinder
$\{\omega : \omega(a) = t(a) \text{ for } a \in s\}$ probability $\prod_{a \in s} q_a$, where $q_a =
p$ if $t(a)$ is true and $q_a = 1 - p$ otherwise. -/
theorem law_cylinder {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset (List Bool)) (t : List Bool → Bool) :
    law p hp0 hp1 (cylinder s t) = cylinder_mass p s t := by
  have hcyl : cylinder s t = (s : Set (List Bool)).pi (fun a => ({t a} : Set Bool)) := by
    ext ω
    simp [cylinder, Set.pi, Set.mem_singleton_iff]
  rw [hcyl, law_pi hp0 hp1 s _ (fun a _ => measurableSet_singleton _)]
  unfold cylinder_mass
  apply Finset.prod_congr rfl
  intro a _
  cases t a
  · simp [bernoulliBool_apply_false]
  · simp [bernoulliBool_apply_true]

/-- **The cylinder mass is a product of Bernoulli masses.**
For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the Bernoulli($p$) measure on the two
Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be the product measure on $\Omega$
under which the coordinates $\omega(a)$ are independent with law $\beta_p$. For a finite set $s$ of
addresses and an assignment $t$ of a Boolean to every address, the cylinder mass of $s$ and $t$ with
parameter $p$ equals $\prod_{a \in s} \beta_p(\{t(a)\})$. -/
theorem cylinder_mass_eq_prod {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset (List Bool)) (t : List Bool → Bool) :
    cylinder_mass p s t = ∏ a ∈ s, bernoulliBool p hp0 hp1 {t a} := by
  unfold cylinder_mass
  apply Finset.prod_congr rfl
  intro a _
  cases t a
  · simp [bernoulliBool_apply_false]
  · simp [bernoulliBool_apply_true]

theorem cylinder_empty (t : List Bool → Bool) :
    cylinder ∅ t = Set.univ := by
  ext ω
  simp [cylinder]

theorem law_cylinder_empty {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : List Bool → Bool) :
    law p hp0 hp1 (cylinder ∅ t) = 1 := by
  have h : IsProbabilityMeasure (law p hp0 hp1) := law_isProbabilityMeasure hp0 hp1
  rw [cylinder_empty, @measure_univ Ω _ (law p hp0 hp1) h]

theorem cylinder_mass_insert {p : ℝ} {a : List Bool} {s : Finset (List Bool)}
    (ha : a ∉ s) (t : List Bool → Bool) :
    cylinder_mass p (insert a s) t =
      (if t a then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) * cylinder_mass p s t := by
  simp [cylinder_mass, Finset.prod_insert ha]

theorem cylinder_mass_singleton {p : ℝ} (a : List Bool) (t : List Bool → Bool) :
    cylinder_mass p {a} t =
      (if t a then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
  simp [cylinder_mass]

/-! ## root choice, left/right cylinders, boundary probabilities -/

/-- **Branch event at an address.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For an address $a$, the branch event at $a$ is the set of
$\omega \in \Omega$ with $\omega(a) = \mathrm{true}$. -/
def branchAt (a : List Bool) : Set Ω :=
  {ω : Ω | ω a = true}

/-- **Leaf event at an address.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For an address $a$, the leaf event at $a$ is the set of $\omega \in \Omega$
with $\omega(a) = \mathrm{false}$. -/
def leafAt (a : List Bool) : Set Ω :=
  {ω : Ω | ω a = false}

theorem measurableSet_cylinder (s : Finset (List Bool)) (t : List Bool → Bool) :
    MeasurableSet (cylinder s t) := by
  have h : cylinder s t = ⋂ a ∈ s, {ω : Ω | ω a = t a} := by
    ext ω
    simp [cylinder]
  rw [h]
  exact MeasurableSet.biInter (Finset.countable_toSet s) (fun a _ =>
    measurableSet_eq_fun (measurable_pi_apply a) measurable_const)

theorem branchAt_eq_cylinder (a : List Bool) :
    branchAt a = cylinder {a} (fun _ => true) := by
  ext ω
  simp [branchAt, cylinder]

theorem leafAt_eq_cylinder (a : List Bool) :
    leafAt a = cylinder {a} (fun _ => false) := by
  ext ω
  simp [leafAt, cylinder]

theorem measurableSet_branchAt (a : List Bool) : MeasurableSet (branchAt a) := by
  rw [branchAt_eq_cylinder]
  exact measurableSet_cylinder {a} (fun _ => true)

theorem measurableSet_leafAt (a : List Bool) : MeasurableSet (leafAt a) := by
  rw [leafAt_eq_cylinder]
  exact measurableSet_cylinder {a} (fun _ => false)

/-- **The root branches with probability p.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. The root, the empty address, branches with $\mu_p$-probability $p$. -/
theorem law_root_branch {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    law p hp0 hp1 (branchAt []) = ENNReal.ofReal p := by
  rw [branchAt_eq_cylinder, law_cylinder hp0 hp1, cylinder_mass_singleton]
  simp

/-- **The root is a leaf with probability 1 − p.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. The root, the empty address, is a leaf with $\mu_p$-probability $1 - p$. -/
theorem law_root_leaf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    law p hp0 hp1 (leafAt []) = ENNReal.ofReal (1 - p) := by
  rw [leafAt_eq_cylinder, law_cylinder hp0 hp1, cylinder_mass_singleton]
  simp

/-- **Cylinders that disagree at an address are disjoint.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a finite set $s$ of addresses and an assignment $t$, let $C(s, t)$ be
the set of $\omega$ with $\omega(a) = t(a)$ for all $a \in s$. If $a \in s$ and $t_1(a) \ne t_2(a)$,
then $C(s, t_1)$ and $C(s, t_2)$ are disjoint. -/
theorem cylinder_disjoint_of_ne {s : Finset (List Bool)} {t₁ t₂ : List Bool → Bool}
    {a : List Bool} (ha : a ∈ s) (h : t₁ a ≠ t₂ a) :
    Disjoint (cylinder s t₁) (cylinder s t₂) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp [cylinder] at h1 h2
  have h1a := h1 a ha
  have h2a := h2 a ha
  exact h (h1a.symm.trans h2a)

/-- **Branch and leaf events at one address are disjoint.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For every address $a$, the event $\{\omega : \omega(a) = \mathrm{true}\}$
that $a$ branches and the event $\{\omega : \omega(a) = \mathrm{false}\}$ that $a$ is a leaf are
disjoint. -/
theorem branchAt_disjoint_leafAt (a : List Bool) :
    Disjoint (branchAt a) (leafAt a) := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp [branchAt, leafAt] at h1 h2
  rw [h1] at h2
  simp at h2

/-- **The two choices at the left child of the root are disjoint.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. The event that the left child of the root, the address $[\mathrm{false}]$,
branches and the event that it is a leaf, each written as a cylinder on the single address
$[\mathrm{false}]$, are disjoint. -/
theorem disjoint_left_cylinders :
    Disjoint (cylinder {[false]} (fun _ => true)) (cylinder {[false]} (fun _ => false)) := by
  exact cylinder_disjoint_of_ne (Finset.mem_singleton_self _) (by simp)

/-- **The two choices at the right child of the root are disjoint.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. The event that the right child of the root, the address $[\mathrm{true}]$,
branches and the event that it is a leaf, each written as a cylinder on the single address
$[\mathrm{true}]$, are disjoint. -/
theorem disjoint_right_cylinders :
    Disjoint (cylinder {[true]} (fun _ => true)) (cylinder {[true]} (fun _ => false)) := by
  exact cylinder_disjoint_of_ne (Finset.mem_singleton_self _) (by simp)

/-- **The Bernoulli law with parameter 0 is the point mass at a leaf.**
The Bernoulli($0$) measure on one branch choice is the Dirac measure at false: with parameter $0$
the node is a leaf with probability $1$. -/
theorem bernoulliBool_zero :
    bernoulliBool 0 le_rfl zero_le_one = Measure.dirac false := by
  rw [bernoulliBool_eq_bernoulliMeasure]
  rw [show (⟨0, le_rfl, zero_le_one⟩ : unitInterval) = 0 from Subtype.ext rfl]
  simp [ProbabilityTheory.bernoulliMeasure]

theorem bernoulliBool_one :
    bernoulliBool 1 zero_le_one le_rfl = Measure.dirac true := by
  rw [bernoulliBool_eq_bernoulliMeasure]
  rw [show (⟨1, zero_le_one, le_rfl⟩ : unitInterval) = 1 from Subtype.ext rfl]
  simp [ProbabilityTheory.bernoulliMeasure]

/-- **With p = 0 the root is almost surely a leaf.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. Under the branch-choice law $\mu_0$ with parameter $0$, the root (the empty
address) is a leaf with probability $1$ and branches with probability $0$. -/
theorem law_zero_root :
    law 0 le_rfl zero_le_one (leafAt []) = 1 ∧ law 0 le_rfl zero_le_one (branchAt []) = 0 := by
  have hleaf := law_root_leaf (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hbranch := law_root_branch (show (0 : ℝ) ≤ 0 from le_rfl) (show (0 : ℝ) ≤ 1 from zero_le_one)
  constructor
  · rw [hleaf]
    norm_num
  · rw [hbranch]
    simp

/-- **With p = 1 the root almost surely branches.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. Under the branch-choice law $\mu_1$ with parameter $1$, the root (the empty
address) branches with probability $1$ and is a leaf with probability $0$. -/
theorem law_one_root :
    law 1 zero_le_one le_rfl (branchAt []) = 1 ∧ law 1 zero_le_one le_rfl (leafAt []) = 0 := by
  have hbranch := law_root_branch (show (0 : ℝ) ≤ 1 from zero_le_one) (show (1 : ℝ) ≤ 1 from le_rfl)
  have hleaf := law_root_leaf (show (0 : ℝ) ≤ 1 from zero_le_one) (show (1 : ℝ) ≤ 1 from le_rfl)
  constructor
  · rw [hbranch]
    simp
  · rw [hleaf]
    norm_num

/-! ## exact prefix shifts

The subtree below prefix `u` is read by prepending the prefix in the
address: `(shift u ω) a = ω (u ++ a)`. These are the exact shifts the
grammar consumer (termination-depth leaf) inverts: its successor event
is the root-leaf event union the root-branch event intersected with the
inverse images of the depth event under `shiftLeft` and `shiftRight`. -/

/-- **Shifting a configuration to the subtree below an address.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For an address $u$ and $\omega \in \Omega$, the shift of $\omega$ by $u$ is
the configuration $a \mapsto \omega(u \cdot a)$: it reads the choices in the subtree below $u$. -/
def shift (u : List Bool) (ω : Ω) : Ω :=
  fun a => ω (u ++ a)

/-- **Shifting a configuration to the left subtree.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. The left shift of $\omega \in \Omega$ is its shift by the address
$[\mathrm{false}]$, the configuration $a \mapsto \omega([\mathrm{false}] \cdot a)$ of the left
subtree of the root. -/
def shiftLeft (ω : Ω) : Ω :=
  shift [false] ω

/-- **Shifting a configuration to the right subtree.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. The right shift of $\omega \in \Omega$ is its shift by the address
$[\mathrm{true}]$, the configuration $a \mapsto \omega([\mathrm{true}] \cdot a)$ of the right
subtree of the root. -/
def shiftRight (ω : Ω) : Ω :=
  shift [true] ω

theorem shift_apply (u : List Bool) (ω : Ω) (a : List Bool) :
    shift u ω a = ω (u ++ a) := by
  rfl

theorem shift_nil (ω : Ω) :
    shift [] ω = ω := by
  rfl

/-- **Shifting by a concatenated address.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. Write $\sigma_u \omega$ for the configuration $a \mapsto \omega(u \cdot a)$.
For all addresses $u, v$ and every $\omega$,
$\sigma_{u \cdot v}\, \omega = \sigma_v(\sigma_u \omega)$: shifting by $u \cdot v$ is shifting by
$u$ and then by $v$. -/
theorem shift_append (u v : List Bool) (ω : Ω) :
    shift (u ++ v) ω = shift v (shift u ω) := by
  funext a
  simp [shift, List.append_assoc]

theorem shiftLeft_apply (ω : Ω) (a : List Bool) :
    shiftLeft ω a = ω (false :: a) := by
  rfl

theorem shiftRight_apply (ω : Ω) (a : List Bool) :
    shiftRight ω a = ω (true :: a) := by
  rfl

theorem measurable_shift (u : List Bool) :
    Measurable (shift u) := by
  apply Measurable.of_eval
  intro a
  simp only [shift]
  exact measurable_pi_apply _

/-- **Preimage of a branch event under a shift.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. Write $\sigma_u \omega$ for the configuration $a \mapsto \omega(u \cdot a)$.
For all addresses $u$ and $a$, the set of $\omega$ such that $\sigma_u \omega$ branches at $a$ is
the set of $\omega$ that branch at $u \cdot a$. -/
theorem shift_preimage_branchAt (u a : List Bool) :
    shift u ⁻¹' branchAt a = branchAt (u ++ a) := by
  ext ω
  simp [shift, branchAt]

theorem shift_preimage_leafAt (u a : List Bool) :
    shift u ⁻¹' leafAt a = leafAt (u ++ a) := by
  ext ω
  simp [shift, leafAt]

theorem shiftLeft_preimage_branchAt (a : List Bool) :
    shiftLeft ⁻¹' branchAt a = branchAt (false :: a) := by
  ext ω
  simp [shiftLeft, shift, branchAt]

theorem shiftRight_preimage_branchAt (a : List Bool) :
    shiftRight ⁻¹' branchAt a = branchAt (true :: a) := by
  ext ω
  simp [shiftRight, shift, branchAt]

/-- **Preimage of a cylinder under a shift.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. Write $\sigma_u \omega$ for the configuration $a \mapsto \omega(u \cdot a)$,
and $C(s, t)$ for the set of $\omega$ with $\omega(a) = t(a)$ for all $a \in s$. For an address $u$,
a finite set $s$ of addresses and an assignment $t$, the set of $\omega$ with
$\sigma_u \omega \in C(s, t)$ is $\{\omega : \omega(u \cdot a) = t(a) \text{ for all } a \in s\}$.
-/
theorem shift_preimage_cylinder (u : List Bool) (s : Finset (List Bool))
    (t : List Bool → Bool) :
    shift u ⁻¹' cylinder s t = {ω : Ω | ∀ a ∈ s, ω (u ++ a) = t a} := by
  rfl

/-- **Shifts preserve the branch-choice law.**
Let $\Omega$ be the space of all maps $\omega$ from finite binary addresses (lists of Booleans) to
$\{\mathrm{true}, \mathrm{false}\}$; $\omega(a) = \mathrm{true}$ means that the node at address $a$
branches and $\omega(a) = \mathrm{false}$ that it is a leaf. For addresses $u$ and $a$, $u \cdot a$
is their concatenation. For a real number $p$ with $0 \le p \le 1$, let $\beta_p$ be the
Bernoulli($p$) measure on the two Booleans (mass $p$ on true, $1 - p$ on false) and let $\mu_p$ be
the product measure on $\Omega$ under which the coordinates $\omega(a)$ are independent with law
$\beta_p$. For every address $u$, the image of $\mu_p$ under the shift
$\omega \mapsto (a \mapsto \omega(u \cdot a))$ is $\mu_p$ itself. -/
theorem map_shift_law {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : List Bool) :
    (law p hp0 hp1).map (shift u) = law p hp0 hp1 := by
  haveI : ∀ i : List Bool, IsProbabilityMeasure ((fun _ : List Bool => bernoulliBool p hp0 hp1) i) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  haveI : ∀ i : List Bool,
      IsProbabilityMeasure ((fun _ : List Bool => bernoulliBool p hp0 hp1) (u ++ i)) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  haveI : ∀ i : List Bool, IsProbabilityMeasure (bernoulliBool p hp0 hp1) :=
    fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1
  have h := @MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj (List Bool) (List Bool)
    (fun _ => Bool) (fun _ => inferInstance) (fun _ : List Bool => bernoulliBool p hp0 hp1)
    (fun _ => bernoulliBool_isProbabilityMeasure hp0 hp1) (fun a : List Bool => u ++ a)
    (List.append_right_injective u)
  rw [law_eq_infinitePi hp0 hp1]
  show Measure.map (fun ω i => ω (u ++ i))
      (Measure.infinitePi fun _ : List Bool => bernoulliBool p hp0 hp1) =
    Measure.infinitePi fun _ : List Bool => bernoulliBool p hp0 hp1
  exact h

theorem law_shift_preimage {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : List Bool)
    {E : Set Ω} (hE : MeasurableSet E) :
    law p hp0 hp1 (shift u ⁻¹' E) = law p hp0 hp1 E := by
  rw [← Measure.map_apply (measurable_shift u) hE, map_shift_law hp0 hp1 u]

end Cslib.Language.BinaryTreeAddressLaw
