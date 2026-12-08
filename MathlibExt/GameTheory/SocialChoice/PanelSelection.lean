/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.WithBot
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Panel selection instances, selection algorithms and leximin optimality

A panel selection instance has a finite pool of people, a panel size `k`, a finite set of
features, the set `N_f` of people having each feature `f`, and a lower and an upper quota `ℓ_f`
and `u_f` for each feature; a panel is a set of `k` people that meets every quota, and an
instance is required to have at least one panel. A selection algorithm outputs a random panel on
every instance. The selection probability of a person is the probability that the person is on
that panel, and the probability allocation maps each person to their selection probability. A
fairness measure scores the probability allocations of each instance in `ℝ ∪ {-∞}`, and the
leximin order compares two probability allocations through their vectors of selection
probabilities sorted in increasing order.

## Main definitions

* `PanelInstance Person Feature`: a panel selection instance with pool `Person` and features
  `Feature`.
* `PanelInstance.IsPanel` and `PanelInstance.Panel`: the panels of an instance.
* `SelectionAlgorithm`, `selectionProbability` and `IsProbabilityAllocation`: selection
  algorithms, given by their output distributions; selection probabilities; and the probability
  allocations of an instance.
* `FairnessMeasure` and `IsOptimal`: fairness measures and optimal selection algorithms.
* `sortedAllocation`, `LeximinLE` and `IsLeximinOptimal`: the leximin order and leximin-optimal
  probability allocations.

## Conventions

The pool of an instance is the finite type `Person`, so `n = Fintype.card Person`, and its
features form the finite type `Feature`. Selection algorithms, fairness measures and optimality
quantify over every instance with pool `Person` and features `Feature`; the source's
quantification over all instances corresponds to taking these definitions for every pair of
finite types. A selection algorithm is represented by its output distributions, one for each
instance. The value `-∞` of a fairness measure is the bottom element `⊥` of `WithBot ℝ`.

## References

* B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting
  citizens' assemblies", Nature 596 (2021) 548–552: "Algorithmic framework" ("Definitions") and
  "Deployable selection algorithm"; Supplementary Information, Sections 1, 2 and 9.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PanelSelection

open Finset

/-! ### Instances and panels -/

/-- **Panel selection instance.** A panel selection instance with pool `Person` and features
`Feature`, both finite types, consists of a panel size `k`, the set `N_f ⊆ Person` of the people
having feature `f` (`featureSet f`) for each feature `f`, and a lower quota `ℓ_f` (`lower f`) and
an upper quota `u_f` (`upper f`), natural numbers, for each feature `f`. It is required to have
at least one panel: a set `P` of `k` people with `ℓ_f ≤ |P ∩ N_f| ≤ u_f` for every feature `f`.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article), where the pool is
`N = {1, …, n}`. -/
structure PanelInstance (Person Feature : Type*) [DecidableEq Person] where
  /-- The panel size `k`. -/
  k : ℕ
  /-- The set `N_f` of the people having feature `f`. -/
  featureSet : Feature → Finset Person
  /-- The lower quota `ℓ_f` of feature `f`. -/
  lower : Feature → ℕ
  /-- The upper quota `u_f` of feature `f`. -/
  upper : Feature → ℕ
  /-- The instance has at least one panel. -/
  exists_panel : ∃ P : Finset Person, #P = k ∧
    ∀ f, lower f ≤ #(P ∩ featureSet f) ∧ #(P ∩ featureSet f) ≤ upper f

namespace PanelInstance

variable {Person Feature : Type*} [DecidableEq Person]

/-- **Panel.** A panel of a panel selection instance `I` is a set `P` of people with `|P| = k`
that is quota-compliant: `ℓ_f ≤ |P ∩ N_f| ≤ u_f` for every feature `f`.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
def IsPanel (I : PanelInstance Person Feature) (P : Finset Person) : Prop :=
  #P = I.k ∧ ∀ f, I.lower f ≤ #(P ∩ I.featureSet f) ∧ #(P ∩ I.featureSet f) ≤ I.upper f

-- The panels of `I`, as a type.
abbrev Panel (I : PanelInstance Person Feature) : Type _ :=
  {P : Finset Person // I.IsPanel P}

instance [Fintype Feature] (I : PanelInstance Person Feature) : DecidablePred I.IsPanel :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

-- An instance has at least one panel.
theorem exists_isPanel (I : PanelInstance Person Feature) : ∃ P, I.IsPanel P :=
  I.exists_panel

instance (I : PanelInstance Person Feature) : Nonempty I.Panel :=
  let ⟨P, hP⟩ := I.exists_isPanel
  ⟨⟨P, hP⟩⟩

end PanelInstance

open PanelInstance

variable {Person Feature : Type*} [Fintype Person] [DecidableEq Person] [Fintype Feature]

/-! ### Selection algorithms and probability allocations -/

/-- **Selection algorithm.** A selection algorithm outputs a random panel on every instance; it is
represented by its output distributions: for every panel selection instance `I` with pool
`Person` and features `Feature`, a probability distribution `A I` on the panels of `I`, the
distribution of the panel that the algorithm outputs on `I`. The source's selection algorithms
take every instance as input; here they take every instance with pool `Person` and features
`Feature`, one pair of finite types at a time.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
def SelectionAlgorithm (Person Feature : Type*) [DecidableEq Person] : Type _ :=
  (I : PanelInstance Person Feature) → PMF I.Panel

/-- **Selection probability.** For a probability distribution `D` on the panels of a panel
selection instance, the selection probability of a person `i` is the probability that `i`
belongs to a panel drawn from `D`. For a selection algorithm `A` and an instance `I`, the
selection probability of `i` is `selectionProbability (A I) i`, and the map
`i ↦ selectionProbability (A I) i` is the probability allocation of `A` on `I`.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
noncomputable def selectionProbability {I : PanelInstance Person Feature} (D : PMF I.Panel)
    (i : Person) : ℝ :=
  (D.toOuterMeasure {P | i ∈ (P : Finset Person)}).toReal

/-- **Probability allocation.** A function `p : Person → ℝ` is a probability allocation of a panel
selection instance `I` if it maps each person to their selection probability under some
probability distribution on the panels of `I`. The output distribution `A I` of a selection
algorithm `A` is such a distribution, with probability allocation
`i ↦ selectionProbability (A I) i`.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the
version read: the Supplementary Information file of the published article). -/
def IsProbabilityAllocation (I : PanelInstance Person Feature) (p : Person → ℝ) : Prop :=
  ∃ D : PMF I.Panel, ∀ i, selectionProbability D i = p i

-- The probability allocation of the selection algorithm `A` on the instance `I`.
noncomputable def SelectionAlgorithm.allocation (A : SelectionAlgorithm Person Feature)
    (I : PanelInstance Person Feature) : {p : Person → ℝ // IsProbabilityAllocation I p} :=
  ⟨fun i => selectionProbability (A I) i, A I, fun _ => rfl⟩

/-! ### Fairness measures and optimality -/

/-- **Fairness measure.** A fairness measure assigns to each panel selection instance `I` with pool
`Person` and features `Feature` a function from the probability allocations of `I` to
`ℝ ∪ {-∞}`, written `WithBot ℝ` with `⊥` for `-∞`; larger values mean fairer allocations. The
source's fairness measures range over all instances; here they range over the instances with pool
`Person` and features `Feature`, one pair of finite types at a time.

Source: introduced here, for functions on the probability allocations of each instance, after
B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting
citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed Central),
"Algorithmic framework", "Definitions", and Supplementary Information, Section 2 (the version
read: the Supplementary Information file of the published article), which is stated there for a
family of functions `[0, 1]^n → ℝ ∪ {-∞}`, one for each instance, applied to the probability
allocations of that instance. -/
def FairnessMeasure (Person Feature : Type*) [Fintype Person] [DecidableEq Person]
    [Fintype Feature] : Type _ :=
  (I : PanelInstance Person Feature) → {p : Person → ℝ // IsProbabilityAllocation I p} → WithBot ℝ

/-- **Optimal selection algorithm.** A selection algorithm `A` is optimal for a fairness measure
`F` if on every panel selection instance `I` with pool `Person` and features `Feature`, the
probability allocation of `A` scores, under the function `F I`, at least as high as the
probability allocation of any other selection algorithm. The source's optimality ranges over all
instances; here it ranges over the instances with pool `Person` and features `Feature`, one pair
of finite types at a time.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Algorithmic framework", "Definitions". -/
def IsOptimal (F : FairnessMeasure Person Feature) (A : SelectionAlgorithm Person Feature) :
    Prop :=
  ∀ (I : PanelInstance Person Feature) (B : SelectionAlgorithm Person Feature),
    F I (B.allocation I) ≤ F I (A.allocation I)

/-! ### The leximin order -/

/-- **Sorted allocation.** The sorted allocation of `p : Person → ℝ` is the list of the values
`p i`, one for each person `i`, sorted in increasing order, with repetitions.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552, Supplementary Information, Section 9
(the version read: the Supplementary Information file of the published article). -/
noncomputable def sortedAllocation (p : Person → ℝ) : List ℝ :=
  (univ.val.map p).sort (· ≤ ·)

/-- **Leximin order.** For `p q : Person → ℝ`, `LeximinLE p q` says that `q` is at least as fair as
`p` in the leximin order: the sorted allocation of `p` (the values `p i` sorted in increasing
order) equals that of `q` or precedes it in the lexicographic order of lists.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Deployable selection algorithm", and Supplementary Information, Section 9 (the version
read: the Supplementary Information file of the published article). -/
def LeximinLE (p q : Person → ℝ) : Prop :=
  sortedAllocation p = sortedAllocation q ∨
    List.Lex (· < ·) (sortedAllocation p) (sortedAllocation q)

/-- **Leximin-optimal allocation.** A probability allocation `p` of a panel selection instance `I`
is leximin-optimal if every probability allocation `q` of `I` satisfies `LeximinLE q p`: no
probability allocation of `I` is fairer in the leximin order. Read in steps, `p` maximizes the
smallest selection probability, then the second smallest, and so on.

Source: B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for
selecting citizens' assemblies", Nature 596 (2021) 548–552 (the version read: the copy in PubMed
Central), "Deployable selection algorithm", and Supplementary Information, Section 9 (the version
read: the Supplementary Information file of the published article). -/
def IsLeximinOptimal (I : PanelInstance Person Feature) (p : Person → ℝ) : Prop :=
  IsProbabilityAllocation I p ∧ ∀ q, IsProbabilityAllocation I q → LeximinLE q p

end MathlibExt.GameTheory.SocialChoice.PanelSelection
