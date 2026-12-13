/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Push

/-!
# ICE consistency and finite obstructions

For unrestricted hypotheses, a directed path from a positive example to a negative one
rules out every solution. For a finite class, a sample can instead rule out different
candidates for different reasons; it needs at most one piece of evidence per candidate.
-/

@[expose] public section

universe u

namespace Cslib.ProgramSynthesis.ICE

/-- **Satisfying an ICE constraint triple.** The hypothesis contains the positive states,
avoids the negative states, and is closed under every directed implication. The same predicate
can be applied to the full target or to the three components of a finite sample.

Source: Garg et al., [*ICE: A Robust Framework for Learning Invariants*, §3, pp. 6–7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=6). -/
def Fits {D : Type u} (P N : Set D) (R : Set (D × D)) (H : Set D) : Prop :=
  P ⊆ H ∧ N ∩ H = ∅ ∧ ∀ x y : D, (x, y) ∈ R → x ∈ H → y ∈ H

/-- **Finite evidence from an ICE target.** Each component is finite and is contained in the
corresponding positive, negative or implication component of the target. The target itself
need not be finite.

Source: Garg et al., [§3, “ICE-learning”, p. 6](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=6). -/
def IsSubsample {D : Type u} (P N : Set D) (R : Set (D × D))
    (E C : Set D) (I : Set (D × D)) : Prop :=
  E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ P ∧ C ⊆ N ∧ I ⊆ R

/-- **State ICE samples and consistency.** For an arbitrary state domain and a concept class
of sets of states, specify target correctness, finite samples drawn from the target, and
sample consistency. Positive states must be included, negative states excluded, and directed
implications must preserve membership. Correctness and consistency include membership in the
concept class.

For safety invariants, the target's positive states are entry states, its negative states
are bad states, and its implications are transitions. Sample consistency checks the finite
sample; target correctness checks the full target.

Source: Pranav Garg, Christof Löding, P. Madhusudan and Daniel Neider,
[ICE: A Robust Framework for Learning Invariants](https://madhu.cs.illinois.edu/CAV14ice.pdf),
CAV 2014, §3, “ICE-learning”, “Iterative ICE-learning”, and “Convergence” before Lemma 1. -/
def iceSampleAndConsistency (D : Type u) (conceptClass : Set (Set D))
    (P N : Set D) (R : Set (D × D)) :
    { predicates :
        (Set D → Prop) ×
        (Set D → Set D → Set (D × D) → Prop) ×
        (Set D → Set D → Set (D × D) → Set D → Prop) //
      let correct := predicates.1
      let isSample := predicates.2.1
      let consistent := predicates.2.2
      (∀ H : Set D, correct H ↔
        H ∈ conceptClass ∧ P ⊆ H ∧ N ∩ H = ∅ ∧
          ∀ x y : D, (x, y) ∈ R → x ∈ H → y ∈ H) ∧
      (∀ (E C : Set D) (I : Set (D × D)), isSample E C I ↔
        E.Finite ∧ C.Finite ∧ I.Finite ∧ E ⊆ P ∧ C ⊆ N ∧ I ⊆ R) ∧
      (∀ (E C : Set D) (I : Set (D × D)) (H : Set D), consistent E C I H ↔
        isSample E C I ∧ H ∈ conceptClass ∧ E ⊆ H ∧ C ∩ H = ∅ ∧
          ∀ x y : D, (x, y) ∈ I → x ∈ H → y ∈ H) } :=
  ⟨(fun H => H ∈ conceptClass ∧ Fits P N R H, IsSubsample P N R,
    fun E C I H => IsSubsample P N R E C I ∧ H ∈ conceptClass ∧ Fits E C I H),
    fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

private theorem fits_mono {D : Type u} {P N E C : Set D} {R I : Set (D × D)} {H : Set D}
    (h : Fits P N R H) (he : E ⊆ P) (hc : C ⊆ N) (hi : I ⊆ R) : Fits E C I H := by
  refine ⟨he.trans h.1, ?_, fun x y e => h.2.2 x y (hi e)⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Set.eq_empty_iff_forall_notMem.mp h.2.1 x ⟨hc hx.1, hx.2⟩

/-- **Forward closure of the positive ICE states.** A state belongs to the closure if a
finite directed path of target implications starts at a positive state and ends there. A
path of length zero is allowed.

Source: Garg et al., [§3, “ICE-learning over lattice domains”, p. 7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=7),
for propagation from positive examples. This is the reachability formulation for sets. -/
def implicationHull {D : Type u} (P : Set D) (R : Set (D × D)) : Set D :=
  {y | ∃ x ∈ P, Relation.ReflTransGen (fun a b => (a, b) ∈ R) x y}

private theorem hull_le {D : Type u} {P N : Set D} {R : Set (D × D)} {H : Set D}
    (h : Fits P N R H) : implicationHull P R ⊆ H := by
  rintro y ⟨x, hx, path⟩
  induction path with
  | refl => exact h.1 hx
  | tail _ edge ih => exact h.2.2 _ _ edge ih

/-- **Least ICE solution and the path obstruction.** When all subsets are available as
hypotheses, some hypothesis fits the target exactly when no positive state reaches a
negative state. In that case forward closure is the least fitting hypothesis, even on an
infinite domain. No assumption is made that positive and negative examples are disjoint.

Source: Garg et al., [§3, “ICE-learning over lattice domains”, p. 7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=7),
for the least closed candidate and its test against negative examples. The finite-path
characterization on an arbitrary state domain is proved here. -/
theorem fits_iff_hull_disjoint {D : Type u} (P N : Set D) (R : Set (D × D)) :
    ((∃ H, Fits P N R H) ↔ Disjoint (implicationHull P R) N) ∧
      (Disjoint (implicationHull P R) N → IsLeast {H | Fits P N R H} (implicationHull P R)) := by
  have least (h : Disjoint (implicationHull P R) N) :
      IsLeast {H | Fits P N R H} (implicationHull P R) := by
    refine ⟨⟨fun x hx => ⟨x, hx, .refl⟩, h.symm.inter_eq, ?_⟩, fun _ hH => hull_le hH⟩
    rintro x y edge ⟨p, hp, path⟩
    exact ⟨p, hp, path.tail edge⟩
  refine ⟨⟨?_, fun h => ⟨_, (least h).1⟩⟩, least⟩
  rintro ⟨H, hH⟩
  exact (Set.disjoint_iff_inter_eq_empty.mpr hH.2.1).symm.mono_left (hull_le hH)

private theorem path_finite_support {D : Type u} {R : Set (D × D)} {x y : D}
    (p : Relation.ReflTransGen (fun a b => (a, b) ∈ R) x y) :
    ∃ I : Set (D × D), I.Finite ∧ I ⊆ R ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ I) x y := by
  induction p with
  | refl => exact ⟨∅, Set.finite_empty, Set.empty_subset _, .refl⟩
  | @tail a b _ edge ih =>
    obtain ⟨I, fin, sub, walk⟩ := ih
    refine ⟨insert (a, b) I, fin.insert _, Set.insert_subset edge sub, ?_⟩
    have lift : Relation.ReflTransGen (fun u v => (u, v) ∈ insert (a, b) I) x a :=
      Relation.ReflTransGen.mono (fun _ _ h => Set.mem_insert_of_mem (a, b) h) x a walk
    exact lift.tail (Set.mem_insert _ _)

/-- **Finite path certificates for infeasible ICE targets.** With no restriction on the
hypothesis class, a target has no solution exactly when it has an infeasible finite sample
with one positive and one negative example. These two states can coincide; then the sample
can have no implications. The full target may have infinitely many implications.

Source: Garg et al., [§3, pp. 6–7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=6),
for ICE samples and the closure test. The singleton-endpoint finite certificate is proved here. -/
theorem no_fit_iff_finite_path_sample {D : Type u} (P N : Set D) (R : Set (D × D)) :
    (¬∃ H, Fits P N R H) ↔ ∃ x y : D, ∃ I : Set (D × D),
      IsSubsample P N R {x} {y} I ∧ (¬∃ H, Fits {x} {y} I H) := by
  constructor
  · intro no
    have nd : ¬ Disjoint (implicationHull P R) N :=
      fun hd => no ((fits_iff_hull_disjoint P N R).1.mpr hd)
    obtain ⟨y, ⟨x, hx, path⟩, hy⟩ := Set.not_disjoint_iff.mp nd
    obtain ⟨I, hI, hIR, p⟩ := path_finite_support path
    refine ⟨x, y, I, ⟨Set.finite_singleton _, Set.finite_singleton _, hI,
      Set.singleton_subset_iff.mpr hx, Set.singleton_subset_iff.mpr hy, hIR⟩, ?_⟩
    intro sol
    have h := (fits_iff_hull_disjoint {x} {y} I).1.mp sol
    exact Set.disjoint_left.mp h ⟨x, Set.mem_singleton _, p⟩ (Set.mem_singleton _)
  · rintro ⟨_, _, _, ⟨_, _, _, pos, neg, imp⟩, bad⟩ ⟨H, h⟩
    exact bad ⟨H, fits_mono h pos neg imp⟩

private theorem one_refutation {D : Type u} {P N : Set D} {R : Set (D × D)} {H : Set D}
    (bad : ¬ Fits P N R H) : ∃ (E C : Finset D) (I : Finset (D × D)),
      (↑E : Set D) ⊆ P ∧ (↑C : Set D) ⊆ N ∧ (↑I : Set (D × D)) ⊆ R ∧
      ¬ Fits E C I H ∧ E.card + C.card + I.card ≤ 1 := by
  classical
  by_cases pos : P ⊆ H
  · by_cases neg : N ∩ H = ∅
    · have fail : ¬∀ a b : D, (a, b) ∈ R → a ∈ H → b ∈ H := fun ok => bad ⟨pos, neg, ok⟩
      push Not at fail
      obtain ⟨a, b, edge, ha, hb⟩ := fail
      exact ⟨∅, ∅, {(a, b)}, by simp, by simp, by simpa, fun h => hb (h.2.2 a b (by simp) ha),
        by simp⟩
    · obtain ⟨y, hyN, hyH⟩ := Set.nonempty_iff_ne_empty.mpr neg
      exact ⟨∅, {y}, ∅, by simp, by simpa, by simp, fun h =>
        Set.eq_empty_iff_forall_notMem.mp h.2.1 y ⟨by simp, hyH⟩, by simp⟩
  · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp pos
    exact ⟨{x}, ∅, ∅, by simpa, by simp, by simp, fun h => hn (h.1 (by simp)), by simp⟩

/-- **A finite concept class admits a finite refutation of size at most its cardinality.**
If none of the specified candidates fits the target, one finite sample refutes them all.
The total number of positive examples, negative examples and directed implications in the
sample is at most the number of candidates. Conversely a refuting subsample rules out
every candidate on the full target, without requiring the target itself to be finite.

Source: Garg et al., [§3, “Iterative ICE-learning” and Lemma 1, pp. 6–7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=6),
for the teacher's three forms of counterexample and convergence for a finite concept class.
The static bound on the size of one simultaneous refutation is proved here. -/
theorem finite_class_refutation {D : Type u} (K : Finset (Set D)) (P N : Set D) (R : Set (D × D)) :
    (¬∃ H ∈ K, Fits P N R H) ↔ ∃ (E C : Finset D) (I : Finset (D × D)),
      IsSubsample P N R E C I ∧ (¬∃ H ∈ K, Fits E C I H) ∧ E.card + C.card + I.card ≤ K.card := by
  classical
  constructor
  · induction K using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, ∅, ∅, by simp [IsSubsample], by simp, by simp⟩
    | @insert H K hHK ih =>
      intro bad
      have bH : ¬ Fits P N R H := fun h => bad ⟨H, Finset.mem_insert_self _ _, h⟩
      have bK : ¬∃ A ∈ K, Fits P N R A :=
        fun ⟨A, hA, ok⟩ => bad ⟨A, Finset.mem_insert_of_mem hA, ok⟩
      obtain ⟨E, C, I, sub, fail, size⟩ := ih bK
      obtain ⟨E', C', I', pe, nc, ri, fail', size'⟩ := one_refutation bH
      refine ⟨E ∪ E', C ∪ C', I ∪ I', ?_, ?_, ?_⟩
      · exact ⟨Finset.finite_toSet _, Finset.finite_toSet _, Finset.finite_toSet _,
          by simpa only [Finset.coe_union] using Set.union_subset sub.2.2.2.1 pe,
          by simpa only [Finset.coe_union] using Set.union_subset sub.2.2.2.2.1 nc,
          by simpa only [Finset.coe_union] using Set.union_subset sub.2.2.2.2.2 ri⟩
      · rintro ⟨A, hA, ok⟩
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact fail' (fits_mono ok (Finset.subset_union_right) (Finset.subset_union_right)
            (Finset.subset_union_right))
        · exact fail ⟨A, hA, fits_mono ok Finset.subset_union_left Finset.subset_union_left
            Finset.subset_union_left⟩
      · rw [Finset.card_insert_of_notMem hHK]
        have he := Finset.card_union_le E E'
        have hc := Finset.card_union_le C C'
        have hi := Finset.card_union_le I I'
        omega
  · rintro ⟨_, _, _, ⟨_, _, _, pe, nc, ri⟩, no, _⟩ ⟨H, hH, fits⟩
    exact no ⟨H, hH, fits_mono fits pe nc ri⟩

/-- **A fixed ICE hypothesis is correct exactly when it passes every finite sample.** The
hypothesis must be the same for all samples. This holds for arbitrary concept classes and
state domains; it does not assume that a fitting hypothesis exists for the full target.

Source: Garg et al., [§3, “Iterative ICE-learning”, pp. 6–7](https://madhu.cs.illinois.edu/CAV14ice.pdf#page=6),
for the counterexample to each incorrect conjecture. The equivalence is not stated there and is
derived here from that rule for a fixed hypothesis and the empty sample for the concept-class
condition. -/
theorem correct_iff_all_samples {D : Type u} (K : Set (Set D)) (P N : Set D)
    (R : Set (D × D)) (H : Set D) :
    let pred := (iceSampleAndConsistency D K P N R).val
    pred.1 H ↔ ∀ E C I, pred.2.1 E C I → pred.2.2 E C I H := by
  change H ∈ K ∧ Fits P N R H ↔ ∀ E C I, IsSubsample P N R E C I →
    IsSubsample P N R E C I ∧ H ∈ K ∧ Fits E C I H
  constructor
  · rintro ⟨hK, fits⟩ E C I sub
    exact ⟨sub, hK, fits_mono fits sub.2.2.2.1 sub.2.2.2.2.1 sub.2.2.2.2.2⟩
  · intro all
    refine ⟨(all ∅ ∅ ∅ (by simp [IsSubsample])).2.1, ?_⟩
    by_contra bad
    obtain ⟨E, C, I, he, hc, hi, no, _⟩ := one_refutation bad
    exact no (all E C I ⟨E.finite_toSet, C.finite_toSet, I.finite_toSet, he, hc, hi⟩).2.2

end Cslib.ProgramSynthesis.ICE
