/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
public import MathlibExt.Probability.BranchingProcess.TotalProgeny
import MathlibExt.Combinatorics.SimpleGraph.Cayley
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The component of a typical vertex

The one-root law factors into a vertex-set choice, absence of the cut, and
connectivity of the induced graph. After its component is specified, the edge
coordinates on the complement still have the original product law. A second
root may be in the *same* component; only a root outside it sees a fresh graph.
This gives an exact two-root formula and finite moments of the vertex fraction.

For fixed $k$, the leading term for connectivity on $k$ vertices comes from trees.
Counting exact trees gives a lower bound; summing over possible spanning trees
gives an upper bound with the same Cayley coefficient. In the regime $np\to c$,
the resulting atom for a named vertex agrees with the one-ancestor Borel law.
The two-root formula then gives mean-square concentration for each fixed size.
No giant-component or uniform-in-size conclusion is needed.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §2.1,
(2.1)–(2.2), pp. 31–32 and (2.10)–(2.11), pp. 37–38 (tree counts); §2.2, (2.17),
p. 41 (spanning-tree bound). The rooted deletion identity, two-root split and
mean-square transfer are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped NNReal
namespace MathlibExt.Combinatorics.RootComponentProfile
variable {n k l : ℕ}

private abbrev Ω (n : ℕ) := Pair n → Bool

private abbrev B {α : Type*} [Fintype α] (p : I) := randomSubsetLaw (fun _ : α ↦ p)

private abbrev G (n : ℕ) (p : I) := B (α := Pair n) p

private def comp (w : Ω n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun j ↦ (pairGraph w).Reachable i j)

private lemma in_comp (w : Ω n) (i j : Fin n) : j ∈ comp w i ↔ (pairGraph w).Reachable i j := by
  classical simp [comp]

private lemma self_mem (w : Ω n) (i : Fin n) : i ∈ comp w i := (in_comp ..).mpr (.refl i)

private lemma comp_same {w : Ω n} {i j : Fin n} (h : j ∈ comp w i) : comp w j = comp w i := by
  ext v
  rw [in_comp, in_comp]
  have r := (in_comp ..).mp h
  exact ⟨r.trans, r.symm.trans⟩

private def edge (x y : Fin n) (h : x ≠ y) : Pair n := ⟨{x, y}, card_pair h⟩

private def lab (s : Finset (Fin n)) (h : s.card = k) : Fin k ↪ Fin n :=
    (s.equivFinOfCardEq h).symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma range_lab (s : Finset (Fin n)) (h : s.card = k) (x : Fin n) :
    x ∈ s ↔ ∃ j, lab s h j = x := by
  constructor
  · intro hx
    exact ⟨s.equivFinOfCardEq h ⟨x, hx⟩, by simp [lab]⟩
  · rintro ⟨i, rfl⟩
    exact ((s.equivFinOfCardEq h).symm i).property

private def liftE (f : Fin k ↪ Fin n) : Pair k ↪ Pair n :=
    ⟨fun e ↦ ⟨e.val.map f, by simp [e.2]⟩, fun a b e ↦
    Subtype.ext (Finset.map_injective f (congrArg Subtype.val e))⟩

private lemma adj_lift (w : Ω n) (f : Fin k ↪ Fin n) (x y : Fin k) :
    (pairGraph (w ∘ liftE f)).Adj x y ↔ (pairGraph w).Adj (f x) (f y) := by
  by_cases ne : x = y
  · subst y
    simp
  · have eq : liftE f (edge x y ne) = edge (f x) (f y) (f.injective.ne ne) :=
        Subtype.ext (by change ({x, y} : Finset _).map f = {f x, f y}; simp)
    constructor
    · rintro ⟨_, on⟩
      refine ⟨f.injective.ne ne, ?_⟩
      change w (edge (f x) (f y) (f.injective.ne ne)) = true
      rw [← eq]
      exact on
    · rintro ⟨_, on⟩
      refine ⟨ne, ?_⟩
      change w (liftE f (edge x y ne)) = true
      rw [eq]
      exact on

private def cross (s : Finset (Fin n)) := (pairsIn s ∪ pairsIn sᶜ)ᶜ

private lemma dis_ins (s : Finset (Fin n)) : Disjoint (pairsIn s) (pairsIn sᶜ) := by
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < e.val.card by rw [e.2]; decide)
  exact mem_compl.mp ((mem_filter.mp b).2 hx) ((mem_filter.mp a).2 hx)

private lemma cross_card (s : Finset (Fin n)) : (cross s).card = s.card * (n - s.card) := by
  have eq := card_compl_add_card (pairsIn s ∪ pairsIn sᶜ)
  change (cross s).card + (pairsIn s ∪ pairsIn sᶜ).card = Fintype.card (Pair n) at eq
  rw [card_union_of_disjoint (dis_ins s), card_pairsIn, card_pairsIn, card_compl, Fintype.card_fin,
    Fintype.card_finset_len, Fintype.card_fin] at eq
  change (cross s).card + (_ + _) = _ at eq
  have sub : s.card ≤ n := by
    simpa using card_le_univ s
  have e := congrArg (fun z : ℕ ↦ (z : ℝ)) eq
  push_cast [Nat.cast_choose_two, Nat.cast_sub sub] at e
  apply Nat.cast_injective (R := ℝ)
  push_cast [Nat.cast_sub sub]
  linarith only [e]

private def Closed (s : Finset (Fin n)) (w : Ω n) := ∀ ⦃x y⦄, x ∈ s → (pairGraph w).Adj x y → y ∈ s

private lemma cut_iff (s : Finset (Fin n)) (w : Ω n) : w ∈ avoidEvent (cross s) ↔ Closed s w := by
  constructor
  · intro h x y hx
    rintro ⟨ne, on⟩
    by_contra ny
    have m : edge x y ne ∈ cross s := by
      simp [cross, pairsIn, edge, insert_subset_iff, singleton_subset_iff, hx, ny]
    exact Bool.false_ne_true ((h _ m).symm.trans on)
  · intro cl e he
    obtain ⟨x, y, ne, pair⟩ := card_eq_two.mp e.2
    have eq : edge x y ne = e := Subtype.ext pair.symm
    by_contra! on
    have adj : (pairGraph w).Adj x y :=
        ⟨ne, by change w (edge x y ne) = true; rw [eq]; exact Bool.eq_true_of_not_eq_false on⟩
    have b : x ∈ s ↔ y ∈ s := ⟨fun h ↦ cl h adj, fun h ↦ cl h adj.symm⟩
    by_cases xS : x ∈ s <;> simp_all [cross, pairsIn, insert_subset_iff, singleton_subset_iff]

private lemma closed_compl {s : Finset (Fin n)} {w : Ω n} (h : Closed s w) : Closed sᶜ w :=
    fun _ _ hx adj ↦ mem_compl.mpr (fun hy ↦ mem_compl.mp hx (h hy adj.symm))

private lemma reach_block {s : Finset (Fin n)} (sz : s.card = k) {w : Ω n} (cl : Closed s w)
    (a : Fin k) (v : Fin n) :
    (pairGraph w).Reachable (lab s sz a) v ↔ ∃ b, lab s sz b = v ∧
        (pairGraph (w ∘ liftE (lab s sz))).Reachable a b := by
  let f := lab s sz
  constructor
  · intro r
    rw [SimpleGraph.reachable_iff_reflTransGen] at r
    induction r with
    | refl =>
      exact ⟨a, rfl, .refl a⟩
    | tail _ adj ih =>
      obtain ⟨i, rfl, h⟩ := ih
      have m := cl ((range_lab s sz _).mpr ⟨i, rfl⟩) adj
      obtain ⟨j, rfl⟩ := (range_lab s sz _).mp m
      exact ⟨j, rfl, h.trans ((adj_lift w f i j).mpr adj).reachable⟩
  · rintro ⟨b, rfl, h⟩
    let g : SimpleGraph.Hom (pairGraph (w ∘ liftE f)) (pairGraph w) :=
        ⟨f, fun {i j} ↦ (adj_lift w f i j).mp⟩
    exact h.map g

private lemma comp_card_in {s : Finset (Fin n)} (sz : s.card = k) {w : Ω n} (cl : Closed s w)
    (a : Fin k) : (comp w (lab s sz a)).card = (comp (w ∘ liftE (lab s sz)) a).card := by
  rw [← card_map (f := lab s sz)]
  congr 1
  ext v
  simp only [in_comp, Finset.mem_map]
  rw [reach_block sz cl]
  aesop

private lemma block_iff {s : Finset (Fin n)} (sz : s.card = k) (w : Ω n) {r : Fin n} (hr : r ∈ s) :
    comp w r = s ↔ (pairGraph (w ∘ liftE (lab s sz))).Connected ∧ w ∈ avoidEvent (cross s) := by
  let f := lab s sz
  obtain ⟨i, rfl⟩ := (range_lab s sz r).mp hr
  rw [cut_iff]
  constructor
  · intro eq
    have cl : Closed s w := by
      intro x y hx a
      rw [← eq, in_comp] at hx ⊢
      exact hx.trans a.reachable
    refine ⟨(pairGraph _).connected_iff_exists_forall_reachable.mpr ⟨i, fun j ↦ ?_⟩, cl⟩
    have m := (range_lab s sz _).mpr ⟨j, rfl⟩
    have m2 : (lab s sz) j ∈ comp w ((lab s sz) i) := (SetLike.ext_iff.mp eq _).mpr m
    rw [in_comp, reach_block sz cl] at m2
    obtain ⟨z, e, hit⟩ := m2
    exact f.injective e ▸ hit
  · rintro ⟨con, cl⟩
    ext v
    rw [in_comp, reach_block sz cl, range_lab s sz v]
    exact ⟨fun ⟨b, e, _⟩ ↦ ⟨b, e⟩, fun ⟨b, e⟩ ↦ ⟨b, e, con.preconnected i b⟩⟩

-- Restriction to an injectively indexed block preserves its product graph law.

private lemma restriction {α β : Type*} [Fintype α] [Fintype β] (f : β ↪ α) (p : I) (A : Set (β →
    Bool)) :
    (B p).real {w : α → Bool | w ∘ f ∈ A} = (B p).real A := by
  have h := (iIndepFun_randomSubsetLaw (fun _ : α ↦ p)).precomp f.injective
  have m := h.map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply (f i)).aemeasurable)
  have eq (i : β) : (B p).map (fun w : α → Bool ↦ w (f i)) = bernoulliMeasure true false p :=
      (measurePreserving_eval (fun _ : α ↦ bernoulliMeasure true false p) (f i)).map_eq
  simp_rw [eq] at m
  rw [measureReal_def, measureReal_def]
  congr 1
  change B p ((fun w : α → Bool ↦ w ∘ f) ⁻¹' A) = _
  rw [← Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  exact congrArg (fun μ : Measure (β → Bool) ↦ μ A) m

private def Local {α : Type*} (D : Finset α) (A : Set (α → Bool)) :=
    ∀ w z, (∀ e ∈ D, w e = z e) → (w ∈ A ↔ z ∈ A)

private lemma factor {α : Type*} [Fintype α] (p : I) {D H : Finset α} {A U : Set (α →
    Bool)} (dis : Disjoint D H) (hA : Local D A) (hU : Local H U) : (B p).real (A ∩ U) =
    (B p).real A * (B p).real U := by
  classical
  let patch (s : Finset α) (v : s → Bool) (e : α) := if h : e ∈ s then v ⟨e, h⟩ else false
  have pull (s : Finset α) (F : Set (α → Bool)) (loc : Local s F) :
      F = (fun w : α → Bool ↦ fun e : s ↦ w e) ⁻¹' {v | patch s v ∈ F} := by
    ext w
    exact loc _ _ (fun i hi ↦ by simp [patch, hi])
  have ind := (iIndepFun_randomSubsetLaw (fun _ : α ↦ p)).indepFun_finset D H dis (fun i ↦
      measurable_pi_apply i)
  have eq := ind.measure_inter_preimage_eq_mul {v | patch D v ∈ A} {v | patch H v ∈ U}
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [pull D A hA, pull H U hU, measureReal_def, measureReal_def, measureReal_def, eq,
    ENNReal.toReal_mul]

private lemma local_restr {s : Finset (Fin n)} (sz : s.card = k) (A : Set (Ω k)) :
    Local (pairsIn s) {w : Ω n | w ∘ liftE (lab s sz) ∈ A} := by
  intro w z eq
  have h : w ∘ liftE (lab s sz) = z ∘ liftE (lab s sz) := by
    funext e
    apply eq
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact (range_lab ..).mpr ⟨j, rfl⟩
  change (_ ∈ A) ↔ (_ ∈ A)
  rw [h]

private def connectedMass (k : ℕ) (p : I) := (G k p).real {w | (pairGraph w).Connected}

private def blockMass (n k : ℕ) (p : I) := connectedMass k p * (1 - (p : ℝ)) ^ (k * (n - k))

private lemma outside_sz {s : Finset (Fin n)} (h : s.card = k) : sᶜ.card = n - k := by
  simp [card_compl, h]

-- A marked component fixes an internal connectivity event and a vacant cut,
-- leaving every event in the outside edge block independent of both.
private lemma marked {s : Finset (Fin n)} (sz : s.card = k) {r : Fin n} (hr : r ∈ s) (p : I)
    (J : Set (Ω (n - k))) :
    (G n p).real {w | comp w r = s ∧ w ∘ liftE (lab sᶜ (outside_sz sz)) ∈ J} = blockMass n k p *
        (G (n - k) p).real J := by
  let U := pairsIn s
  let D := cross s
  let H := pairsIn sᶜ
  let A : Set (Ω n) := {w | (pairGraph (w ∘ liftE (lab s sz))).Connected}
  let C := avoidEvent D
  let T := {w : Ω n | w ∘ liftE (lab sᶜ (outside_sz sz)) ∈ J}
  have la : Local U A := local_restr sz {w | (pairGraph w).Connected}
  have lc : Local D C := by
    intro w z eq
    change (∀ e ∈ D, w e = false) ↔ ∀ e ∈ D, z e = false
    constructor <;> intro cl i hi <;> simpa [← eq i hi] using cl i hi
  have lt : Local H T := local_restr (outside_sz sz) J
  have disU : Disjoint U D := disjoint_left.mpr (fun e a b ↦ mem_compl.mp b (mem_union_left _ a))
  have disH : Disjoint (U∪D) H := disjoint_union_left.mpr ⟨dis_ins s, disjoint_left.mpr (fun e b a ↦
      mem_compl.mp b (mem_union_right _ a))⟩
  have lac : Local (U∪D) (A ∩ C) := fun w z eq ↦ and_congr (la w z (fun i hi ↦
      eq i (mem_union_left _ hi))) (lc w z (fun i hi ↦ eq i (mem_union_right _ hi)))
  have e : {w | comp w r = s ∧ w ∘ liftE (lab sᶜ (outside_sz sz)) ∈ J} = (A ∩ C) ∩ T := by
    ext w
    exact and_congr (block_iff sz w hr) Iff.rfl
  rw [e, factor p disH lac lt, factor p disU la lc]
  change _ * (G n p).real (avoidEvent (cross s)) *
      (G n p).real {w | w ∘ liftE (lab sᶜ (outside_sz sz)) ∈ J} = _
  rw [restriction, randomSubsetLaw_real_avoidEvent, prod_const, cross_card, sz]
  have a := restriction (liftE (lab s sz)) p {w | (pairGraph w).Connected}
  change (G n p).real A = connectedMass k p at a
  rw [a]
  rfl

private lemma marked_one {s : Finset (Fin n)} (sz : s.card = k) {r : Fin n} (hr : r ∈ s) (p : I) :
    (G n p).real {w | comp w r = s} = blockMass n k p := by
  simpa using marked sz hr p Set.univ

private def marks (R : Finset (Fin n)) (r : Fin n) (k : ℕ) :=
    (R.powersetCard k).filter fun s ↦ r ∈ s

private lemma in_marks {R : Finset (Fin n)} {r k s} :
    s ∈ marks R r k ↔ s ⊆ R ∧ s.card = k ∧ r ∈ s := by
  simp [marks, mem_powersetCard, and_assoc]

private lemma marks_card (R : Finset (Fin n)) {r : Fin n} (hr : r ∈ R) (d : ℕ) :
    (marks R r (d + 1)).card = (R.card - 1).choose d := by
  rw [← card_erase_of_mem hr, ← card_powersetCard d (R.erase r)]
  apply card_bij (fun s _ ↦ s.erase r)
  · intro s hs
    obtain ⟨sub, sz, rs⟩ := in_marks.mp hs
    apply mem_powersetCard.mpr
    exact ⟨erase_subset_erase _ sub, by rw [card_erase_of_mem rs, sz]; omega⟩
  · intro s hs t ht eq
    rw [← insert_erase (in_marks.mp hs).2.2, eq, insert_erase (in_marks.mp ht).2.2]
  · intro t ht
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp ht
    have no : r ∉ t := fun h ↦ notMem_erase r R (sub h)
    refine ⟨insert r t, in_marks.mpr ⟨insert_subset hr (sub.trans (erase_subset ..)),
        by rw [card_insert_of_notMem no, sz], mem_insert_self ..⟩, erase_insert no⟩

/-- **Size of the component of a named vertex.** Count the vertices reachable
from $v$ in the sampled simple graph, including $v$ itself.

Source: rooted component statistic in the setting of Frieze–Karoński,
[§2.2, (2.17), p. 41](https://www.math.cmu.edu/~af1p/Book.pdf#page=51). -/
@[expose] public def size (w : Pair n → Bool) (v : Fin n) : ℕ := by
  classical
  exact (univ.filter (fun x ↦ (pairGraph w).Reachable v x)).card

/-- **One-root component mass.** Choose the other $k-1$ vertices, require the
induced graph on the $k$ labels to be connected and exclude all $k(n-k)$ crossing
edges. For impossible sizes, the mass is zero.

Source: rooted cut decomposition derived here; compare Frieze–Karoński,
[§2.2, (2.17), p. 41](https://www.math.cmu.edu/~af1p/Book.pdf#page=51). -/
@[expose] public def rootMass (n k : ℕ) (p : I) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then
    (n - 1).choose (k - 1) * (1 - (p : ℝ)) ^ (k * (n - k)) *
      (randomSubsetLaw (fun _ : Pair k ↦ p)).real {w | (pairGraph w).Connected}
  else 0

private lemma size_eq (w : Ω n) (v : Fin n) : size w v = (comp w v).card := by
  unfold size comp
  congr 1
  ext
  simp

private lemma root_sum (r : Fin n) (k : ℕ) (p : I) (P : Ω n → Prop) :
    (G n p).real {w | size w r = k ∧ P w} = ∑ s ∈ marks univ r k, (G n p).real {w | comp w r = s ∧
        P w} := by
  have e : {w : Ω n | size w r = k ∧ P w} = ⋃ s ∈ marks univ r k, {w | comp w r = s ∧ P w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨h, b⟩
      rw [size_eq] at h
      exact ⟨comp w r, in_marks.mpr ⟨subset_univ _, h, self_mem ..⟩, rfl, b⟩
    · rintro ⟨s, hs, eq, b⟩
      rw [size_eq]
      exact ⟨(congrArg card eq).trans (in_marks.mp hs).2.1, b⟩
  rw [e, measureReal_biUnion_finset (f := fun s ↦ {w : Ω n | comp w r = s ∧ P w}) (fun i _ j _ ne ↦
    Set.disjoint_left.mpr (fun _ a b ↦ ne (a.1.symm.trans b.1))) (fun _ _ ↦
    (Set.toFinite _).measurableSet)]

private lemma repr_mass (r : Fin n) (p : I) (k : ℕ) :
    (marks univ r k).card * blockMass n k p = rootMass n k p := by
  by_cases h : 1 ≤ k ∧ k ≤ n
  · obtain ⟨d, ed⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [rootMass, ite_eq_left h, ed, marks_card _ (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_one_sub_one]
    unfold blockMass connectedMass
    ring
  · have emp : marks univ r k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨_, sz, rs⟩ := in_marks.mp hs
      have u := card_le_univ s
      have pos := card_pos.mpr ⟨r, rs⟩
      simp only [Fintype.card_fin] at u
      omega
    simp [emp, rootMass, h]

/-- **Exact distribution at a named root.** The formula `rootMass` holds for every
edge probability, including the deterministic endpoint laws.

Source: derived here by conditioning on the vertex set of the component;
compare Frieze–Karoński, [§2.1, (2.2)](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem one_root (r : Fin n) (k : ℕ) (p : I) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | size w r = k} = rootMass n k p := by
  have t := root_sum r k p (fun _ ↦ True)
  simp only [and_true] at t
  rw [t, sum_congr rfl (fun s hs ↦ marked_one (in_marks.mp hs).2.1 (in_marks.mp hs).2.2 p),
    sum_const, nsmul_eq_mul, repr_mass]

private lemma missed_card {r j : Fin n} (ne : r ≠ j) (d : ℕ) :
    ((marks univ r (d + 1)).filter (fun s ↦ j ∉ s)).card = (n - 2).choose d := by
  have eq : (marks univ r (d + 1)).filter (fun s ↦ j ∉ s) = marks (univ.erase j) r (d + 1) := by
    ext s
    simp only [mem_filter, in_marks, subset_univ, true_and]
    constructor
    · rintro ⟨⟨sz, rs⟩, no⟩
      exact ⟨fun i hi ↦ mem_erase.mpr ⟨fun e ↦ no (e ▸ hi), mem_univ _⟩, sz, rs⟩
    · rintro ⟨sub, sz, rs⟩
      exact ⟨⟨sz, rs⟩, fun h ↦ notMem_erase j univ (sub h)⟩
  rw [eq, marks_card _ (mem_erase.mpr ⟨ne, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.sub_sub]

-- Count pairs (marked component, vertex outside it) in both orders.
private lemma missed_ratio {r j : Fin n} (ne : r ≠ j) (d : ℕ) :
    ((marks univ r (d + 1)).filter (fun s ↦ j ∉ s)).card * (n - 1) = (marks univ r (d + 1)).card *
        (n - (d + 1)) := by
  let A := marks univ r (d + 1)
  let H := univ.erase r
  have row (s) (hs : s ∈ A) : (∑ v ∈ H, if v ∉ s then (1 : ℕ) else 0) = n - (d + 1) := by
    have eq : H.filter (fun v ↦ v ∉ s) = sᶜ := by
      ext v
      simp only [H, mem_filter, mem_erase, mem_univ, and_true, mem_compl]
      exact ⟨And.right, fun h ↦ ⟨fun e ↦ h (e ▸ (in_marks.mp hs).2.2), h⟩⟩
    simp only [sum_boole, Nat.cast_id, eq, card_compl, Fintype.card_fin, (in_marks.mp hs).2.1]
  have col (v) (hv : v ∈ H) : (∑ s ∈ A, if v ∉ s then (1 : ℕ) else 0) = (n - 2).choose d := by
    simp only [sum_boole, Nat.cast_id]
    exact missed_card (Ne.symm (mem_erase.mp hv).1) d
  have eq := sum_comm (s := H) (t := A) (f := fun v s ↦ if v ∉ s then (1 : ℕ) else 0)
  rw [sum_congr rfl col, sum_congr rfl row] at eq
  simp only [sum_const, nsmul_eq_mul, H, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at eq
  rw [missed_card ne, mul_comm]
  exact eq

private lemma marked_pair {r j : Fin n} {s : Finset (Fin n)} (hr : r ∈ s) (sz : s.card =
    k) (l : ℕ) (p : I) :
    (G n p).real {w | comp w r = s ∧ size w j = l} = blockMass n k p * (if j ∈ s then (if k =
        l then 1 else 0) else rootMass (n - k) l p) := by
  by_cases js : j ∈ s
  · rw [ite_eq_left js]
    have v (w : Ω n) (h : comp w r = s) : size w j = k := by
      rw [size_eq, comp_same (show j ∈ comp w r from h.symm ▸ js), h, sz]
    by_cases kl : k = l
    · rw [ite_eq_left kl, mul_one, ← marked_one sz hr]
      congr 1
      ext w
      exact ⟨And.left, fun h ↦ ⟨h, (v w h).trans kl⟩⟩
    · rw [ite_eq_right kl, mul_zero, show {w : Ω n | comp w r = s ∧ size w j = l} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr (fun w h ↦ kl ((v w h.1).symm.trans h.2)),
          measureReal_empty]
  · rw [ite_eq_right js]
    let f := lab sᶜ (outside_sz sz)
    obtain ⟨i, ij⟩ := (range_lab sᶜ (outside_sz sz) j).mp (mem_compl.mpr js)
    let T := {w : Ω (n - k) | size w i = l}
    have eq : {w : Ω n | comp w r = s ∧ size w j = l} = {w | comp w r = s ∧ w ∘ liftE f ∈ T} := by
      ext w
      apply and_congr_right
      intro h
      have cl := closed_compl ((cut_iff s w).mp (((block_iff sz w hr).mp h).2))
      change size w j = l ↔ size (w ∘ liftE f) i = l
      rw [← ij, size_eq, size_eq, comp_card_in _ cl]
    rw [eq, marked sz hr p T]
    change _ * (G (n - k) p).real {w | size w i = l} = _
    rw [one_root]

/-- **Two-root deletion formula.** Fix distinct roots and sizes $1\le k<n$ and $l\ge0$.
For the joint size event, multiply the first root's size-$k$ probability by the sum of two terms.
The same-component term is $(k-1)/(n-1)$ if $l=k$ and zero otherwise. The other term is
$(n-k)/(n-1)$ times the size-$l$ root probability on $n-k$ vertices at the same edge probability.
The identity does not divide by the probability of the first event.

Source: two-root split derived here from the component-deletion argument;
compare the second-moment calculation after Frieze–Karoński [§2.1, (2.2)](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem two_root (r j : Fin n) (ne : r ≠ j) (k l : ℕ) (hk : 1 ≤ k) (kn : k < n) (p : I) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | size w r = k ∧ size w j = l} =
      rootMass n k p * ((if k = l then ((k : ℝ) - 1) / ((n : ℝ) - 1) else 0) +
        ((n : ℝ) - k) / ((n : ℝ) - 1) * rootMass (n - k) l p) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let A := marks univ r (d + 1)
  let O := A.filter (fun s ↦ j ∉ s)
  let I' := A.filter (fun s ↦ j ∈ s)
  let X := blockMass n (d + 1) p
  let Y := rootMass (n - (d + 1)) l p
  have h := root_sum r (d + 1) p (fun w ↦ size w j = l)
  rw [sum_congr rfl (fun s hs ↦ marked_pair (in_marks.mp hs).2.2 (in_marks.mp hs).2.1 l p)] at h
  have split : (∑ s ∈ A, X * (if j ∈ s then (if d + 1 = l then 1 else 0) else Y)) = X * (I'.card *
      (if d + 1 = l then 1 else 0) + O.card * Y) := by
    rw [← mul_sum, sum_ite]
    simp only [sum_const, nsmul_eq_mul]
    rfl
  change _ = (∑ s ∈ A, X * (if j ∈ s then (if d + 1 = l then 1 else 0) else Y)) at h
  rw [h, split, ← repr_mass r]
  change _ = (A.card : ℝ) * X * ((if d + 1 = l then (((d + 1 : ℕ) : ℝ) - 1) /
      ((n : ℝ) - 1) else 0) + ((n : ℝ) - (d + 1 : ℕ)) / ((n : ℝ) - 1) * Y)
  have eq := missed_ratio ne d
  change O.card * (n - 1) = A.card * (n - (d + 1)) at eq
  have e := congrArg (fun x : ℕ ↦ (x : ℝ)) eq
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub kn.le] at e
  have cnt : I'.card + O.card = A.card := card_filter_add_card_filter_not ..
  have c := congrArg (fun x : ℕ ↦ (x : ℝ)) cnt
  push_cast at c
  have nz : (n : ℝ) - 1 ≠ 0 := by
    have := (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    linarith
  push_cast
  split_ifs <;> field_simp
  · linear_combination X * (Y - 1) * e + X * ((n : ℝ) - 1) * c
  · linear_combination X * Y * e

private def bits (s : Finset (Pair n)) (e : Pair n) := decide (e ∈ s)

private abbrev graph (s : Finset (Pair n)) := pairGraph (bits s)

-- Relate the sampled edge sets to the spanning trees counted by the matrix-tree API.
private def geom (e : Pair n) : Sym2 (Fin n) :=
    Sym2.mk (card_eq_two.mp e.2).choose (card_eq_two.mp e.2).choose_spec.choose

private lemma geom_set (e : Pair n) : (geom e).toFinset = e.val := by
  rw [geom, Sym2.toFinset_mk_eq]
  exact (card_eq_two.mp e.2).choose_spec.choose_spec.2.symm

private lemma sym_inj {a b : Sym2 (Fin n)} (h : a.toFinset = b.toFinset) : a = b := by
  apply SetLike.ext
  intro i
  simpa only [Sym2.mem_toFinset] using (show i ∈ a.toFinset ↔ i ∈ b.toFinset from h ▸ Iff.rfl)

private lemma geom_edge (i j : Fin n) (h : i ≠ j) : geom (edge i j h) = Sym2.mk i j :=
    sym_inj (by rw [geom_set, Sym2.toFinset_mk_eq]; rfl)

private def enc (H : SimpleGraph (Fin n)) : Finset (Pair n) := by
  classical
  exact univ.filter (fun e ↦ geom e ∈ H.edgeSet)

private lemma enc_graph (s : Finset (Pair n)) : enc (graph s) = s := by
  classical
  ext e
  obtain ⟨i, j, ne, pair⟩ := card_eq_two.mp e.2
  have eq : edge i j ne = e := Subtype.ext pair.symm
  rw [← eq]
  simp only [enc, mem_filter, mem_univ, true_and, geom_edge, SimpleGraph.mem_edgeSet]
  change (∃ h : i ≠ j, decide (edge i j h ∈ s) = true) ↔ _
  simp [ne]

private lemma graph_enc (H : SimpleGraph (Fin n)) : graph (enc H) = H := by
  classical
  ext i j
  by_cases ne : i = j
  · subst j
    simp
  · change (∃ h : i ≠ j, decide (edge i j h ∈ enc H) = true) ↔ _
    simp [enc, geom_edge, ne]

private lemma enc_card (H : SimpleGraph (Fin n)) : (enc H).card = Nat.card H.edgeSet := by
  classical
  rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card]
  apply card_bij (fun e _ ↦ geom e)
  · intro e he
    exact H.mem_edgeFinset.mpr (mem_filter.mp he).2
  · intro e _ f _ h
    exact Subtype.ext (by rw [← geom_set e, ← geom_set f, h])
  · intro f hf
    let e : Pair n := ⟨f.toFinset, H.card_toFinset_mem_edgeFinset ⟨f, hf⟩⟩
    have eq : geom e = f := sym_inj (geom_set e)
    refine ⟨e, ?_, eq⟩
    apply mem_filter.mpr
    rw [eq]
    exact ⟨mem_univ _, H.mem_edgeFinset.mp hf⟩

private def trees (k : ℕ) : Finset (Finset (Pair k)) := by
  classical
  exact univ.filter (fun s ↦ (graph s).IsTree)

private lemma tree_card (hk : 1 ≤ k) : (trees k).card = k ^ (k - 2) := by
  classical
  by_cases h : 2 ≤ k
  · let e : (trees k) ≃ {H : SimpleGraph (Fin k) // H≤⊤ ∧ H.IsTree} := {
      toFun := fun s ↦ ⟨graph s.val, le_top, (mem_filter.mp s.2).2⟩
      invFun := fun H ↦ ⟨enc H.val, mem_filter.mpr ⟨mem_univ _, by rw [graph_enc]; exact H.2.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (enc_graph _)
      right_inv := fun _ ↦ Subtype.ext (graph_enc _) }
    have c := MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.cayley_formula h
    rw [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.numSpanningTrees_eq_card_trees,
      ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at c
    exact c
  · obtain rfl : k = 1 := by
      omega
    have un : (univ : Finset (Pair 1)) = ∅ := card_eq_zero.mp (by simp [Fintype.card_finset_len])
    have e : trees 1 = {∅} := by
      ext s
      have eq : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i _ ↦ notMem_empty i (un ▸ mem_univ i))
      subst s
      simp [trees, SimpleGraph.IsTree.of_subsingleton]
    simp [e]

private lemma size_tree {s : Finset (Pair k)} (h : s ∈ trees k) : s.card = k - 1 := by
  classical
  have e := (show (graph s).IsTree from (mem_filter.mp h).2).ncard_edgeSet_add_one
  rw [← Nat.card_coe_set_eq, ← enc_card, enc_graph, Nat.card_eq_fintype_card, Fintype.card_fin] at e
  omega

private lemma mass_atom (s : Finset (Pair k)) (p : I) :
    (G k p).real {bits s} = (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (k.choose 2 - s.card) := by
  rw [randomSubsetLaw_real_singleton]
  let v (e : Pair k) := if bits s e then (p : ℝ) else 1 - p
  change (∏ e, v e) = _
  rw [← prod_mul_prod_compl s v]
  have on (e) (he : e ∈ s) : v e = (p : ℝ) := by
    simp [v, bits, he]
  have off (e) (he : e ∈ sᶜ) : v e = 1 - p := by
    simp [v, bits, mem_compl.mp he]
  rw [prod_congr rfl on, prod_congr rfl off, prod_const, prod_const, card_compl,
    Fintype.card_finset_len, Fintype.card_fin]

private lemma bits_inj : Function.Injective (bits (n := n)) := by
  intro s t eq
  ext i
  have e := congrFun eq i
  simpa [bits] using e

private lemma tree_sandwich (k : ℕ) (hk : 1 ≤ k) (p : I) :
    (k : ℝ) ^ (k - 2) * (p : ℝ) ^ (k - 1) * (1 - (p : ℝ)) ^ (k.choose 2 - (k - 1)) ≤
        connectedMass k p ∧
    connectedMass k p ≤ (k : ℝ) ^ (k - 2) * (p : ℝ) ^ (k - 1) := by
  classical
  let T := trees k
  let C : Set (Ω k) := {w | (pairGraph w).Connected}
  have sub : (↑(T.image bits) : Set (Ω k)) ⊆ C := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
    exact (show (graph s).IsTree from (mem_filter.mp hs).2).connected
  have cover : C ⊆ ⋃ s ∈ T, containsEvent s := by
    intro w h
    obtain ⟨H, le, tr⟩ := (show (pairGraph w).Connected from h).exists_isTree_le
    apply Set.mem_iUnion₂.mpr
    refine ⟨enc H, mem_filter.mpr ⟨mem_univ _, by rw [graph_enc]; exact tr⟩, ?_⟩
    intro e he
    obtain ⟨x, y, ne, pair⟩ := card_eq_two.mp e.2
    have eq : edge x y ne = e := Subtype.ext pair.symm
    have m := (show geom e ∈ H.edgeSet from (mem_filter.mp he).2)
    rw [← eq, geom_edge, SimpleGraph.mem_edgeSet] at m
    have a := le m
    obtain ⟨_, on⟩ := a
    rw [← eq]
    exact on
  have cardT : (T.card : ℝ) = (k : ℝ) ^ (k - 2) := by
    exact_mod_cast tree_card hk
  have a := measureReal_mono sub (measure_ne_top (G k p) _)
  rw [← sum_measureReal_singleton, sum_image (bits_inj.injOn)] at a
  simp_rw [mass_atom] at a
  rw [sum_congr rfl (fun s hs ↦ by rw [size_tree hs]), sum_const, nsmul_eq_mul, cardT] at a
  have b := (measureReal_mono cover (measure_ne_top (G k p) _)).trans
      (measureReal_biUnion_finset_le _ _)
  simp_rw [randomSubsetLaw_real_containsEvent, prod_const] at b
  rw [sum_congr rfl (fun s hs ↦ congrArg (fun j : ℕ ↦ (p : ℝ) ^ j) (size_tree hs)), sum_const,
    nsmul_eq_mul, cardT] at b
  exact ⟨by simpa only [mul_assoc, C, connectedMass] using a, b⟩

/-- **Tree bounds for connectivity at fixed order.** The lower bound counts graphs
which are exactly trees. The upper bound takes the union over their possible
spanning trees, allowing extra edges. Thus both bounds have the same leading
coefficient even at orders one and two.

Source: Cayley count in Frieze–Karoński,
[§2.1, (2.1)–(2.2), pp. 31–32](https://www.math.cmu.edu/~af1p/Book.pdf#page=41)
and the spanning-tree upper bound
[§2.2, (2.17), p. 41](https://www.math.cmu.edu/~af1p/Book.pdf#page=51). -/
public theorem connected_bounds (k : ℕ) (hk : 1 ≤ k) (p : I) :
    let A := (randomSubsetLaw (fun _ : Pair k ↦ p)).real {w | (pairGraph w).Connected}
    let t := (k : ℝ) ^ (k - 2) * (p : ℝ) ^ (k - 1)
    t * (1 - (p : ℝ)) ^ (k.choose 2 - (k - 1)) ≤ A ∧ A ≤ t := tree_sandwich k hk p

/-- **Borel mass at a fixed component size.** For $k\ge1$ put $b_k(c)=e^{-ck}(ck)^{k-1}/k!$,
and set $b_0(c)=0$. The formula is defined for all real $c$; it describes a probability
mass for a nonnegative rate. For $c>1$ these finite-size atoms need not exhaust the mass.

Source: rooted version of Frieze–Karoński,
[§2.1, (2.10)–(2.11), pp. 37–38](https://www.math.cmu.edu/~af1p/Book.pdf#page=47). -/
@[expose] public def borelMass (c : ℝ) (k : ℕ) :=
  if k = 0 then 0 else Real.exp (-(c * k)) * (c * k) ^ (k - 1) / k.factorial

/-- **Agreement with Poisson branching-process progeny.** For $c\ge0$ and positive $k$ the
finite graph limit atom is the first-passage mass for one ancestor in the
Poisson Galton–Watson walk. This identifies the explicit masses without assuming
a coupling between a finite graph and the branching process.

Source: graph side from Frieze–Karoński,
[§2.1, (2.10)–(2.11)](https://www.math.cmu.edu/~af1p/Book.pdf#page=47);
the branching-process identity is the Borel law. -/
public theorem borel_eq_progeny (c : ℝ≥0) (hk : 1 ≤ k) :
    borelMass c k = MathlibExt.Probability.GaltonWatson.hittingWeight
      (fun j ↦ (poissonMeasure c).real {j}) 1 k := by
  rw [MathlibExt.Probability.GaltonWatson.hittingWeight_poisson_one c hk, borelMass,
    ite_eq_right (by omega)]

-- In an exterior graph of size n-s the edge parameter remains p at the original n.
private lemma shifted_mean {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (s : ℕ) : Tendsto (fun n ↦ ((n - s : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 c) := by
  have e := h.sub ((tendsto_zero_of_tendsto_mul_atTop h).const_mul (s : ℝ))
  rw [mul_zero, sub_zero] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [Nat.cast_sub hn]
  ring

private lemma choose_shift {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (s d : ℕ) : Tendsto (fun n ↦ (n - s).choose d * (p n : ℝ) ^ d) atTop (𝓝 (c ^ d /
    d.factorial)) := by
  have one : Tendsto (fun m : ℕ ↦ (m : ℝ) * (1 / m)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    field_simp
  have b := (tendsto_choose_mul_pow_atTop d one).comp (tendsto_sub_atTop_nat s)
  have e := b.mul ((shifted_mean h s).pow d)
  simp only [one_pow, one_div_mul_eq_div] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop s] with n hn
  change (n - s).choose d * (1 / ((n - s : ℕ) : ℝ)) ^ d * (((n - s : ℕ) : ℝ) * (p n : ℝ)) ^ d = _
  rw [mul_assoc, ← mul_pow]
  have nz : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma cut_limit {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (s k : ℕ) : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ (k * (n - s - k))) atTop (𝓝 (Real.exp (-(c *
    k)))) := by
  have hp := tendsto_zero_of_tendsto_mul_atTop h
  have q : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have base : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) :=
      Real.tendsto_one_add_pow_exp_of_tendsto (by simpa only [← sub_eq_add_neg, mul_neg] using
      h.neg)
  have z := (base.div (q.pow (s + k)) (by simp)).pow k
  rw [one_pow, div_one, ← Real.exp_nat_mul, show (k : ℝ) * -c = -(c * k) by ring] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop (s + k), q.eventually_ne one_ne_zero] with n hn nz
  change (((1 - (p n : ℝ)) ^ n) / ((1 - (p n : ℝ)) ^ (s + k))) ^ k = _
  rw [Nat.sub_sub, Nat.mul_comm k, pow_mul, pow_sub₀ _ nz hn, div_eq_mul_inv]

private lemma scale_factor (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (c ^ (k - 1) / k.pred.factorial) * (k : ℝ) ^ (k - 2) * Real.exp (-(c * k)) = borelMass c k := by
  rw [borelMass, ite_eq_right (by omega)]
  cases k with
  | zero =>
    omega
  | succ d =>
    cases d with
    | zero => simp
    | succ e =>
      simp only [Nat.pred_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Nat.factorial_succ (e + 1), Nat.cast_mul, mul_pow]
      rw [pow_succ (((e + 1 + 1 : ℕ) : ℝ))]
      field_simp

private lemma shifted_law {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (s k : ℕ) (hk : 1 ≤ k) : Tendsto (fun n ↦ rootMass (n - s) k (p n)) atTop
    (𝓝 (borelMass c k)) := by
  let U (n : ℕ) := ((n - (s + 1)).choose (k - 1) : ℝ) * (p n : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 2) *
      (1 - (p n : ℝ)) ^ (k * (n - s - k))
  have u : Tendsto U atTop (𝓝 (borelMass c k)) := by
    have v := ((choose_shift h (s + 1) (k - 1)).mul_const ((k : ℝ) ^ (k - 2))).mul (cut_limit h s k)
    rw [← scale_factor c k hk]
    exact v
  have q : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_zero_of_tendsto_mul_atTop h)
  have l := u.mul (q.pow (k.choose 2 - (k - 1)))
  rw [one_pow, mul_one] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (s + k)] with n hn <;> rw [rootMass, ite_eq_left ⟨hk,
      by omega⟩] <;> dsimp only [U] <;> rw [Nat.sub_sub n s 1] <;> have a :=
      tree_sandwich k hk (p n) <;> have factor :
      0 ≤ ((n - (s + 1)).choose (k - 1) : ℝ) * (1 - (p n : ℝ)) ^ (k * (n - s - k)) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (p n).2.2) _)
  · change _ ≤ _ * _ * connectedMass k (p n)
    convert! mul_le_mul_of_nonneg_left a.1 factor using 1
    ring
  · change _ * _ * connectedMass k (p n) ≤ _
    convert! mul_le_mul_of_nonneg_left a.2 factor using 1
    ring

/-- **Component-size law of a named root.** At any fixed positive size $k$, the
probability tends to the Borel atom if $np_n\to c$. The root may be chosen
deterministically at each size. We index graphs by $n+1$ to have a root even at
index zero. This is a fixed-$k$ law, including the critical case $c=1$.

Source: rooted limit from the Cayley tree contribution in Frieze–Karoński,
[§2.1, (2.10)–(2.11), pp. 37–38](https://www.math.cmu.edu/~af1p/Book.pdf#page=47). -/
public theorem named_root_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (r : (n : ℕ) → Fin (n + 1)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair (n + 1) ↦ p (n + 1))).real
      {w | size w (r n) = k}) atTop (𝓝 (borelMass c k)) := by
  simp_rw [one_root]
  simpa only [Nat.sub_zero, Function.comp_def] using (shifted_law h 0 k hk).comp
      (tendsto_add_atTop_nat 1)

private def joint (n k l : ℕ) (p : I) :=
    rootMass n k p * ((if k = l then ((k : ℝ) - 1) / ((n : ℝ) - 1) else 0) + ((n : ℝ) - k) /
    ((n : ℝ) - 1) * rootMass (n - k) l p)

private lemma joint_limit {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (hk : 1 ≤ k) (hl : 1 ≤ l) : Tendsto (fun n ↦ joint n k l (p n)) atTop (𝓝 (borelMass c k *
    borelMass c l)) := by
  have big : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  have z (x : ℝ) : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp big).const_mul x
  have a : Tendsto (fun n : ℕ ↦ if k = l then ((k : ℝ) - 1) /
      ((n : ℝ) - 1) else 0) atTop (𝓝 0) := by
    split_ifs
    · exact z _
    · exact tendsto_const_nhds
  have b : Tendsto (fun n : ℕ ↦ ((n : ℝ) - k) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have f := (tendsto_const_nhds (x := (1 : ℝ))).add (z (1 - k))
    rw [add_zero] at f
    apply f.congr'
    filter_upwards [big.eventually_ne_atTop 0] with n nz
    field_simp
    ring
  have v := (shifted_law h 0 k hk).mul (a.add (b.mul (shifted_law h k l hl)))
  simpa only [Nat.sub_zero, one_mul, zero_add, joint] using v

/-- **Distinct roots have asymptotically independent finite sizes.** In $G(n,p_n)$ with
$np_n\to c$, the joint probability of fixed positive sizes $k,l$ tends to $b_k(c)b_l(c)$.
The named roots can vary deterministically with the graph order, but must remain distinct.
They are measured in the same sampled graph; finite-order independence is not assumed.

Source: derived here by deleting the first marked component; compare the disjoint-
component calculation in Frieze–Karoński,
[§2.1, pp. 32–33](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem two_root_limit (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (r t : (n : ℕ) → Fin (n + 2)) (ne : ∀ n, r n ≠ t n)
    (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair (n + 2) ↦ p (n + 2))).real
      {w | size w (r n) = k ∧ size w (t n) = l}) atTop (𝓝 (borelMass c k * borelMass c l)) := by
  apply ((joint_limit h hk hl).comp (tendsto_add_atTop_nat 2)).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (two_root _ _ (ne n) _ _ hk (by omega) _).symm

/-- **Empirical vertex fraction at size $k$.** Each vertex in a component of order
$k$ contributes once. This is $k/n$ times the number of such components, not their
unweighted count. With no vertices the fraction is zero. In a nonempty edgeless graph
the size-one fraction is one.

Source: rooted form of the component counts in Frieze–Karoński,
[§2.1, (2.10)–(2.11)](https://www.math.cmu.edu/~af1p/Book.pdf#page=47). -/
@[expose] public def fraction (w : Pair n → Bool) (k : ℕ) : ℝ :=
  ((univ.filter (fun i ↦ size w i = k)).card : ℝ) / n

private def flag (i : Fin n) (k : ℕ) (w : Ω n) : ℝ := if size w i = k then 1 else 0

private lemma fraction_sum (w : Ω n) (k) : fraction w k = (∑ i, flag i k w) / n := by
  simp [fraction, flag]

private lemma flag_mean (r : Fin n) (k : ℕ) (p : I) :
    (∫ w, flag r k w ∂G n p) = rootMass n k p := by
  rw [← one_root r k p, ← integral_indicator_one (Set.toFinite _).measurableSet]
  apply integral_congr_ae
  exact .of_forall (fun w ↦ by simp [flag, Set.indicator_apply])

private lemma first (n k : ℕ) (p : I) (hn : 0 < n) :
    (∫ w, fraction w k ∂G n p) = rootMass n k p := by
  simp_rw [fraction_sum, integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    flag_mean]
  simp
  field_simp

private lemma second (n k : ℕ) (p : I) (hk : 1 ≤ k) (kn : k < n) :
    (∫ w, (fraction w k) ^ 2 ∂G n p) = rootMass n k p / n + ((n : ℝ) - 1) / n * joint n k k p := by
  have sq (w : Ω n) : (fraction w k) ^ 2 = (∑ i, ∑ j, flag i k w * flag j k w) / (n : ℝ) ^ 2 := by
    rw [fraction_sum, div_pow, pow_two (∑ i, flag i k w), sum_mul]
    simp_rw [mul_sum]
  have xy (i j : Fin n) : (∫ w, flag i k w * flag j k w ∂G n p) = if i =
      j then rootMass n k p else joint n k k p := by
    by_cases eq : i = j
    · subst j
      rw [ite_eq_left rfl, ← flag_mean i k p]
      apply integral_congr_ae
      exact .of_forall (fun w ↦ by by_cases h : size w i = k <;> simp [flag, h])
    · rw [ite_eq_right eq]
      change _ = rootMass n k p * _
      rw [← two_root i j eq k k hk kn p, ← integral_indicator_one (Set.toFinite _).measurableSet]
      apply integral_congr_ae
      exact .of_forall (fun w ↦ by by_cases a : size w i = k <;> by_cases b : size w j = k <;>
          simp [flag, a, b])
  simp_rw [sq, integral_div, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), xy]
  have row (i : Fin n) : (∑ j, if i = j then rootMass n k p else joint n k k p) = rootMass n k p +
      ((n : ℝ) - 1) * joint n k k p := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true]
    rw [sum_congr rfl (g := fun _ ↦ joint n k k p) (fun j hj ↦ ite_eq_right (Ne.symm
      (mem_erase.mp hj).1)), sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n)]
    simp [add_comm]
  simp_rw [row]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **Finite first and second moments of the vertex fraction.** At fixed size
$1\le k<n$, write $a=P_n(k)$ and $b=P_{n-k}(k)$ at the same edge probability.
The fraction has mean $a$ and second moment $a[k/n+(1-k/n)b]$. The term $k/n$
includes both the diagonal and the other vertices of the first root's component.

Source: derived here by summing the two-root deletion identity; compare
Frieze–Karoński, [§2.1, pp. 32–33](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem fraction_moments (n k : ℕ) (hk : 1 ≤ k) (kn : k < n) (p : I) :
    let μ := randomSubsetLaw (fun _ : Pair n ↦ p)
    let a := rootMass n k p
    (∫ w, fraction w k ∂μ) = a ∧ (∫ w, (fraction w k) ^ 2 ∂μ) =
      a * (k / (n : ℝ) + ((n : ℝ) - k) / n * rootMass (n - k) k p) := by
  intro μ a
  refine ⟨first _ _ _ (by omega), ?_⟩
  rw [second _ _ _ hk kn, joint, ite_eq_left rfl]
  have nn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have pos : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  dsimp only [a]
  field_simp [sub_ne_zero.mpr pos.ne']
  ring

/-- **Mean-square concentration of the component-size profile.** In $G(n,p_n)$ with
$np_n\to c$, fix $k\ge1$. The expected squared difference between the size-$k$ vertex
fraction and $b_k(c)$ tends to zero. This holds below, at and above $c=1$; it makes no assertion
about components of growing order or uniqueness of a giant component.

Source: derived here from the two-root deletion identity and the tree contribution
in Frieze–Karoński, [§2.1, (2.10)–(2.11)](https://www.math.cmu.edu/~af1p/Book.pdf#page=47). -/
public theorem fraction_mean_square (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c))
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n ↦ ∫ w, (fraction w k - borelMass c k) ^ 2
      ∂randomSubsetLaw (fun _ : Pair n ↦ p n)) atTop (𝓝 0) := by
  let b := borelMass c k
  have mu := shifted_law h 0 k hk
  simp only [Nat.sub_zero] at mu
  have inv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have diag := mu.mul inv
  rw [mul_zero] at diag
  have ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
    have e := (tendsto_const_nhds (x := (1 : ℝ))).sub inv
    rw [sub_zero] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have m2 := diag.add (ratio.mul (joint_limit h hk hk))
  rw [one_mul, zero_add] at m2
  have v := ((m2.sub (mu.const_mul (2 * b))).add_const (b ^ 2))
  change Tendsto _ _ (𝓝 (b * b - 2 * b * b + b ^ 2)) at v
  rw [show b * b - 2 * b * b + b ^ 2 = 0 by ring] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  have eq (w : Ω n) : (fraction w k - b) ^ 2 = (fraction w k) ^ 2 - 2 * b * fraction w k +
      b ^ 2 := by
    ring
  change _=∫ w, (fraction w k - b) ^ 2 ∂G n (p n)
  simp_rw [eq]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, one_smul, second _ _ _ hk hn, first _ _ _ (by omega)]
  ring

end MathlibExt.Combinatorics.RootComponentProfile
