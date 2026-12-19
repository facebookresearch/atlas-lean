/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
public import MathlibExt.Probability.Combinatorics.SecondMomentMethod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum density and the appearance of a fixed subgraph

The fraction of edges per vertex is maximized over all subgraphs, not just the whole
template. Below threshold we count restrictions of embeddings to a maximizing vertex
set, avoiding the multiplicity of possible extensions. Above threshold we use just the
copies obtained by selecting a single host vertex from each of several disjoint blocks.
Two such copies share exactly the edges spanned by their agreeing coordinates. This
also covers disconnected templates and templates with isolated vertices.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors’ PDF dated
8 December 2026, §5.1, Lemma 5.1 and Theorem 5.3, pp. 81–84. The book credits B. Bollobás,
*Random graphs* (1981), for the general threshold and A. Ruciński and A. Vince, *Strongly
balanced graphs and random graphs* (1986), for its short proof. The block argument here
replaces enumeration of unlabeled overlaps by counting assignments on free coordinates.
-/

noncomputable section
namespace MathlibExt.Combinatorics.FixedSubgraphThreshold
open Finset MeasureTheory ProbabilityTheory Filter Real unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped SimpleGraph Topology

variable {k n m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
local notation "Gμ[" n ", " p "]" => randomSubsetLaw (fun _ : Pair n ↦ p)

/-- **Edges of a fixed template in the pair-coordinate model.** These are the unordered
vertex pairs required to be present for a non-induced copy; other pairs need not be absent.

Source: pair encoding for Frieze and Karoński, *Introduction to Random Graphs*, authors’ PDF
of 8 December 2026, [§5.1, pp. 81–83](https://www.math.cmu.edu/~af1p/Book.pdf#page=91). -/
@[expose] public def requiredEdges : Finset (Pair k) :=
  univ.filter fun e ↦ ∃ x ∈ e.val, ∃ y ∈ e.val, H.Adj x y
private abbrev inside (S : Finset (Fin k)) := (requiredEdges H).filter (fun e ↦ e.val ⊆ S)

/-- **Maximum subgraph density.** Maximize the edge count divided by the vertex count
over vertex subsets, counting all template edges inside each subset. The empty subset
has density zero. This equals the maximum over all subgraphs, since deleting edges at a
fixed vertex set cannot increase its density. This is edges per vertex, not average degree.

Source: A. Frieze and M. Karoński,
[§5.1, (5.1)–(5.2), pp. 81–83](https://www.math.cmu.edu/~af1p/Book.pdf#page=93). -/
@[expose] public def maxDensity : ℚ :=
  univ.sup' univ_nonempty fun S : Finset (Fin k) ↦
    (((requiredEdges H).filter (fun e ↦ e.val ⊆ S)).card : ℚ) / S.card

private def move {v h : ℕ} (f : Fin v ↪ Fin h) : Pair v ↪ Pair h where
  toFun e := ⟨e.val.map f, by rw [card_map, e.property]⟩
  inj' := fun _ _ eq ↦ Subtype.ext (Finset.map_injective f (congrArg Subtype.val eq))
private lemma mem_req {x y : Fin k} (ne : x ≠ y) :
    (⟨{x, y}, card_pair ne⟩ : Pair k) ∈ requiredEdges H ↔ H.Adj x y := by
  simp [requiredEdges, H.adj_comm, or_self]

private lemma movepair (f : Fin k ↪ Fin n) {x y : Fin k} (ne : x ≠ y) :
    move f ⟨{x, y}, card_pair ne⟩ = ⟨{f x, f y}, card_pair (f.injective.ne ne)⟩ := by
  apply Subtype.ext; change ({x, y} : Finset _).map f = _; simp
private lemma map_congr {a b : Fin k ↪ Fin n} {e : Pair k} (eq : ∀ i ∈ e.val, a i = b i) :
    move a e = move b e := by
  apply Subtype.ext; change e.val.map a = e.val.map b
  ext j; simp only [Finset.mem_map]
  exact exists_congr fun i ↦ and_congr_right (fun hi ↦ by rw [eq i hi])
private lemma embedding_iff (w : Pair n → Bool) (a : Fin k ↪ Fin n) :
    H ≤ (pairGraph w).comap a ↔ w ∈ containsEvent ((requiredEdges H).map (move a)) := by
  constructor
  · intro hom e he; obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨i, j, ne, eq⟩ := card_eq_two.mp s.property
    have es : s = ⟨{i, j}, card_pair ne⟩ := Subtype.ext eq; subst s
    obtain ⟨_, yes⟩ := hom ((mem_req H ne).mp hs); rwa [movepair]
  · intro ok i j edge
    have ij := edge.ne
    refine ⟨a.injective.ne ij, ?_⟩; rw [← movepair a ij]
    exact ok _ (Finset.mem_map.mpr ⟨_, (mem_req H ij).mpr edge, rfl⟩)

private lemma copy_iff (w : Pair n → Bool) :
    H ⊑ pairGraph w ↔ ∃ a : Fin k ↪ Fin n, w ∈ containsEvent ((requiredEdges H).map (move a)) :=
  SimpleGraph.isContained_iff_exists_le_comap.trans (exists_congr (embedding_iff H w))

private lemma copy_equiv (w : Pair n → Bool) :
    Nonempty (H.Copy (pairGraph w) ≃ {a : Fin k ↪ Fin n //
      w ∈ containsEvent ((requiredEdges H).map (move a))}) := by
  refine ⟨{ toFun := fun f ↦ ⟨f.toEmbedding, (embedding_iff H w f.toEmbedding).mp f.toHom.le_comap⟩
            invFun := fun a ↦ ⟨⟨a.val, ((embedding_iff H w a.val).mpr a.property ·)⟩,
              a.val.injective⟩
            left_inv := fun _ ↦ SimpleGraph.Copy.ext (fun _ ↦ rfl)
            right_inv := fun _ ↦ Subtype.ext (Function.Embedding.ext (fun _ ↦ rfl)) }⟩

/-- **Mean number of labeled copies.** Counting each injective adjacency-preserving map
once, the expected `labelledCopyCount` of $H$ in $G(n,p)$ is the falling factorial
$(n)_k$ times $p^{e(H)}$. In particular the expectation alone need not give the
appearance threshold for an unbalanced graph.

Source: labeled form of Frieze and Karoński,
[§5.1, Lemma 5.1 and proof, pp. 81–82](https://www.math.cmu.edu/~af1p/Book.pdf#page=91);
the source divides by the automorphism count for unlabeled copies. -/
public theorem mean_labelledCopyCount (n : ℕ) (p : I) :
    (∫ w, ((pairGraph w).labelledCopyCount H : ℝ) ∂Gμ[n, p]) =
      (n.descFactorial k : ℝ) * (p : ℝ) ^ (requiredEdges H).card := by
  classical
  let E (a : Fin k ↪ Fin n) := containsEvent ((requiredEdges H).map (move a))
  have eq (w : Pair n → Bool) : ((pairGraph w).labelledCopyCount H : ℝ) =
      ∑ a, (E a).indicator (fun _ ↦ (1 : ℝ)) w := by
    calc
      _ = (Fintype.card {a : Fin k ↪ Fin n // w ∈ E a} : ℝ) := by
        unfold SimpleGraph.labelledCopyCount; apply congrArg Nat.cast
        simp only [← Nat.card_eq_fintype_card]; exact Nat.card_congr (copy_equiv H w).some
      _ = _ := by rw [Fintype.card_subtype]; simp [Set.indicator_apply]
  simp_rw [eq]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have m (a : Fin k ↪ Fin n) : (∫ w, (E a).indicator (fun _ ↦ (1 : ℝ)) w ∂Gμ[n, p]) =
      (p : ℝ) ^ (requiredEdges H).card := by
    change (∫ w, (E a).indicator (1 : (Pair n → Bool) → ℝ) w ∂Gμ[n, p]) = _
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    simp [E, randomSubsetLaw_real_containsEvent]
  simp_rw [m]; simp [Fintype.card_embedding_eq, nsmul_eq_mul]

/-- **First-moment obstruction from any subset.** For each set $S$ of template vertices
and $e(S)$ required edges on them, the probability that the host contains the entire
template is at most $n^{|S|}p^{e(S)}$. One need not count extensions of $S$ to the rest
of the template; this matters for unbalanced templates.

Source: Frieze and Karoński,
[§5.1, Theorem 5.3, p. 83](https://www.math.cmu.edu/~af1p/Book.pdf#page=93),
first-moment argument for the densest subgraph; the bound here applies to every subset. -/
public theorem appearance_le (S : Finset (Fin k)) (n : ℕ) (p : I) :
    Gμ[n, p].real {w | H ⊑ pairGraph w} ≤
      (n : ℝ) ^ S.card * (p : ℝ) ^ ((requiredEdges H).filter (fun e ↦ e.val ⊆ S)).card := by
  classical
  let ext (f : S → Fin n) (a : Fin k ↪ Fin n) := ∀ i : S, a i = f i
  -- One representative extension per restriction; any copy with that restriction has
  -- exactly the same required edges inside the restricted vertex set.
  let E (f : S → Fin n) : Set (Pair n → Bool) :=
    if h : ∃ a, ext f a then containsEvent ((inside H S).map (move h.choose)) else ∅
  have cover : {w | H ⊑ pairGraph w} ⊆ ⋃ f ∈ (univ : Finset (S → Fin n)), E f := by
    intro w hw; obtain ⟨a, yes⟩ := (copy_iff H w).mp hw
    let f (i : S) := a i; have ex : ∃ a, ext f a := ⟨a, fun _ ↦ rfl⟩
    apply Set.mem_biUnion (mem_univ f); dsimp only [E]; rw [dite_eq_left ex]; intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp he; obtain ⟨req, sub⟩ := mem_filter.mp hs
    have eq : move ex.choose s = move a s := map_congr (fun i hi ↦ ex.choose_spec ⟨i, sub hi⟩)
    exact yes _ (Finset.mem_map.mpr ⟨s, req, eq.symm⟩)
  refine (measureReal_mono cover (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : S → Fin n, (p : ℝ) ^ (inside H S).card := by
      apply sum_le_sum; intro f _; unfold E; split_ifs
      · simp [randomSubsetLaw_real_containsEvent]
      · simp [(pow_nonneg p.2.1 _)]
    _ = _ := by simp [nsmul_eq_mul]

private abbrev Choice (k m : ℕ) := Fin k → Fin m
private def pick (C : Fin k × Fin m ↪ Fin n) (a : Choice k m) : Fin k ↪ Fin n where
  toFun i := C (i, a i)
  inj' := fun _ _ h ↦ congrArg Prod.fst (C.injective h)
private abbrev need (C : Fin k × Fin m ↪ Fin n) (a : Choice k m) :=
  (requiredEdges H).map (move (pick C a))
private def agree (a b : Choice k m) := univ.filter fun i ↦ a i = b i

private lemma common (C : Fin k × Fin m ↪ Fin n) (a b : Choice k m) :
    need H C a ∩ need H C b = (inside H (agree a b)).map (move (pick C a)) := by
  ext e; constructor
  · intro h; obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (mem_inter.mp h).1
    obtain ⟨r, _, eq⟩ := Finset.mem_map.mp (mem_inter.mp h).2
    apply Finset.mem_map.mpr; refine ⟨s, mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    intro i hi; have eq' : r.val.map (pick C b) = s.val.map (pick C a) := congrArg Subtype.val eq
    have isin : pick C a i ∈ r.val.map (pick C b) := eq' ▸ mem_map_of_mem _ hi
    obtain ⟨j, _, match'⟩ := Finset.mem_map.mp isin
    have pair : (j, b j) = (i, a i) := C.injective match'
    obtain rfl : j = i := congrArg Prod.fst pair
    exact mem_filter.mpr ⟨mem_univ _, (congrArg Prod.snd pair).symm⟩
  · intro h; obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp h; obtain ⟨req, sub⟩ := mem_filter.mp hs
    refine mem_inter.mpr ⟨Finset.mem_map.mpr ⟨s, req, rfl⟩, Finset.mem_map.mpr ⟨s, req, ?_⟩⟩
    exact map_congr fun i hi ↦ congrArg (fun z ↦ C (i, z)) (mem_filter.mp (sub hi)).2.symm
private lemma union_size (C : Fin k × Fin m ↪ Fin n) (a b : Choice k m) :
    (need H C a ∪ need H C b).card = 2 * (requiredEdges H).card - (inside H (agree a b)).card := by
  have e := card_union_add_card_inter (need H C a) (need H C b)
  rw [common] at e; simp only [card_map] at e; omega
private lemma overlap_num (a : Choice k m) (S : Finset (Fin k)) :
    (univ.filter (fun b ↦ agree a b = S)).card ≤ m ^ (k - S.card) := by
  let rest (b : Choice k m) (i : ↥Sᶜ) := b i
  have h : (univ.filter (fun b ↦ agree a b = S)).card ≤ (univ : Finset (↥Sᶜ → Fin m)).card := by
    apply card_le_card_of_injOn rest (fun _ _ ↦ mem_univ _); intro b hb c hc eq; funext i
    by_cases hi : i ∈ S
    · have p {d} (hd : d ∈ univ.filter (fun b ↦ agree a b = S)) : a i = d i := by
        have e := (mem_filter.mp hd).2; rw [← e] at hi; exact (mem_filter.mp hi).2
      exact (p hb).symm.trans (p hc)
    · exact congrFun eq ⟨i, mem_compl.mpr hi⟩
  simpa [Fintype.card_fun, card_compl] using h

private lemma inside_le (S : Finset (Fin k)) : (inside H S).card ≤ (requiredEdges H).card :=
  card_filter_le ..
private lemma inside_all : inside H univ = requiredEdges H := by ext; simp [inside]
private lemma agree_full {a b : Choice k m} : agree a b = univ ↔ a = b := by
  constructor
  · intro h; funext i; have e : i ∈ agree a b := h ▸ mem_univ _; exact (mem_filter.mp e).2
  · rintro rfl; simp [agree]

/-- **Joint law of two labeled transversals.** Give each template vertex its own block of
$m$ host vertices using an injection $C$. For two choices of one vertex per block, the
probability that both copies occur is $p^{2e(H)-e(S)}$, where $S$ is their set of agreeing
coordinates. Disagreeing choices from different blocks cannot identify an edge.

Source: transversal version proved here of the overlap calculation in Frieze and Karoński,
[§5.1, (5.3)–(5.5), p. 84](https://www.math.cmu.edu/~af1p/Book.pdf#page=94), which counts
unrestricted copies instead. -/
public theorem transversal_joint (C : Fin k × Fin m ↪ Fin n) (a b : Fin k → Fin m) (p : I) :
    Gμ[n, p].real {w | (∀ i j, H.Adj i j → (pairGraph w).Adj (C (i, a i)) (C (j, a j))) ∧
      ∀ i j, H.Adj i j → (pairGraph w).Adj (C (i, b i)) (C (j, b j))} =
        (p : ℝ) ^ (2 * (requiredEdges H).card -
          ((requiredEdges H).filter fun e ↦ ∀ i ∈ e.val, a i = b i).card) := by
  have req (d : Choice k m) (w : Pair n → Bool) :
      (∀ i j, H.Adj i j → (pairGraph w).Adj (C (i, d i)) (C (j, d j))) ↔
        w ∈ containsEvent (need H C d) := embedding_iff H w (pick C d)
  have eq : {w | (∀ i j, H.Adj i j → (pairGraph w).Adj (C (i, a i)) (C (j, a j))) ∧
      ∀ i j, H.Adj i j → (pairGraph w).Adj (C (i, b i)) (C (j, b j))} =
        containsEvent (need H C a) ∩ containsEvent (need H C b) := by
    ext; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, req]
  rw [eq, containsEvent_inter, randomSubsetLaw_real_containsEvent, prod_const, union_size]; congr 2
  apply congrArg Finset.card; ext; simp [inside, agree, Finset.subset_iff]

private lemma quotient_term {m s l e d : ℕ} {p : ℝ} (mp : 0 < m) (pp : 0 < p)
    (sl : s ≤ l) (de : d ≤ e) :
    (m : ℝ) ^ l * ((m : ℝ) ^ (l - s) * p ^ (2 * e - d)) =
      ((m : ℝ) ^ l * p ^ e) ^ 2 * (1 / ((m : ℝ) ^ s * p ^ d)) := by
  have mpos : 0 < (m : ℝ) := Nat.cast_pos.mpr mp
  have e1 : (m : ℝ) ^ (l - s) * (m : ℝ) ^ s = (m : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel sl]
  have e2 : p ^ (2 * e - d) * p ^ d = (p ^ e) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul, Nat.mul_comm]
  rw [mul_one_div, eq_div_iff (by positivity)]; calc
    _ = (m : ℝ) ^ l * ((m : ℝ) ^ (l - s) * (m : ℝ) ^ s) * (p ^ (2 * e - d) * p ^ d) := by ring
    _ = _ := by rw [e1, e2]; ring

/-- **Finite upper bound on absence.** Let $H$ have at least one edge and suppose the
host has room for $k$ disjoint blocks of size $m>0$, one per template vertex. For $p>0$,
the probability of no copy is at most the sum of $1/(m^{|S|}p^{e(S)})$ over the vertex
subsets $S$ spanning at least one edge. The full subset accounts for the diagonal.

Source: block-transversal version proved here of the second-moment bound in Frieze and
Karoński,
[§5.1, Theorem 5.3, (5.4)–(5.5), p. 84](https://www.math.cmu.edu/~af1p/Book.pdf#page=94). -/
public theorem absence_le (hedge : (requiredEdges H).Nonempty) (room : k * m ≤ n) (mp : 0 < m)
    (p : I) (pp : 0 < (p : ℝ)) :
    Gμ[n, p].real {w | ¬ H ⊑ pairGraph w} ≤
      ∑ S : Finset (Fin k) with ((requiredEdges H).filter fun e ↦ e.val ⊆ S).Nonempty,
      1 / ((m : ℝ) ^ S.card * (p : ℝ) ^ ((requiredEdges H).filter fun e ↦ e.val ⊆ S).card) := by
  classical
  let C := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb room)
  let E (a : Choice k m) := containsEvent (need H C a)
  let G : SimpleGraph (Choice k m) := {
    Adj := fun a b ↦ a ≠ b ∧ (inside H (agree a b)).Nonempty
    symm := ⟨fun a b h ↦ ⟨Ne.symm h.1, by simpa [agree, eq_comm] using h.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩}
  let e := (requiredEdges H).card; let N := (m : ℝ) ^ k; let M := N * (p : ℝ) ^ e
  let U := univ.filter (fun S : Finset (Fin k) ↦ (inside H S).Nonempty)
  let F (S : Finset (Fin k)) := (p : ℝ) ^ (2 * e - (inside H S).card)
  let B (S : Finset (Fin k)) := (m : ℝ) ^ (k - S.card) * F S
  let R (S : Finset (Fin k)) := 1 / ((m : ℝ) ^ S.card * (p : ℝ) ^ (inside H S).card)
  have mc : 0 < (m : ℝ) := Nat.cast_pos.mpr mp
  have npos : 0 < N := pow_pos mc _; have mpos : 0 < M := mul_pos npos (pow_pos pp _)
  have card : (Fintype.card (Choice k m) : ℝ) = N := by simp [Choice, N]
  have one a : Gμ[n, p].real (E a) = (p : ℝ) ^ e := by
    simp [E, need, randomSubsetLaw_real_containsEvent, e]
  have both a b : Gμ[n, p].real (E a ∩ E b) = F (agree a b) := by
    simp only [E, containsEvent_inter, randomSubsetLaw_real_containsEvent,
      prod_const, union_size, F, e]
  have mean : expectedCount Gμ[n, p] E = M := by
    simp only [expectedCount, one, sum_const, card_univ, nsmul_eq_mul, card]; rfl
  have full : univ ∈ U := mem_filter.mpr ⟨mem_univ _, by simpa [inside_all] using hedge⟩
  have rem (a) :
      ∑ b, (if G.Adj a b then Gμ[n, p].real (E a ∩ E b) else 0) ≤ ∑ S ∈ U.erase univ, B S := by
    calc
      _ ≤ ∑ b, ∑ S ∈ U.erase univ, (if agree a b = S then F S else 0) := by
        apply sum_le_sum; intro b _; split_ifs with adj
        · have ok : agree a b ∈ U.erase univ :=
            mem_erase.mpr ⟨fun h ↦ adj.1 (agree_full.mp h), mem_filter.mpr ⟨mem_univ _, adj.2⟩⟩
          simp [ok, both]
        · exact sum_nonneg (fun S _ ↦ by split_ifs; exacts [(pow_pos pp _).le, le_rfl])
      _ = ∑ S ∈ U.erase univ, ((univ.filter (fun b ↦ agree a b = S)).card : ℝ) * F S := by
        rw [sum_comm]; simp [sum_ite, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro S _; apply mul_le_mul_of_nonneg_right _ (pow_pos pp _).le
        exact_mod_cast overlap_num a S
  have bd := measureReal_forall_not_mem_le (μ := Gμ[n, p]) E
    (fun _ ↦ (Set.toFinite _).measurableSet) G (fun a b ne non ↦ by
    have empty : inside H (agree a b) = ∅ := not_nonempty_iff_eq_empty.mp (fun h ↦ non ⟨ne, h⟩)
    rw [both, one, one]; simp [F, empty, two_mul, pow_add]) (mean ▸ mpos)
  have sub : {w | ¬ H ⊑ pairGraph w} ⊆ {w | ∀ a, w ∉ E a} :=
    fun w hw a ha ↦ hw ((copy_iff H w).mpr ⟨pick C a, ha⟩)
  apply (measureReal_mono sub (measure_ne_top _ _)).trans (bd.trans ?_)
  rw [mean]; apply (div_le_iff₀ (sq_pos_of_pos mpos)).mpr
  -- The second-moment lemma counts off-diagonal dependent pairs. Restoring the full
  -- agreement set recovers precisely its separate diagonal term.
  have dep : dependentPairSum Gμ[n, p] E G ≤ N * ∑ S ∈ U.erase univ, B S := by
    exact (sum_le_sum (fun a _ ↦ rem a)).trans_eq
      (by simp only [sum_const, card_univ, nsmul_eq_mul, card])
  have all : B univ = (p : ℝ) ^ e := by simp [B, F, inside_all, e, two_mul]
  have joint S : N * B S = M ^ 2 * R S :=
    quotient_term mp pp (card_le_univ S |>.trans_eq (Fintype.card_fin _)) (inside_le H S)
  change M + _ ≤ (∑ S ∈ U, R S) * M ^ 2
  calc
    _ ≤ M + N * ∑ S ∈ U.erase univ, B S := add_le_add le_rfl dep
    _ = N * (∑ S ∈ U, B S) := by rw [← sum_erase_add U B full, all]; dsimp [M]; ring
    _ = _ := by
      rw [Finset.mul_sum, sum_mul]
      exact sum_congr rfl fun S _ ↦ (joint S).trans (mul_comm ..)

private lemma has_edges (hne : H ≠ ⊥) : (requiredEdges H).Nonempty := by
  obtain ⟨x, y, h⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne; exact ⟨_, (mem_req H h.ne).mpr h⟩
private lemma empty_inside : inside H ∅ = ∅ := by
  ext e; simp only [inside, mem_filter, subset_empty, notMem_empty, iff_false]; rintro ⟨_, he⟩
  have h := e.property; rw [he, card_empty] at h; omega
private lemma kpos (he : (requiredEdges H).Nonempty) : 0 < k := by
  obtain ⟨e, _⟩ := he; have le := card_le_univ e.val; rw [e.property, Fintype.card_fin] at le; omega
private lemma s_pos {S : Finset (Fin k)} (he : (inside H S).Nonempty) : 0 < S.card := by
  by_contra! h; have ez := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  rw [ez, empty_inside] at he; exact not_nonempty_empty he
private lemma density_le (S : Finset (Fin k)) : ((inside H S).card : ℚ) / S.card ≤ maxDensity H :=
  Finset.le_sup' (fun T : Finset (Fin k) ↦ ((inside H T).card : ℚ) / T.card) (mem_univ S)
private lemma positive (he : (requiredEdges H).Nonempty) : 0 < maxDensity H := by
  have h := density_le H univ; rw [inside_all, card_univ, Fintype.card_fin] at h
  exact (div_pos (Nat.cast_pos.mpr (card_pos.mpr he)) (Nat.cast_pos.mpr (kpos H he))).trans_le h

/-- **Maximum-density certificate.** For a nonnegative rational $d$, $m(H)\le d$ if and
only if every subgraph on a vertex set $S$ with edge set $F$ satisfies $|F|\le d|S|$.
It suffices to check the full induced edge set on each $S$.

Source: Frieze and Karoński, [§5.1, (5.2), p. 83](https://www.math.cmu.edu/~af1p/Book.pdf#page=93),
with finite edge and vertex sets made explicit. -/
public theorem maxDensity_le_iff (d : ℚ) (hd : 0 ≤ d) : maxDensity H ≤ d ↔
    ∀ (S : Finset (Fin k)) (F : Finset (Pair k)), F ⊆ requiredEdges H → (∀ e ∈ F, e.val ⊆ S) →
      (F.card : ℚ) ≤ d * S.card := by
  constructor
  · intro top S F sub endpoint
    have incl : F ⊆ inside H S := fun e he ↦ mem_filter.mpr ⟨sub he, endpoint e he⟩
    apply (Nat.cast_le.mpr (card_le_card incl)).trans; by_cases h : S = ∅
    · subst S; simp [empty_inside]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))).mp
        ((density_le H S).trans top)
  · intro all; unfold maxDensity; apply Finset.sup'_le; intro S _; by_cases h : S = ∅
    · subst S; simpa using hd
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))).mpr
      exact all S (inside H S) (filter_subset ..) (fun e he ↦ (mem_filter.mp he).2)
private lemma mul_rpow_pow (p : ℝ) (n e : ℕ) (r : ℝ) :
    (p * (n : ℝ) ^ r) ^ e = p ^ e * (n : ℝ) ^ (r * (e : ℝ)) := by
  rw [mul_pow, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]

/-- **Below the fixed-subgraph threshold.** For a fixed simple graph with an edge, if
$p_n n^{1/m(H)}\to0$, the probability that $G(n,p_n)$ contains a copy tends to zero.
Copies preserve edges, not nonedges; isolated template vertices are allowed.

Source: Frieze and Karoński,
[§5.1, Theorem 5.3, p. 83](https://www.math.cmu.edu/~af1p/Book.pdf#page=93);
B. Bollobás, *Random graphs*, LMS Lecture Note Series 52 (1981), 80–102. -/
public theorem below (hne : H ≠ ⊥) (p : ℕ → I)
    (h : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ((maxDensity H : ℝ)⁻¹)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Gμ[n, p n].real {w | H ⊑ pairGraph w}) atTop (𝓝 0) := by
  have he := has_edges H hne
  obtain ⟨S, _, maxeq⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun S : Finset (Fin k) ↦ ((inside H S).card : ℚ) / S.card)
  change maxDensity H = _ at maxeq
  have dp := positive H he
  have de : 0 < (inside H S).card := by
    by_contra! z; rw [maxeq, Nat.eq_zero_of_le_zero z] at dp; simp at dp
  have sp := s_pos H (card_pos.mp de)
  have ratio : ((maxDensity H : ℝ)⁻¹) * ((inside H S).card : ℝ) = S.card := by
    rw [maxeq]; push_cast
    field_simp [(Nat.cast_pos (α := ℝ)).mpr de |>.ne', (Nat.cast_pos (α := ℝ)).mpr sp |>.ne']
  have tend := h.pow (inside H S).card; rw [zero_pow de.ne'] at tend
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) tend
  rw [mul_rpow_pow, ratio, Real.rpow_natCast, mul_comm]; exact appearance_le H S n (p n)

private lemma floor_lb {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) : n ≤ 2 * k * (n / k) := by
  have pos := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn : 1 * k ≤ n)
  have h := Nat.div_add_mod n k
  have sub := Nat.mod_lt n hk
  have le : k ≤ k * (n / k) := by simpa using Nat.mul_le_mul_left k pos
  rw [Nat.mul_assoc]; omega

/-- **Above the fixed-subgraph threshold.** For a fixed simple graph $H$ with an edge,
if $p_n n^{1/m(H)}\to\infty$, the probability of an ordinary, not necessarily induced,
copy tends to one. This requires no balance or strict balance condition on $H$.

Source: Bollobás (1981); Frieze and Karoński,
[§5.1, Theorem 5.3 and (5.4)–(5.5), pp. 83–84](https://www.math.cmu.edu/~af1p/Book.pdf#page=93).
The book credits Ruciński and Vince (1986) for its short proof. Here we use labeled
transversals in disjoint blocks instead of counting the full family of copies. -/
public theorem above (hne : H ≠ ⊥) (p : ℕ → I)
    (h : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ ((maxDensity H : ℝ)⁻¹)) atTop atTop) :
    Tendsto (fun n ↦ Gμ[n, p n].real {w | H ⊑ pairGraph w}) atTop (𝓝 1) := by
  have he := has_edges H hne
  let d := (maxDensity H : ℝ); have hd : 0 < d := by dsimp [d]; exact_mod_cast positive H he
  have hk := kpos H he
  let U := univ.filter (fun S : Finset (Fin k) ↦ (inside H S).Nonempty)
  let R (S : Finset (Fin k)) (n : ℕ) :=
    1 / (((n / k : ℕ) : ℝ) ^ S.card * (p n : ℝ) ^ (inside H S).card)
  have term (S) (inU : S ∈ U) : Tendsto (R S) atTop (𝓝 0) := by
    have non := (mem_filter.mp inU).2; have ec := card_pos.mpr non; have sc := s_pos H non
    let e := (inside H S).card
    have density : (e : ℝ) / S.card ≤ d := by
      have cast := (Rat.cast_le (K := ℝ)).mpr (density_le H S); push_cast at cast; exact cast
    have power : d⁻¹ * (e : ℝ) ≤ S.card := by
      rw [inv_mul_eq_div, div_le_iff₀ hd]
      linarith only [(div_le_iff₀ (Nat.cast_pos.mpr sc)).mp density]
    have t := (h.atTop_pow₀ ec.ne').atTop_div_const (show 0 < ((2 * k : ℝ) ^ S.card) by positivity)
    suffices limit : Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) ^ S.card * (p n : ℝ) ^ e) atTop atTop by
      simpa only [R, e, one_div, Pi.inv_def] using limit.inv_tendsto_atTop
    refine tendsto_atTop_mono' atTop ?_ t
    filter_upwards [eventually_ge_atTop k] with n hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (hk.trans_le hn)
    have f : (n : ℝ) ≤ (2 * k : ℝ) * ((n / k : ℕ) : ℝ) := by exact_mod_cast floor_lb hk hn
    change ((p n : ℝ) * (n : ℝ) ^ d⁻¹) ^ e / (2 * k : ℝ) ^ S.card ≤ _
    rw [mul_rpow_pow, div_le_iff₀ (by positivity)]; calc
      _ ≤ (p n : ℝ) ^ e * (n : ℝ) ^ S.card :=
        mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le n1 power).trans_eq (Real.rpow_natCast ..))
          (pow_nonneg (p n).2.1 e)
      _ ≤ (p n : ℝ) ^ e * ((2 * k : ℝ) * ((n / k : ℕ) : ℝ)) ^ S.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) f _)
          (pow_nonneg (p n).2.1 e)
      _ = _ := by rw [mul_pow]; ring
  have sum : Tendsto (fun n ↦ ∑ S ∈ U, R S n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum U term
  have fail : Tendsto (fun n ↦ Gμ[n, p n].real {w | ¬ H ⊑ pairGraph w}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ sum
    filter_upwards [eventually_ge_atTop k, h.eventually_gt_atTop 0] with n hn gt
    have pp : 0 < (p n : ℝ) := pos_of_mul_pos_left gt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact absence_le H he (by simpa only [Nat.mul_comm k] using Nat.div_mul_le_self n k)
      (Nat.div_pos hn hk) (p n) pp
  have complement (n : ℕ) : Gμ[n, p n].real {w | H ⊑ pairGraph w} =
      1 - Gμ[n, p n].real {w | ¬ H ⊑ pairGraph w} := by
    rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; congr 1; ext; simp
  simpa only [complement, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub fail

end MathlibExt.Combinatorics.FixedSubgraphThreshold
