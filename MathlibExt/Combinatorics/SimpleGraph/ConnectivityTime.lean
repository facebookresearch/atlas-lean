/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivity
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphNoIsolated
import MathlibExt.Probability.UniformRandomInjection
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectivity in the random edge process

Choose a uniform permutation of the $N=\binom n2$ possible edges. For $m\le N$ the first
$m$ positions form a uniform $m$-set; for $m<N$ the next edge is uniform on its complement.
The binomial graph is a mixture of these fixed-size laws. Comparing
an increasing event just above and below a fixed size transfers the binomial
connectivity and no-isolate limits to the same Gumbel profile in the edge process.

The marginal limits alone do not imply simultaneous hitting. Inspect the edge
that removes the last isolate. If it joins two isolates, at most one next edge
works. If it joins a unique isolate but the new graph is still disconnected,
deleting that vertex from the old graph leaves a disconnected graph without an
isolate. Conditional on avoiding the deleted vertex, the residual prefix is a
uniform graph of the same size on one fewer vertex. These bad residual slices
have probability tending to zero uniformly on bounded connectivity windows.
Summing the last-edge estimates in the window and then sending its ends outward
proves equality of the two integer stopping times with high probability.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §1.1,
Lemma 1.1, (1.7)–(1.9), and Theorem 1.4(ii); §4.1, Theorems 4.1–4.2.
The finite variance comparison and the last-edge/deletion argument are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open scoped unitInterval
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivityWanted
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
namespace MathlibExt.Combinatorics.ConnectivityTime
variable {α β : Type*}

private def avg (S : Finset α) (f : α → ℝ) := (∑ x ∈ S, f x) / S.card

private def frac (S : Finset α) (P : α → Prop) := by
  classical
  exact avg S fun x ↦ if P x then 1 else 0

private lemma avg_congr (S : Finset α) {f g : α → ℝ} (h : ∀ i ∈ S, f i = g i) :
    avg S f = avg S g := by
  rw [avg, avg, sum_congr rfl h]

private lemma avg_mono (S : Finset α) {f g : α → ℝ} (h : ∀ i ∈ S, f i ≤ g i) : avg S f ≤ avg S g :=
    div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private lemma frac_card (S : Finset α) (P : α → Prop) [DecidablePred P] :
    frac S P = ((S.filter P).card : ℝ) / S.card := by
  classical
  unfold frac avg
  congr 1
  convert! Finset.sum_boole (R := ℝ) P S using 1
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

private lemma frac_nonneg (S : Finset α) (P : α → Prop) : 0 ≤ frac S P := by
  classical
  rw [frac_card]
  positivity

private lemma frac_one (S : Finset α) (P : α → Prop) : frac S P ≤ 1 := by
  classical
  rw [frac_card]
  by_cases e : S.card = 0
  · simp [e]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero e)).mpr
    exact_mod_cast card_filter_le ..

private lemma frac_mono (S : Finset α) {P Q : α → Prop} (h : ∀ x ∈ S, P x → Q x) :
    frac S P ≤ frac S Q := by
  classical
  apply avg_mono
  intro x hx
  by_cases p : P x <;> by_cases q : Q x <;> simp_all

private lemma frac_union (S : Finset α) (A B : α → Prop) :
    frac S (fun x ↦ A x ∨ B x) ≤ frac S A + frac S B := by
  classical
  unfold frac avg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  split_ifs <;> simp_all

private lemma frac_exists (S : Finset α) (T : Finset β) (A : β → α → Prop) :
    frac S (fun x ↦ ∃ i ∈ T, A i x) ≤ ∑ i ∈ T, frac S (A i) := by
  classical
  unfold frac avg
  rw [← sum_div, sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  split_ifs with h
  · obtain ⟨i, hi, p⟩ := h
    simpa only [ite_eq_left p] using single_le_sum (f := fun i ↦ (if A i x then (1 : ℝ) else 0))
        (fun j _ ↦ by split_ifs <;> norm_num) hi
  · exact sum_nonneg (fun _ _ ↦ by positivity)

private lemma frac_neg (S : Finset α) (hs : S.Nonempty) (A : α → Prop) :
    frac S (fun x ↦ ¬ A x) = 1 - frac S A := by
  classical
  rw [frac_card, frac_card, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, Nat.add_comm,
    card_filter_add_card_filter_not, div_self (by exact_mod_cast (card_pos.mpr hs).ne')]

private abbrev Ord (α : Type*) [Fintype α] := Fin (Fintype.card α) ≃ α

private instance [Fintype α] : Nonempty (Ord α) := ⟨(Fintype.equivFin α).symm⟩

private def pref [Fintype α] (o : Ord α) (m : ℕ) :=
    (univ.filter (fun i : Fin (Fintype.card α) ↦ i.val < m)).map o.toEmbedding

private lemma mem_pref [Fintype α] (o : Ord α) (m : ℕ) (x : α) :
    x ∈ pref o m ↔ (o.symm x).val < m := by
  simp [pref]

private lemma pref_card [Fintype α] (o : Ord α) (m : ℕ) :
    (pref o m).card = min (Fintype.card α) m := by
  simp only [pref, card_map, Fin.card_filter_val_lt]

private lemma pref_mono [Fintype α] (o : Ord α) {m j : ℕ} (h : m ≤ j) : pref o m ⊆ pref o j :=
    fun _ hx ↦ (mem_pref ..).mpr (((mem_pref ..).mp hx).trans_le h)

private lemma pref_step [Fintype α] [DecidableEq α] (o : Ord α) (i : Fin (Fintype.card α)) :
    pref o (i.val + 1) = insert (o i) (pref o i.val) := by
  ext x
  rw [mem_insert, mem_pref, mem_pref, ← Equiv.symm_apply_eq o]
  simp only [Fin.ext_iff]
  omega

private def layers [Fintype α] (m : ℕ) := (univ : Finset α).powersetCard m

private def slice [Fintype α] (m : ℕ) (P : Finset α → Prop) := frac (layers m) P

private def orders [Fintype α] [DecidableEq α] (P : Ord α → Prop) := frac univ P

private lemma mem_layer [Fintype α] {s : Finset α} {m : ℕ} : s ∈ layers m ↔ s.card = m := by
  simp [layers, mem_powersetCard]

private lemma card_layer [Fintype α] (m : ℕ) :
    (layers (α := α) m).card = (Fintype.card α).choose m := by
  simp [layers]
-- Average a function through a finite map with equicardinal fibers.

private lemma uniform_fiber [DecidableEq β] {S : Finset α} {T : Finset β} (hs : S.Nonempty) (f : α →
    β) (maps : ∀ x ∈ S, f x ∈ T) (trans :
    ∀ i ∈ T, ∀ j ∈ T, (S.filter (fun x ↦ f x = i)).card = (S.filter (fun x ↦ f x = j)).card) (g :
    β → ℝ) : avg S (g ∘ f) = avg T g := by
  classical
  obtain ⟨a, ha⟩ := hs
  let k := (S.filter (fun x ↦ f x = f a)).card
  have pos : 0 < k := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have eq := card_eq_sum_card_fiberwise maps
  rw [sum_congr rfl (fun i hi ↦ trans i hi (f a) (maps a ha))] at eq
  change S.card = (∑ _ ∈ T, k) at eq
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at eq
  simp only [avg, Function.comp_apply]
  rw [← sum_fiberwise_of_maps_to' maps g]
  rw [sum_congr rfl (fun i hi ↦ by rw [sum_const, nsmul_eq_mul, trans i hi (f a) (maps a ha)])]
  change (∑ i ∈ T, (k : ℝ) * g i) / S.card = _
  rw [← mul_sum, eq, Nat.cast_mul]
  have nz : (k : ℝ) ≠ 0 := by
    exact_mod_cast pos.ne'
  field_simp

private lemma perm_set [Finite α] {s t : Finset α} (h : s.card = t.card) : ∃ π :
    Equiv.Perm α, s.map π.toEmbedding = t := by
  classical
  let := Fintype.ofFinite α
  let u := s.equivFinOfCardEq rfl |>.trans (t.equivFinOfCardEq h.symm).symm
  let π := u.extendSubtype
  refine ⟨π, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact u.extendSubtype_mem i hi
  · intro hx
    let i := u.symm ⟨x, hx⟩
    refine mem_map.mpr ⟨i.val, i.2, ?_⟩
    rw [show π.toEmbedding i.val = (u ⟨i.val, i.2⟩).val from
      Equiv.extendSubtype_apply_of_mem u _ i.2]
    simp [i]

private lemma perm_fiber [Fintype α] [DecidableEq α] (m : ℕ) (s : Finset α) (π : Equiv.Perm α) :
    (univ.filter fun o : Ord α ↦ pref o m = s).card = (univ.filter fun o : Ord α ↦ pref o m =
        s.map π.toEmbedding).card := by
  classical
  let e := Equiv.equivCongr (Equiv.refl (Fin (Fintype.card α))) π
  have iden (o : Ord α) : pref (e o) m = (pref o m).map π.toEmbedding := by
    ext x
    simp [mem_pref, e]
  apply card_bij (fun o _ ↦ e o)
  · intro o ho
    exact mem_filter.mpr ⟨mem_univ _, (iden o).trans (congrArg _ (mem_filter.mp ho).2)⟩
  · intro _ _ _ _ h
    exact e.injective h
  · intro o ho
    refine ⟨e.symm o, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    apply map_injective π.toEmbedding
    rw [← iden, e.apply_symm_apply]
    exact (mem_filter.mp ho).2

private lemma prefix_law [Fintype α] [DecidableEq α] (m : ℕ) (hm : m ≤ Fintype.card α)
    (P : Finset α → Prop) : orders (fun o ↦ P (pref o m)) = slice m P := by
  classical
  unfold orders slice frac
  apply uniform_fiber (T := layers m) univ_nonempty (fun o ↦ pref o m) (fun o _ ↦
      mem_layer.mpr (by rw [pref_card, min_eq_right hm])) _ (fun S ↦ if P S then 1 else 0)
  intro s hs t ht
  obtain ⟨π, eq⟩ := perm_set ((mem_layer.mp hs).trans (mem_layer.mp ht).symm)
  rw [← eq]
  exact perm_fiber m s π

private lemma avg_fiber [DecidableEq β] (S : Finset α) (T : Finset β) (f : α → β) (maps : ∀ x ∈ S,
    f x ∈ T) (v : α → ℝ) :
    avg S v = avg S (fun x ↦ avg (S.filter fun y ↦ f y = f x) v) := by
  classical
  unfold avg
  congr 1
  rw [← sum_fiberwise_of_maps_to maps v, ← sum_fiberwise_of_maps_to' maps (fun t ↦
    (∑ y ∈ S.filter (fun x ↦ f x = t), v y) / (S.filter (fun x ↦ f x = t)).card)]
  apply sum_congr rfl
  intro t _
  let H := S.filter fun x ↦ f x = t
  change (∑ y ∈ H, v y) = ∑ _ ∈ H, ((∑ y ∈ H, v y) / H.card)
  by_cases emp : H = ∅
  · simp [emp]
  · rw [sum_const, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr emp))]

private lemma prefix_avg [Fintype α] [DecidableEq α] (m : ℕ) (hm : m ≤ Fintype.card α)
    (v : Finset α → ℝ) : avg univ (fun o : Ord α ↦ v (pref o m)) = avg (layers m) v := by
  apply uniform_fiber (T := layers m) univ_nonempty (fun o ↦ pref o m) (fun o _ ↦
      mem_layer.mpr (by rw [pref_card, min_eq_right hm])) _ v
  intro s hs t ht
  obtain ⟨π, eq⟩ := perm_set ((mem_layer.mp hs).trans (mem_layer.mp ht).symm)
  rw [← eq]
  exact perm_fiber m s π

private lemma next_law [Fintype α] [DecidableEq α] (i : Fin (Fintype.card α)) (A : Finset α → α →
    Prop) : orders (fun o ↦ A (pref o i.val) (o i)) = avg (layers i.val) (fun s ↦
    frac sᶜ (A s)) := by
  classical
  let H (s : Finset α) := univ.filter (fun o : Ord α ↦ pref o i.val = s)
  have next {s} {o : Ord α} (ho : o ∈ H s) : o i ∈ sᶜ := by
    rw [mem_compl, ←(mem_filter.mp ho).2, mem_pref]
    simp
  have swap {s} (x y : α) (hx : x ∈ sᶜ) (hy : y ∈ sᶜ) :
      ((H s).filter (fun o ↦ o i = x)).card = ((H s).filter (fun o ↦ o i = y)).card := by
    let π := Equiv.swap x y
    let e := Equiv.equivCongr (Equiv.refl (Fin (Fintype.card α))) π
    have fix (o : Ord α) (ok : pref o i.val = s) : pref (e o) i.val = s := by
      ext z
      rw [mem_pref]
      change (o.symm (Equiv.swap x y z)).val < i.val ↔ z ∈ s
      rw [← mem_pref, ok]
      by_cases a : z = x <;> by_cases b : z = y <;> simp_all [Equiv.swap_apply_def]
    apply card_bij (fun o _ ↦ e o)
    · intro o h
      obtain ⟨m, k⟩ := mem_filter.mp h
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _, fix o (mem_filter.mp m).2⟩, ?_⟩
      change Equiv.swap x y (o i) = y
      rw [k, Equiv.swap_apply_left]
    · intro _ _ _ _ h
      exact e.injective h
    · intro o h
      obtain ⟨m, k⟩ := mem_filter.mp h
      refine ⟨e o, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fix o (mem_filter.mp m).2⟩, ?_⟩, ?_⟩
      · change Equiv.swap x y (o i) = x
        rw [k, Equiv.swap_apply_right]
      · ext z
        change Equiv.swap x y (Equiv.swap x y (o z)) = o z
        exact Equiv.swap_apply_self ..
  unfold orders frac
  rw [avg_fiber univ (layers i.val) (fun o : Ord α ↦ pref o i.val) (fun o _ ↦
    mem_layer.mpr (by rw [pref_card, min_eq_right i.isLt.le])), ← prefix_avg i.val i.isLt.le]
  apply avg_congr
  intro o _
  let s := pref o i.val
  change avg (H s) _ = avg sᶜ _
  rw [avg_congr (H s) (g := fun z ↦ if A s (z i) then 1 else 0) (fun z hz ↦
    by simp only [(mem_filter.mp hz).2])]
  apply uniform_fiber (S := H s) (T := sᶜ) ⟨o, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ (fun z ↦
      z i) (fun _ hz ↦ next hz) (fun x hx y hy ↦ swap x y hx hy) (fun e ↦ if A s e then 1 else 0)

private def bits [DecidableEq α] (s : Finset α) (x : α) := decide (x ∈ s)

private def selected [Fintype α] (w : α → Bool) := univ.filter (fun i ↦ w i = true)

private lemma bits_sel [Fintype α] [DecidableEq α] (w : α → Bool) : bits (selected w) = w := by
  funext x
  cases k : w x <;> simp [bits, selected, k]

private lemma sel_bits [Fintype α] [DecidableEq α] (s : Finset α) : selected (bits s) = s := by
  ext
  simp [bits, selected]

private abbrev B [Fintype α] (p : I) := randomSubsetLaw (fun _ : α ↦ p)

private def atom (N m : ℕ) (p : I) : ℝ := (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (N - m)

private lemma atom_prob [Fintype α] [DecidableEq α] (s : Finset α) (p : I) :
    (B p).real {bits s} = atom (Fintype.card α) s.card p := by
  rw [randomSubsetLaw_real_singleton]
  let v (x : α) := if bits s x then (p : ℝ) else 1 - p
  change (∏ x, v x) = _
  rw [← prod_mul_prod_compl s v]
  have on (x) (hx : x ∈ s) : v x = (p : ℝ) := by
    simp [v, bits, hx]
  have off (x) (hx : x ∈ sᶜ) : v x = 1 - p := by
    simp [v, bits, mem_compl.mp hx]
  rw [prod_congr rfl on, prod_congr rfl off, prod_const, prod_const, card_compl]
  rfl

private lemma mixed [Fintype α] (p : I) (v : Finset α → ℝ) :
    (∫ w, v (selected w) ∂B p) = ∑ m ∈ range (Fintype.card α + 1), (Fintype.card α).choose m *
        atom (Fintype.card α) m p * avg (layers m) v := by
  classical
  let e : Finset α ≃ (α → Bool) := ⟨bits, selected, sel_bits, bits_sel⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rw [← e.sum_comp]
  change (∑ s : Finset α, (B p).real {bits s} * v (selected (bits s))) = _
  simp_rw [sel_bits, atom_prob]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (Fintype.card α + 1)) (g :=
    Finset.card) (fun s _ ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))]
  apply sum_congr rfl
  intro m hm
  have eq : univ.filter (fun s : Finset α ↦ s.card = m) = layers m := by
    ext
    simp [layers, mem_powersetCard]
  rw [eq, sum_congr rfl (fun s hs ↦ by rw [mem_layer.mp hs]), ← mul_sum, avg, card_layer]
  have nz : ((Fintype.card α).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hm))).ne'
  field_simp

private def inc (P : Finset α → Prop) := ∀ ⦃s t⦄, s ⊆ t → P s → P t

private lemma slice_mono [Fintype α] {P : Finset α → Prop} (h : inc P) {m k : ℕ} (mk : m ≤
    k) (kn : k ≤ Fintype.card α) : slice m P ≤ slice k P := by
  classical
  rw [← prefix_law m (mk.trans kn), ← prefix_law k kn]
  apply frac_mono
  intro o _
  exact h (pref_mono o mk)
-- Couple to the binomial edge count: at its random size the prefix has the binomial law.

private lemma coupling [Fintype α] (p : I) (P : Finset α → Prop) :
    (B p).real {w | P (selected w)}=∫ w, slice (selected w).card P ∂B (α := α) p := by
  classical
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  change (∫ w, (if P (selected w) then 1 else 0 : ℝ) ∂B p) = _
  rw [mixed p (fun s ↦ if P s then 1 else 0), mixed p (fun s ↦ slice s.card P)]
  apply sum_congr rfl
  intro m hm
  congr 1
  have e := avg_congr (layers (α := α) m) (g := fun _ ↦ slice m P) (fun s hs ↦ congrArg (fun j ↦
      slice j P) (mem_layer.mp hs))
  rw [e]
  change slice m P = avg (layers m) (fun _ ↦ slice m P)
  rw [avg, sum_const, nsmul_eq_mul, card_layer]
  have nz : ((Fintype.card α).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hm))).ne'
  field_simp

private def sizeVal [Fintype α] (w : α → Bool) : ℝ := (selected w).card

private lemma choose_size [Fintype α] (p : I) (k : ℕ) :
    (∫ w, ((selected w).card.choose k : ℝ) ∂B (α := α) p) = (Fintype.card α).choose k *
    (p : ℝ) ^ k := by
  classical
  let D := (univ : Finset α).powersetCard k
  have eq (w : α → Bool) : ((selected w).card.choose k : ℝ) = ∑ s ∈ D,
      (containsEvent s).indicator 1 w := by
    have u : D.filter (fun s ↦ w ∈ containsEvent s) = (selected w).powersetCard k := by
      ext s
      rw [Finset.mem_filter, mem_powersetCard]
      simp only [mem_powersetCard, subset_univ, true_and]
      constructor
      · rintro ⟨c, h⟩
        exact ⟨fun i hi ↦ mem_filter.mpr ⟨mem_univ _, h i hi⟩, c⟩
      · rintro ⟨h, c⟩
        exact ⟨c, fun i hi ↦ (mem_filter.mp (h hi)).2⟩
    simp [Set.indicator_apply, u]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [integral_indicator_one (Set.toFinite _).measurableSet,
    randomSubsetLaw_real_containsEvent, prod_const]
  rw [sum_congr rfl (fun s hs ↦ congrArg (fun j : ℕ ↦ (p : ℝ) ^ j) (mem_powersetCard.mp hs).2)]
  simp

private lemma dev [Fintype α] (p : I) :
    (∫ w, (sizeVal w - Fintype.card α * (p : ℝ)) ^ 2 ∂B (α := α) p) = Fintype.card α * (p : ℝ) *
    (1 - p) := by
  let a : ℝ := Fintype.card α * p
  let N := Fintype.card α
  have one := choose_size (α := α) p 1
  simp only [Nat.choose_one_right, pow_one] at one
  have two := choose_size (α := α) p 2
  have eq (w : α → Bool) : (sizeVal w - a) ^ 2 = 2 * ((selected w).card.choose 2 : ℝ) + (1 - 2 *
      a) * sizeVal w + a ^ 2 := by
    rw [Nat.cast_choose_two]
    unfold sizeVal
    ring
  change (∫ w, (sizeVal w - a) ^ 2 ∂B p) = _
  simp_rw [eq]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, two]
  change 2 * (_ * _) + (1 - 2 * a) * (∫ w, ((selected w).card : ℝ) ∂B p) + a ^ 2 = _
  rw [one, Nat.cast_choose_two]
  dsimp [a]
  ring

private lemma slice_compare [Fintype α] (p : I) (P : Finset α → Prop) (mon : inc P) (m : ℕ)
    (hm : m ≤ Fintype.card α) (g : ℝ) (hg : 0 < g) :
    (Fintype.card α * (p : ℝ) + g ≤ m → (B p).real {w | P (selected w)} ≤ slice m P +
        Fintype.card α * (p : ℝ) * (1 - p) / g ^ 2) ∧
    ((m : ℝ) + g ≤ Fintype.card α * (p : ℝ) → slice m P ≤ (B p).real {w | P (selected w)} +
        Fintype.card α * (p : ℝ) * (1 - p) / g ^ 2) := by
  classical
  let μ := B (α := α) p
  let a := Fintype.card α * (p : ℝ)
  let Y (w : α → Bool) := slice (selected w).card P
  let D (w : α → Bool) := (sizeVal w - a) ^ 2 / g ^ 2
  have its : (∫ w, D w ∂μ) = Fintype.card α * (p : ℝ) * (1 - p) / g ^ 2 := by
    simp only [D, integral_div, μ, a, dev]
  rw [coupling, ← its]
  change (_ → (∫ w, Y w ∂μ) ≤ _ ) ∧ (_ → _ ≤ (∫ w, Y w ∂μ) + _)
  have nn (w) : 0 ≤ D w := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have big {x : ℝ} (h : g≤|x - a|) : 1 ≤ (x - a) ^ 2 / g ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hg), one_mul, ← sq_abs (x - a)]
    exact pow_le_pow_left₀ hg.le h 2
  constructor
  · intro gap
    have b (w) : Y w ≤ slice m P + D w := by
      by_cases small : (selected w).card ≤ m
      · exact (slice_mono mon small hm).trans (le_add_of_nonneg_right (nn w))
      · have b : g ≤ sizeVal w - a := by
          have := (show (m : ℝ) ≤ (selected w).card by exact_mod_cast (le_of_not_ge small))
          dsimp [sizeVal, a]
          linarith
        exact (frac_one _ _).trans ((big (b.trans (le_abs_self _))).trans (le_add_of_nonneg_left
            (frac_nonneg _ _)))
    have v := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite b
    simpa only [integral_add (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul] using v
  · intro gap
    have b (w) : slice m P ≤ Y w + D w := by
      by_cases large : m ≤ (selected w).card
      · exact (slice_mono mon large (card_le_univ _)).trans (le_add_of_nonneg_right (nn w))
      · have b : g ≤ -(sizeVal w - a) := by
          have := (show ((selected w).card : ℝ) ≤ m by exact_mod_cast le_of_not_ge large)
          dsimp [sizeVal, a]
          linarith
        exact (frac_one _ _).trans ((big (b.trans (neg_le_abs _))).trans (le_add_of_nonneg_left
            (frac_nonneg _ _)))
    have v := integral_mono (μ := μ) (integrable_const _) Integrable.of_finite b
    simpa only [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul] using v

private abbrev E (n : ℕ) := Pair n

private abbrev graph {n} (S : Finset (E n)) := pairGraph (bits S)

private def covered {n} (S : Finset (E n)) := ∀ v, ∃ w, (graph S).Adj v w

private def conn {n} (S : Finset (E n)) := (graph S).Connected

private lemma num (n : ℕ) : Fintype.card (E n) = n.choose 2 := by
  simp [E, Pair, Fintype.card_finset_len]

private lemma graph_mono {n} {S T : Finset (E n)} (h : S ⊆ T) : graph S ≤ graph T := by
  intro i j
  rintro ⟨ne, on⟩
  refine ⟨ne, ?_⟩
  simpa [bits] using h (of_decide_eq_true on)

private lemma cov_mono (n) : inc (covered (n := n)) := fun _ _ h ok v ↦ by
  obtain ⟨w, l⟩ := ok v
  exact ⟨w, graph_mono h l⟩

private lemma con_mono (n) : inc (conn (n := n)) := fun _ _ h ok ↦ ok.mono (graph_mono h)

private lemma con_cov {n} (hn : 2 ≤ n) {s : Finset (E n)} (h : conn s) : covered s := by
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact h.preconnected.exists_adj_of_nontrivial

private def gumbelCDF (c : ℝ) := Real.exp (-Real.exp (-c))

private def rate (c : ℝ) (n : ℕ) : I := if h :
    (Real.log n + c) / n ∈ Set.Icc (0 : ℝ) 1 then ⟨_, h⟩ else 0

private lemma rate_eq (c : ℝ) : ∀ᶠ n : ℕ in atTop, (rate c n : ℝ) = (Real.log n + c) / n := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have r : Tendsto (fun n : ℕ ↦ (Real.log n + c) / n) atTop (𝓝 0) := by
    simpa [add_div, Function.comp_def] using
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat c)
  filter_upwards [l.eventually_gt_atTop (-c), r.eventually (gt_mem_nhds one_pos)] with n b u
  unfold rate
  rw [dite_eq_left (show (Real.log n + c) / n ∈ Set.Icc (0 : ℝ) 1 from
    ⟨div_nonneg (by change - c < Real.log n at b; linarith) (Nat.cast_nonneg _), u.le⟩)]

private def Std (n m : ℕ) := 2 * (m : ℝ) / n - Real.log n

private def GoodProfile (P : (n : ℕ) → Finset (E n) → Prop) := ∀ c :
    ℝ, Tendsto (fun n ↦ (B (rate c n)).real {w | P n (selected w)}) atTop (𝓝 (gumbelCDF c))

private lemma con_profile : GoodProfile (fun _ ↦ conn) := by
  intro c
  have h := tendsto_measureReal_connected c _ (rate_eq c)
  simpa [conn, graph, bits_sel, gumbelCDF] using h

private lemma cov_profile : GoodProfile (fun _ ↦ covered) := by
  intro c
  have h := tendsto_measureReal_no_isolated c _
    (tendsto_mul_sub_log_of_eventually_eq c _ (rate_eq c))
  simpa [covered, graph, bits_sel, gumbelCDF] using h

private lemma logRatio : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma rate_zero (t : ℝ) : Tendsto (fun n ↦ (rate t n : ℝ)) atTop (𝓝 0) := by
  have h := logRatio.add (tendsto_const_div_atTop_nhds_zero_nat t)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [rate_eq t] with n hn
  rw [hn, add_div]

private def varErr (n : ℕ) (q : I) (g : ℝ) := (Fintype.card (E n) : ℝ) * q * (1 - q) / (g * n) ^ 2

private lemma var_zero (g : ℝ) (hg : 0 < g) (t : ℝ) :
    Tendsto (fun n ↦ varErr n (rate t n) g) atTop (𝓝 0) := by
  have u := (rate_zero t).div_const (g ^ 2)
  rw [zero_div] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u (.of_forall fun n ↦ ?_) ?_
  · unfold varErr
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rate _ _).2.1)
        (sub_nonneg.mpr (rate _ _).2.2)) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    let q := (rate t n : ℝ)
    change (Fintype.card (E n) : ℝ) * q * (1 - q) / (g * n) ^ 2 ≤ q / g ^ 2
    rw [mul_pow, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hg) (sq_pos_of_pos
      (Nat.cast_pos.mpr hn))) (sq_pos_of_pos hg), num, Nat.cast_choose_two]
    have a : 0 ≤ q := (rate _ _).2.1
    have b : q ≤ 1 := (rate _ _).2.2
    have N : (n : ℝ) * (n - 1) / 2 ≤ (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have N0 : 0 ≤ (n : ℝ) * (n - 1) / 2 := by
      rw [← Nat.cast_choose_two]
      positivity
    have e := mul_le_mul_of_nonneg_right (show (n : ℝ) * (n - 1) / 2 * q * (1 - q) ≤ q *
        n ^ 2 by nlinarith [mul_le_mul_of_nonneg_right N a,
        mul_nonneg (mul_nonneg N0 a) a]) (sq_nonneg g)
    linarith only [e]

private lemma gap_id {n m : ℕ} (hn : 0 < n) (t : ℝ) (q : I) (he : (q : ℝ) = (Real.log n + t) / n) :
    ((m : ℝ) - Fintype.card (E n) * (q : ℝ)) / n = (Std n m - t + q) / 2 := by
      rw [Std, num, Nat.cast_choose_two, he]
      field_simp
      ring

private lemma slack {u m : ℕ → ℕ} (hu : Tendsto u atTop atTop) {c : ℝ} (h : Tendsto (fun j ↦
    Std (u j) (m j)) atTop (𝓝 c)) (t : ℝ) :
    Tendsto (fun j ↦ ((m j : ℝ) - Fintype.card (E (u j)) * (rate t (u j) : ℝ)) /
        u j) atTop (𝓝 ((c - t) / 2)) := by
  have e := ((h.sub_const t).add ((rate_zero t).comp hu)).div_const 2
  rw [add_zero] at e
  apply e.congr'
  filter_upwards [hu.eventually_gt_atTop 0, hu.eventually (rate_eq t)] with j hj hq
  exact (gap_id hj t _ hq).symm

private lemma room {u m : ℕ → ℕ} (hu : Tendsto u atTop atTop) {c : ℝ} (h : Tendsto (fun j ↦
    Std (u j) (m j)) atTop (𝓝 c)) :
    ∀ᶠ j in atTop, m j ≤ Fintype.card (E (u j)) := by
  have z := (h.mul (tendsto_one_div_atTop_nhds_zero_nat.comp hu)).add (logRatio.comp hu)
  simp only [mul_zero, zero_add] at z
  filter_upwards [hu.eventually_ge_atTop 3, z.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
      2))] with j hj hz
  let n := u j
  have pos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  change Std n (m j) * (1 / n) + Real.log n / n < 1 / 2 at hz
  have e : Std n (m j) * (1 / n) + Real.log n / n = 2 * m j / (n : ℝ) ^ 2 := by
    unfold Std
    field_simp
    ring
  rw [e, div_lt_iff₀ (sq_pos_of_pos pos)] at hz
  rw [num]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_choose_two]
  have ge : (3 : ℝ) ≤ n := by
    exact_mod_cast hj
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) pos.le]

private lemma fixed_profile (P : (n : ℕ) → Finset (E n) → Prop) (mon : ∀ n,
    inc (P n)) (prof : GoodProfile P) {u m : ℕ → ℕ} (hu : Tendsto u atTop atTop) {c : ℝ} (h :
    Tendsto (fun j ↦ Std (u j) (m j)) atTop (𝓝 c)) : Tendsto (fun j ↦ slice (m j)
    (P (u j))) atTop (𝓝 (gumbelCDF c)) := by
  have cont : Continuous gumbelCDF := by
    unfold gumbelCDF
    fun_prop
  have hm := room hu h
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨t, tc, bt⟩ : ∃ t, t < c ∧ b < gumbelCDF t := by
      have e := cont.continuousAt.eventually (lt_mem_nhds hb)
      exact ((show ∀ᶠ t in 𝓝[<] c, t < c from
          self_mem_nhdsWithin).and (e.filter_mono nhdsWithin_le_nhds)).exists
    let g := (c - t) / 4
    have gp : 0 < g := by
      dsimp [g]
      linarith
    have gg : g < (c - t) / 2 := by
      dsimp [g]
      linarith
    have z := ((prof t).comp hu).sub ((var_zero g gp t).comp hu)
    rw [sub_zero] at z
    filter_upwards [hm, hu.eventually_gt_atTop 0, (slack hu h t).eventually (lt_mem_nhds gg),
        z.eventually (lt_mem_nhds bt)] with j hm hn rg val
    let n := u j
    let q := rate t n
    have pos : 0 < (n : ℝ) := by
      exact_mod_cast hn
    change g < ((m j : ℝ) - Fintype.card (E n) * (q : ℝ)) / n at rg
    rw [lt_div_iff₀ pos] at rg
    have a := (slice_compare q (P n) (mon n) (m j) hm (g * n) (mul_pos gp pos)).1 (by linarith)
    change b < (B q).real {w | P n (selected w)} - varErr n q g at val
    unfold varErr at val
    linarith
  · intro b hb
    obtain ⟨t, ct, bt⟩ : ∃ t, c < t ∧ gumbelCDF t < b := by
      have e := cont.continuousAt.eventually (gt_mem_nhds hb)
      exact ((show ∀ᶠ t in 𝓝[>] c, c < t from
          self_mem_nhdsWithin).and (e.filter_mono nhdsWithin_le_nhds)).exists
    let g := (t - c) / 4
    have gp : 0 < g := by
      dsimp [g]
      linarith
    have gg : (c - t) / 2 < -g := by
      dsimp [g]
      linarith
    have z := ((prof t).comp hu).add ((var_zero g gp t).comp hu)
    rw [add_zero] at z
    filter_upwards [hm, hu.eventually_gt_atTop 0, (slack hu h t).eventually (gt_mem_nhds gg),
        z.eventually (gt_mem_nhds bt)] with j hm hn rg val
    let n := u j
    let q := rate t n
    have pos : 0 < (n : ℝ) := by
      exact_mod_cast hn
    change ((m j : ℝ) - Fintype.card (E n) * (q : ℝ)) / n < -g at rg
    rw [div_lt_iff₀ pos] at rg
    have a := (slice_compare q (P n) (mon n) (m j) hm (g * n) (mul_pos gp pos)).2 (by linarith)
    change (B q).real {w | P n (selected w)} + varErr n q g < b at val
    exact a.trans_lt val

private def bad {n} (s : Finset (E n)) := covered s ∧ ¬ conn s

private lemma bad_eq (n m : ℕ) (hn : 2 ≤ n) :
    slice m (bad (n := n)) = slice m (covered (n := n)) - slice m (conn (n := n)) := by
  classical
  let S := layers (α := E n) m
  have eq (s : Finset (E n)) : (if bad s then (1 : ℝ) else 0) =
      (if covered s then 1 else 0) - (if conn s then 1 else 0) := by
    by_cases a : covered s <;> by_cases b : conn s <;> simp_all [bad, con_cov hn]
  unfold slice frac avg
  simp_rw [eq, sum_sub_distrib, sub_div]

private lemma bad_zero {u m : ℕ → ℕ} (hu : Tendsto u atTop atTop) {c} (h : Tendsto (fun j ↦
    Std (u j) (m j)) atTop (𝓝 c)) : Tendsto (fun j ↦ slice (m j) (bad (n := u j))) atTop (𝓝 0) := by
  have z := (fixed_profile _ cov_mono cov_profile hu h).sub
      (fixed_profile _ con_mono con_profile hu h)
  rw [sub_self] at z
  apply z.congr'
  filter_upwards [hu.eventually_ge_atTop 2] with j hj
  exact (bad_eq _ _ hj).symm
-- A counterexample on a compact offset interval would have a convergent subsequence.

private lemma uniform_bad (K ε : ℝ) (ep : 0 < ε) : ∀ᶠ n :
    ℕ in atTop, ∀ m, |Std n m| ≤ K → slice m (bad (n := n)) ≤ ε := by
  by_contra! no
  obtain ⟨u, inc, hu⟩ := extraction_of_frequently_atTop no
  choose m bound large using hu
  obtain ⟨c, _, φ, strict, sub⟩ := (isCompact_Icc (a := -K) (b := K)).tendsto_subseq (x := fun j ↦
      Std (u j) (m j)) (fun j ↦ abs_le.mp (bound j))
  have z := bad_zero (u := u ∘ φ) (m := m ∘ φ) (inc.tendsto_atTop.comp strict.tendsto_atTop) sub
  obtain ⟨j, hj⟩ := (z.eventually (gt_mem_nhds ep)).exists
  exact (large (φ j)).not_ge hj.le

private def cut (n : ℕ) (c : ℝ) := ⌊(n : ℝ) * (Real.log n + c) / 2⌋₊

private lemma cut_pos (t : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * (Real.log n + t) / 2 := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R :=
      ℝ))).eventually_ge_atTop (-t)] with n h
  apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  change - t ≤ Real.log n at h
  linarith

private lemma cut_lim (t : ℝ) : Tendsto (fun n ↦ Std n (cut n t)) atTop (𝓝 t) := by
  have lo := (tendsto_const_nhds (x := t)).sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [cut_pos t, eventually_gt_atTop 0] with n hn hp <;> have pos :
      0 < (n : ℝ) := by
    exact_mod_cast hp
  · have h := Nat.lt_floor_add_one ((n : ℝ) * (Real.log n + t) / 2)
    change t - 2 / n ≤ 2 * ⌊(n : ℝ) * (Real.log n + t) / 2⌋₊ / n - Real.log n
    field_simp
    linarith
  · have h := Nat.floor_le hn
    change 2 * ⌊(n : ℝ) * (Real.log n + t) / 2⌋₊ / n - Real.log n ≤ t
    field_simp
    linarith

-- Lift edges on the graph with vertex x deleted. Avoiding the star of x is
-- precisely the event that the entire prefix is in this image.

private def liftEdge {n} (x : Fin (n + 1)) : E n ↪ E (n + 1) where
  toFun e := ⟨e.val.map x.succAboveEmb, by simp [e.2]⟩
  inj' := fun _ _ e ↦ Subtype.ext ((Finset.map_injective _ ) (congrArg Subtype.val e))

private lemma lift_image {n} (x : Fin (n + 1)) (e : E (n + 1)) :
    x ∉ e.val ↔ ∃ b, liftEdge x b = e := by
  constructor
  · intro nx
    obtain ⟨u, v, ne, eq⟩ := card_eq_two.mp e.2
    rw [eq, mem_insert, mem_singleton, not_or] at nx
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm nx.1)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm nx.2)
    have ij : i ≠ j := fun z ↦ ne (congrArg _ z)
    refine ⟨⟨{i, j}, card_pair ij⟩, Subtype.ext ?_⟩
    change ({i, j} : Finset (Fin n)).map x.succAboveEmb = e.val
    rw [eq]; simp
  · rintro ⟨b, rfl⟩ h
    obtain ⟨i, _, eq⟩ := mem_map.mp h
    exact Fin.succAbove_ne x i eq

private def isolatedAt {n} (s : Finset (E n)) (x : Fin n) := ∀ e ∈ s, x ∉ e.val

private lemma iso_iff {n} (s : Finset (E n)) (x : Fin n) :
    isolatedAt s x ↔ ∀ y, ¬(graph s).Adj x y := by
  constructor
  · rintro h y ⟨ne, on⟩
    exact h ⟨{x, y}, card_pair ne⟩ (of_decide_eq_true on) (mem_insert_self ..)
  · intro h e he xe
    obtain ⟨u, v, ne, pair⟩ := card_eq_two.mp e.2
    rw [pair, mem_insert, mem_singleton] at xe
    have edgeEq : (⟨{u, v}, card_pair ne⟩ : E n) = e := Subtype.ext pair.symm
    have a : (graph s).Adj u v := ⟨ne, by rw [edgeEq]; exact decide_eq_true he⟩
    rcases xe with eq | eq
    · exact h _ (eq ▸ a)
    · exact h _ (eq ▸ a.symm)

private lemma preimage_exists {n} {s : Finset (E (n + 1))} {x : Fin (n + 1)} (h : isolatedAt s x) :
    ∃ t : Finset (E n), t.map (liftEdge x) = s := by
  classical
  let t := univ.filter fun e ↦ liftEdge x e ∈ s
  refine ⟨t, ?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨a, rfl⟩ := (lift_image x e).mp (h e he)
    exact mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

private lemma lift_adj {n} (x : Fin (n + 1)) (s : Finset (E n)) (i j : Fin n) :
    (graph (s.map (liftEdge x))).Adj (x.succAbove i) (x.succAbove j) ↔ (graph s).Adj i j := by
  by_cases ne : i = j
  · subst j
    simp
  · have ij := x.succAboveEmb.injective.ne ne
    let e : E n := ⟨{i, j}, card_pair ne⟩
    have eq : liftEdge x e = ⟨{x.succAbove i, x.succAbove j}, card_pair ij⟩ :=
        Subtype.ext (by change ({i, j} : Finset (Fin n)).map x.succAboveEmb = {x.succAbove i,
        x.succAbove j}; simp)
    change (∃ h : x.succAbove i ≠ x.succAbove j, decide (_ ∈ s.map (liftEdge x)) = true) ↔ ∃ h :
        i ≠ j, decide (_ ∈ s) = true
    constructor
    · rintro ⟨_, on⟩
      refine ⟨ne, ?_⟩
      have h : liftEdge x e ∈ s.map (liftEdge x) := eq ▸ of_decide_eq_true on
      exact decide_eq_true (by simpa using h : e ∈ s)
    · rintro ⟨_, on⟩
      refine ⟨ij, ?_⟩
      exact decide_eq_true (eq ▸ mem_map.mpr ⟨e, of_decide_eq_true on, rfl⟩)

private lemma single_lift {n} (x : Fin (n + 1)) {s : Finset (E n)} {e : E (n + 1)} (old : ∀ y,
    isolatedAt (s.map (liftEdge x)) y → y = x) (after :
    covered (insert e (s.map (liftEdge x)))) (notCon :
    ¬ conn (insert e (s.map (liftEdge x)))) : bad s := by
  let S := s.map (liftEdge x)
  let T := insert e S
  have iso : isolatedAt S x := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := mem_map.mp hb
    exact (lift_image x _).mpr ⟨a, rfl⟩
  have incST : graph S ≤ graph T := graph_mono (subset_insert ..)
  constructor
  · intro i
    have z : ¬ isolatedAt S (x.succAbove i) := fun h ↦ x.succAbove_ne i (old _ h)
    rw [iso_iff] at z
    push Not at z
    obtain ⟨v, adj⟩ := z
    have vx : v ≠ x := fun eq ↦ (iso_iff S x).mp iso _ (eq ▸ adj.symm)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq vx
    exact ⟨j, (lift_adj ..).mp adj⟩
  · intro con
    apply notCon
    let f : SimpleGraph.Hom (graph s) (graph T) :=
        ⟨x.succAbove, fun {i j} a ↦ incST ((lift_adj x s i j).mpr a)⟩
    obtain ⟨y, edge⟩ := after x
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq edge.ne.symm
    apply (graph T).connected_iff_exists_forall_reachable.mpr
    refine ⟨x, fun v ↦ ?_⟩
    by_cases vx : v = x
    · subst v
      exact SimpleGraph.Reachable.refl x
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq vx
      exact edge.reachable.trans ((con.preconnected j i).map f)

private def pivot {n} (s : Finset (E n)) (e : E n) :=
    ¬ covered s ∧ covered (insert e s) ∧ ¬ conn (insert e s)

private def deletedBad {n} (x : Fin (n + 1)) (s : Finset (E (n + 1))) := ∃ t :
    Finset (E n), t.map (liftEdge x) = s ∧ bad t

private def manyIso {n} (s : Finset (E n)) := ∃ x y, x ≠ y ∧ isolatedAt s x ∧ isolatedAt s y

private lemma hit_vertex {n} {s : Finset (E n)} {e : E n} (h : covered (insert e s)) {x}
    (i : isolatedAt s x) : x ∈ e.val := by
  obtain ⟨y, ne, on⟩ := h x
  let b : E n := ⟨{x, y}, card_pair ne⟩
  have m : b ∈ insert e s := of_decide_eq_true on
  rcases mem_insert.mp m with eq | old
  · exact eq ▸ mem_insert_self ..
  · exact (i b old (mem_insert_self ..)).elim
open scoped Classical in
private lemma many_bound {n} (s : Finset (E n)) (many : manyIso s) :
    (sᶜ.filter (pivot s)).card ≤ 1 := by
  classical
  obtain ⟨x, y, ne, a, b⟩ := many
  let f : E n := ⟨{x, y}, card_pair ne⟩
  apply (card_le_card (t := {f}) _).trans_eq (card_singleton _)
  intro e he
  have h := (mem_filter.mp he).2.2.1
  apply mem_singleton.mpr
  apply Subtype.ext
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (hit_vertex h a) (singleton_subset_iff.mpr (hit_vertex h b))
  · simp [f, e.2, ne]
open scoped Classical in
private lemma pivot_bound {n} (s : Finset (E (n + 1))) :
    (sᶜ.filter (pivot s)).card ≤ 1 + ∑ x : Fin (n + 1), if deletedBad x s then n else 0 := by
  classical
  by_cases many : manyIso s
  · exact (many_bound s many).trans (Nat.le_add_right ..)
  by_cases c : covered s
  · have z : sᶜ.filter (pivot s) = ∅ := filter_eq_empty_iff.mpr fun e _ p ↦ p.1 c
    rw [z]
    simp
  have is : ∃ x, isolatedAt s x := by
    simpa only [covered, not_forall, not_exists, ← iso_iff] using c
  obtain ⟨x, ix⟩ := is
  have unique (y) (iy : isolatedAt s y) : y = x := by
    by_contra ne
    exact many ⟨y, x, ne, iy, ix⟩
  obtain ⟨t, rfl⟩ := preimage_exists ix
  let U := t.map (liftEdge x)
  by_cases p : (Uᶜ.filter (pivot U)).Nonempty
  · obtain ⟨e, he⟩ := p
    have hp := (mem_filter.mp he).2
    have badt := single_lift x unique hp.2.1 hp.2.2
    have b : deletedBad x U := ⟨t, rfl, badt⟩
    have ct : (Uᶜ.filter (pivot U)).card ≤ n := by
      refine (card_le_card (t := pairsAt x) ?_).trans_eq ?_
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, hit_vertex (mem_filter.mp hi).2.2.1 ix⟩
      · simpa using card_pairsAt x
    apply ct.trans
    apply le_trans (b := ∑ y : Fin (n + 1), if deletedBad y U then n else 0) _ (Nat.le_add_left ..)
    have q := single_le_sum (s := univ) (f := fun y ↦ if deletedBad y U then n else 0) (fun _ _ ↦
        Nat.zero_le _) (mem_univ x)
    simpa only [ite_eq_left b] using q
  · rw [not_nonempty_iff_eq_empty.mp p]
    simp

private lemma marked_delete {n m} (x : Fin (n + 1)) :
    slice m (deletedBad x) = (Fintype.card (E n)).choose m / ((Fintype.card (E (n +
        1))).choose m : ℝ) * slice m (bad (n := n)) := by
  classical
  let S := layers (α := E n) m
  let T := layers (α := E (n + 1)) m
  let f : Finset (E n) ↪ Finset (E (n + 1)) := ⟨Finset.map (liftEdge x), Finset.map_injective _⟩
  have eq : T.filter (deletedBad x) = (S.filter bad).map f := by
    ext t
    constructor
    · intro h
      obtain ⟨ht, ⟨s, rfl, b⟩⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨s, mem_filter.mpr ⟨mem_layer.mpr (by simpa using mem_layer.mp ht), b⟩, rfl⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_map.mp h
      obtain ⟨sm, b⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_layer.mpr (by simpa [f] using mem_layer.mp sm), ⟨s, rfl, b⟩⟩
  unfold slice
  rw [frac_card, frac_card, eq, card_map, card_layer, card_layer]
  by_cases h : m ≤ Fintype.card (E n)
  · have pos : ((Fintype.card (E n)).choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos h).ne'
    field_simp
    rfl
  · have emp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs ↦
        h ((mem_layer.mp hs) ▸ card_le_univ s)
    rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp [emp]
-- The probability of a bad last edge at a given step, including the two-isolate case.

private lemma one_step {n m : ℕ} (hm : m < Fintype.card (E (n + 1))) :
    orders (fun o : Ord (E (n + 1)) ↦ pivot (pref o m) (o ⟨m, hm⟩))≤
    (1 + (n + 1) * n * ((Fintype.card (E n)).choose m / ((Fintype.card (E (n + 1))).choose m : ℝ)) *
        slice m (bad (n := n))) / (Fintype.card (E (n + 1)) - m) := by
  classical
  rw [next_law ⟨m, hm⟩]
  let L := layers (α := E (n + 1)) m
  let b (x : Fin (n + 1)) (s : Finset (E (n + 1))) : ℝ := if deletedBad x s then 1 else 0
  let D : ℝ := Fintype.card (E (n + 1)) - m
  have pos : 0 < D := sub_pos.mpr (by exact_mod_cast hm)
  have le (s) (hs : s ∈ L) : frac sᶜ (pivot s) ≤ (1 + ∑ x : Fin (n + 1), (n : ℝ) * b x s) / D := by
    rw [frac_card, card_compl, mem_layer.mp hs, Nat.cast_sub hm.le]
    apply div_le_div_of_nonneg_right _ pos.le
    have h := (show ((sᶜ.filter (pivot s)).card : ℝ) ≤ (1 : ℝ)+↑(∑ x : Fin (n + 1),
        if deletedBad x s then n else 0) by exact_mod_cast pivot_bound s)
    apply h.trans_eq
    push_cast
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases v : deletedBad x s <;> simp [b, v]
  apply (avg_mono L le).trans_eq
  have cardpos : (L.card : ℝ) ≠ 0 := by
    rw [card_layer]
    exact_mod_cast (Nat.choose_pos hm.le).ne'
  have eq (x : Fin (n + 1)) : (∑ s ∈ L, b x s) = (L.card : ℝ) * slice m (deletedBad x) := by
    change _ = L.card * ((∑ s ∈ L, b x s) / L.card)
    field_simp
  rw [avg, ← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
  simp_rw [← mul_sum, eq, marked_delete]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  dsimp only [D]
  field_simp

private lemma choose_ratio {N A m : ℕ} (am : A ≤ N) (hm : m ≤ N) (pos : 0 < N) :
    (A.choose m : ℝ) / (N.choose m : ℝ) ≤ ((A : ℝ) / N) ^ m := by
  let S := univ.filter fun i : Fin N ↦ i.val < A
  have cS : S.card = A := by
    simp only [S, Fin.card_filter_val_lt, min_eq_right am]
  let f : Fin m ↪ Fin N := ⟨fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hm⟩, fun i j h ↦
      Fin.ext (congrArg (fun v : Fin N ↦ v.val) h)⟩
  let : Nonempty (Fin m ↪ Fin N) := ⟨f⟩
  have h := PMF.toOuterMeasure_uniformFintype_embedding_le_pow (T := Fin m) S
  rw [PMF.toOuterMeasure_uniformFintype_embedding_eq_descFactorial, Fintype.card_fin,
    Fintype.card_fin, cS] at h
  have le := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at le
  simpa only [mul_div_mul_left _ _ (by positivity : (m.factorial : ℝ) ≠ 0)] using le

private lemma avoid_bound (n m : ℕ) (hn : 0 < n) (hm : m ≤ Fintype.card (E (n + 1))) :
    (Fintype.card (E n)).choose m / ((Fintype.card (E (n + 1))).choose m : ℝ) ≤ Real.exp (-(Std (n +
        1) m)) / (n + 1) := by
  rw [num, num]
  have hN : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
  have b := choose_ratio (Nat.choose_le_succ ..) (num _ ▸ hm) hN
  apply b.trans
  have ratio : (n.choose 2 : ℝ) / ((n + 1).choose 2 : ℝ) = 1 - 2 / (n + 1) := by
    rw [div_eq_iff (by exact_mod_cast hN.ne'), Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    field_simp
    ring
  rw [ratio]
  have e := Real.add_one_le_exp (-(2 / (n + 1 : ℝ)))
  have non : (0 : ℝ) ≤ 1 - 2 / (n + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (show 2 ≤ n + 1 by omega)
  have le := pow_le_pow_left₀ non (by linarith only [e] : 1 - 2 / (n + 1 : ℝ) ≤ Real.exp (-(2 / (n +
      1 : ℝ)))) m
  apply le.trans_eq
  rw [← Real.exp_nat_mul]
  rw [Std, Nat.cast_add_one, neg_sub, Real.exp_sub, Real.exp_log (by positivity)]
  rw [show (m : ℝ) * -(2 / (n + 1 : ℝ)) = -(2 * m / (n + 1)) by ring, Real.exp_neg]
  field_simp

/-- **An edge exposure order.** A bijection lists all unordered pairs on $n$
vertices, once each; prefixes of this same order form one increasing graph process.

Source: Frieze–Karoński, [§1.1, pp. 9–13](https://www.math.cmu.edu/~af1p/Book.pdf#page=19). -/
public abbrev EdgeOrder (n : ℕ) := Fin (Fintype.card (Pair n)) ≃ Pair n

/-- **Uniform edge-order probability.** The fraction of permutations satisfying an
event. In particular all stopping times in a joint event use the same permutation.

Source: Frieze–Karoński,
[§1.1, random graph process](https://www.math.cmu.edu/~af1p/Book.pdf#page=19). -/
@[expose] public def chance {n} (P : EdgeOrder n → Prop) : ℝ := by
  classical
  exact ((univ.filter P).card : ℝ) / Fintype.card (EdgeOrder n)

private lemma chance_eq {n} (P : EdgeOrder n → Prop) : chance P = orders P := by
  classical
  rw [orders, frac_card, card_univ]
  rfl

/-- **The graph after $m$ edges.** Include exactly the pairs whose positions in
the order are less than $m$. After the last position the graph remains complete.

Source: Frieze–Karoński, [§1.1, pp. 9–13](https://www.math.cmu.edu/~af1p/Book.pdf#page=19). -/
@[expose] public def exposed {n} (o : EdgeOrder n) (m : ℕ) :=
    pairGraph (fun e ↦ decide ((o.symm e).val < m))

private lemma graph_pref {n} (o : EdgeOrder n) (m : ℕ) : graph (pref o m) = exposed o m := by
  apply congrArg pairGraph
  funext e
  simp [bits, mem_pref]

/-- **Fixed-edge prefix law.** At $m\le\binom n2$ every $m$-set of edges occurs
with the same probability. A predicate can depend on all its edges, not just its size.

Source: Frieze–Karoński, [§1.1, pp. 9–10](https://www.math.cmu.edu/~af1p/Book.pdf#page=19),
for the process and the uniform fixed-size graph; Lemma 1.1 identifies the latter as a
conditional binomial law. The prefix statement here allows any labelled edge-set predicate. -/
public theorem prefix_uniform (n m : ℕ) (hm : m ≤ n.choose 2) (P : Finset (Pair n) → Prop) :
    open scoped Classical in
    chance (fun o : EdgeOrder n ↦ P (univ.filter fun e ↦ (o.symm e).val < m))=
      ((((univ : Finset (Pair n)).powersetCard m).filter P).card : ℝ) / (n.choose 2).choose m := by
  classical
  have eq (o : EdgeOrder n) : univ.filter (fun e ↦ (o.symm e).val < m) = pref o m := by
    ext
    simp [mem_pref]
  simp_rw [eq]
  rw [chance_eq, prefix_law m (num n ▸ hm), slice, frac_card, card_layer, num]
  rfl

/-- **Exact binomial-to-fixed-size decomposition.** For any event on labelled edge sets,
its probability with independent edges of probability $p$ is the weighted average of
its probabilities in uniform $m$-edge prefixes, with weights from the binomial law on
$\binom n2$ trials. The identity holds even for $p=0$ and $p=1$, without conditioning
on an edge count of probability zero.

Source: Frieze–Karoński,
[§1.1, Lemma 1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20) for $0<p<1$ and
[(1.9), pp. 13–14](https://www.math.cmu.edu/~af1p/Book.pdf#page=23) for the edge-count mixture. -/
public theorem binomial_mixture (n : ℕ) (p : I) (P : Finset (Pair n) → Prop) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | P (univ.filter (fun e ↦ w e = true))}=
    ∑ m ∈ range (n.choose 2 + 1), (n.choose 2).choose m * (p : ℝ) ^ m *
        (1 - (p : ℝ)) ^ (n.choose 2 - m) * chance (fun o : EdgeOrder n ↦ P (univ.filter fun e ↦
        (o.symm e).val < m)) := by
  classical
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  change (∫ w, (if P (selected w) then 1 else 0 : ℝ) ∂B p) = _
  rw [mixed p (fun s ↦ if P s then 1 else 0)]
  apply sum_congr (by rw [num])
  intro m hm
  rw [prefix_uniform _ _ (by have := Nat.le_of_lt_succ (mem_range.mp hm); simpa only [num] using
    this)]
  change _ * atom _ _ p * (slice m P) = _
  rw [slice, frac_card, card_layer, num]
  unfold atom layers
  ring

/-- **One-sided comparisons on either side of the binomial mean.** For an increasing
event on the $N=\binom n2$ possible edges, let $A$ be its probability after $m\le N$ edges
in a uniform order, and $B$ its probability with independent edges of probability $p$.
For $g>0$ put $v=Np(1-p)/g^2$. If $Np+g\le m$, then $B\le A+v$; if $m+g\le Np$, then
$A\le B+v$. Neither case alone bounds the absolute difference.

Source: finite variance bound derived from the mixture and monotonicity in
Frieze–Karoński, [§1.1, (1.7)–(1.9), pp. 13–14](https://www.math.cmu.edu/~af1p/Book.pdf#page=23). -/
public theorem prefix_comparison (n m : ℕ) (hm : m ≤ n.choose 2) (p : I) (g : ℝ) (hg : 0 < g)
    (P : Finset (Pair n) → Prop) (mono : ∀ ⦃s t⦄, s ⊆ t → P s → P t) :
    let N : ℝ := n.choose 2
    let A := chance (fun o : EdgeOrder n ↦ P (univ.filter fun e ↦ (o.symm e).val < m))
    let B := (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | P (univ.filter fun e ↦ w e = true)}
    (N * p + g ≤ m → B ≤ A + N * p * (1 - p) / g ^ 2) ∧
      (m + g ≤ N * p → A ≤ B + N * p * (1 - p) / g ^ 2) := by
  classical
  intro N A b
  have v := slice_compare p P mono m (num n ▸ hm) g hg
  have eq (o : EdgeOrder n) : univ.filter (fun e ↦ (o.symm e).val < m) = pref o m := by
    ext
    simp [mem_pref]
  have ha : A = slice m P := by
    dsimp only [A]
    simp_rw [eq]
    rw [chance_eq, prefix_law m (num n ▸ hm)]
  rw [ha]
  dsimp only [N, b]
  simpa only [num, selected, B] using v

private def hit [Fintype α] (o : Ord α) (P : Finset α → Prop) : ℕ := by
  classical
  exact if h : ∃ m, P (pref o m) then Nat.find h else Fintype.card α + 1

private lemma full [Fintype α] (o : Ord α) : pref o (Fintype.card α) = univ := by
  ext e
  simp [mem_pref]

private lemma exists_hit [Fintype α] (o : Ord α) {P : Finset α → Prop} (fullP : P univ) :
    ∃ m, P (pref o m) := ⟨_, full o ▸ fullP⟩

private lemma hit_spec [Fintype α] (o : Ord α) {P : Finset α → Prop} (fullP : P univ) :
    P (pref o (hit o P)) := by
  classical
  rw [hit, dite_eq_left (exists_hit o fullP)]
  exact Nat.find_spec (exists_hit o fullP)

private lemma hit_iff [Fintype α] (o : Ord α) {P : Finset α → Prop} (mon : inc P) (fullP : P univ)
    (m : ℕ) : hit o P ≤ m ↔ P (pref o m) := by
  classical
  constructor
  · exact fun le ↦ mon (pref_mono o le) (hit_spec o fullP)
  · intro ok
    rw [hit, dite_eq_left (exists_hit o fullP)]
    exact Nat.find_min' _ ok

private lemma conn_full {n : ℕ} (hn : 0 < n) : conn (univ : Finset (E n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  have eq : graph (univ : Finset (E n))=⊤ := by
    ext i j
    simp [graph, pairGraph, bits]
  unfold conn
  rw [eq]
  exact SimpleGraph.connected_top_iff.mpr inferInstance

/-- **Last-isolate time.** The first prefix in which every vertex has a neighbor.
If no prefix has the property, use the sentinel $\binom n2+1$.

Source: Frieze–Karoński,
[§4.1, Theorem 4.2, p. 75](https://www.math.cmu.edu/~af1p/Book.pdf#page=85). -/
public def coverTime {n} (o : EdgeOrder n) := hit o covered

/-- **Connectivity time.** Take the first prefix whose graph on all $n$ vertices is
connected, or $\binom n2+1$ if there is none. The empty graph on no vertices is not
connected; the one-vertex graph is connected before any edge is exposed.

Source: Frieze–Karoński,
[§4.1, Theorem 4.2, p. 75](https://www.math.cmu.edu/~af1p/Book.pdf#page=85). -/
public def connectTime {n} (o : EdgeOrder n) := hit o conn

/-- **The two hitting events at a prefix.** For $n\ge2$, the last-isolate time is at
most $m$ exactly when every vertex has a neighbor in the exposed graph, and the connectivity
time is at most $m$ exactly when that graph is connected. Both times refer to the same
edge order. For $m$ past the last edge the graph remains complete.

Source: Frieze–Karoński,
[§4.1, Theorem 4.2, p. 75](https://www.math.cmu.edu/~af1p/Book.pdf#page=85). -/
public theorem hitting_events {n} (hn : 2 ≤ n) (o : EdgeOrder n) (m : ℕ) :
    (coverTime o ≤ m ↔ ∀ x, ∃ y, (exposed o m).Adj x y) ∧ (connectTime o ≤ m ↔
        (exposed o m).Connected) := by
  have C := conn_full (by omega : 0 < n)
  constructor
  · simpa only [coverTime, covered, graph_pref] using hit_iff o (cov_mono n) (con_cov hn C) m
  · simpa only [connectTime, conn, graph_pref] using hit_iff o (con_mono n) C m

private lemma hit_slice (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ Fintype.card (E n)) :
    chance (fun o : EdgeOrder n ↦ coverTime o ≤ m) = slice m (covered (n := n)) ∧
    chance (fun o : EdgeOrder n ↦ connectTime o ≤ m) = slice m (conn (n := n)) := by
  have C := conn_full (by omega : 0 < n)
  constructor
  · rw [← prefix_law m hm]
    simp_rw [coverTime, hit_iff _ (cov_mono n) (con_cov hn C)]
    exact chance_eq _
  · rw [← prefix_law m hm]
    simp_rw [connectTime, hit_iff _ (con_mono n) C]
    exact chance_eq _

/-- **The Gumbel window in the uniform graph process.** Choose a uniform edge order on
$n$ labelled vertices. If $2m_n/n-\log n\to c$ for a finite real $c$, each of the two
probabilities, last-isolate time at most $m_n$ and connectivity time at most $m_n$, tends
to $\exp(-e^{-c})$. These are marginal limits, not a proof of simultaneous hitting.

Source: Frieze–Karoński, [§4.1, Theorem 4.1 and proof, pp. 73–74](https://www.math.cmu.edu/~af1p/Book.pdf#page=83),
for the connectivity limit and its comparison with absence of isolates;
[§1.1, Theorem 1.4(ii)](https://www.math.cmu.edu/~af1p/Book.pdf#page=25) for monotone transfer. -/
public theorem gumbel_window (m : ℕ → ℕ) (c : ℝ) (h : Tendsto (fun n : ℕ ↦ 2 * (m n : ℝ) /
    n - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ chance (fun o : EdgeOrder n ↦ coverTime o ≤
        m n)) atTop (𝓝 (Real.exp (-Real.exp (-c)))) ∧
    Tendsto (fun n ↦ chance (fun o : EdgeOrder n ↦ connectTime o ≤
        m n)) atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have hu : Tendsto (id : ℕ → ℕ) atTop atTop := tendsto_id
  have ok := room (u := id) hu h
  constructor
  · apply (fixed_profile _ cov_mono cov_profile hu h).congr'
    filter_upwards [eventually_ge_atTop 2, ok] with n hn hm
    exact (hit_slice _ _ hn hm).1.symm
  · apply (fixed_profile _ con_mono con_profile hu h).congr'
    filter_upwards [eventually_ge_atTop 2, ok] with n hn hm
    exact (hit_slice _ _ hn hm).2.symm

private def crossing {n} (m : ℕ) (o : EdgeOrder n) :=
    ¬ covered (pref o m) ∧ covered (pref o (m + 1)) ∧ ¬ conn (pref o (m + 1))

private lemma clock_le {n} (hn : 2 ≤ n) (o : EdgeOrder n) : coverTime o ≤ connectTime o :=
    (hit_iff o (cov_mono _) (con_cov hn (conn_full (by omega))) _).mpr (con_cov hn
    (hit_spec o (conn_full (by omega))))

private lemma window_bound (n l r : ℕ) (hn : 2 ≤ n) :
    chance (fun o : EdgeOrder n ↦ coverTime o ≠ connectTime o) ≤ chance (fun o : EdgeOrder n ↦
        coverTime o ≤ l) + (1 - chance (fun o : EdgeOrder n ↦ coverTime o ≤ r)) + ∑ m ∈ Ico l r,
        orders (crossing (n := n) m) := by
  classical
  let W := Ico l r
  let A (o : EdgeOrder n) := coverTime o ≤ l
  let B (o : EdgeOrder n) := ¬ coverTime o ≤ r
  let C (o : EdgeOrder n) := ∃ m ∈ W, crossing m o
  have sub (o : EdgeOrder n) (ne : coverTime o ≠ connectTime o) : (A o ∨ B o) ∨ C o := by
    by_cases a : A o
    · exact Or.inl (Or.inl a)
    by_cases b : B o
    · exact Or.inl (Or.inr b)
    apply Or.inr
    change ¬ coverTime o ≤ l at a
    change ¬ ¬ coverTime o ≤ r at b
    let m := coverTime o - 1
    have step : m + 1 = coverTime o := by
      dsimp [m]
      omega
    refine ⟨m, mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · rw [← hit_iff _ (cov_mono n) (con_cov hn (conn_full (by omega)))]
      change ¬ coverTime o ≤ m
      omega
    · rw [step]
      exact hit_spec o (con_cov hn (conn_full (by omega)))
    · rw [step, ← hit_iff _ (con_mono n) (conn_full (by omega))]
      change ¬ connectTime o ≤ coverTime o
      have := clock_le hn o
      omega
  simp_rw [chance_eq]
  change orders _ ≤ orders A + (1 - orders (fun o ↦ coverTime o ≤ r)) + _
  have e : orders B = 1 - orders (fun o : EdgeOrder n ↦ coverTime o ≤ r) :=
      frac_neg _ univ_nonempty _
  have v := (frac_mono univ (fun o _ ↦ sub o)).trans (frac_union univ (fun o ↦ A o ∨ B o) C)
  change orders _ ≤ _
  apply v.trans
  apply add_le_add ((frac_union univ A B).trans_eq (by rw [← e]; rfl)) (frac_exists univ W (fun m ↦
      crossing m))

private lemma delta_bound (n m : ℕ) (hn : 0 < n) (hm : m ≤ Fintype.card (E (n + 1))) :
    Std (n + 1) m ≤ Std n m ∧ Std n m ≤ Std (n + 1) m + 2 := by
  have nz : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have mN := (show (m : ℝ) ≤ (Fintype.card (E (n + 1)) : ℝ) by exact_mod_cast hm)
  rw [num, Nat.cast_choose_two] at mN
  push_cast at mN
  have d : 2 * (m : ℝ) / n - 2 * (m : ℝ) / (n + 1) = 2 * m / (n * (n + 1 : ℝ)) := by
    field_simp
    ring
  have u : 2 * (m : ℝ) / (n * ((n : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [mN]
  have b : 0 ≤ 2 * (m : ℝ) / (n * ((n : ℝ) + 1)) := by
    positivity
  have l : Real.log (n + 1 : ℝ) - Real.log n = Real.log ((n + 1 : ℝ) / n) :=
      (Real.log_div (by positivity) nz.ne').symm
  have lu := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 1) / n)
  have v : ((n : ℝ) + 1) / n ≤ 2 := by
    rw [div_le_iff₀ nz]
    have := (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    linarith
  have ll : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log nz (by linarith)
  unfold Std
  push_cast
  constructor <;> linarith

private lemma denominator (t : ℝ) : ∀ᶠ n :
    ℕ in atTop, ∀ m ≤ cut (n + 1) t, (n : ℝ) ^ 2 / 4 ≤ (Fintype.card (E (n + 1)) : ℝ) - m := by
  have z := rate_zero t
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (z.eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 4))), (tendsto_add_atTop_nat 1).eventually (rate_eq t),
      (tendsto_add_atTop_nat 1).eventually (cut_pos t),
      eventually_ge_atTop 2] with n small eq pos hn
  intro m hm
  have upper := (show (m : ℝ) ≤ cut (n + 1) t by exact_mod_cast hm).trans (Nat.floor_le pos)
  rw [eq] at small
  rw [div_lt_iff₀ (by positivity)] at small
  rw [num, Nat.cast_choose_two]
  push_cast at upper small ⊢
  have := mul_le_mul_of_nonneg_right small.le (by positivity : 0 ≤ (n : ℝ) + 1)
  have ge : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  nlinarith [sq_nonneg ((n : ℝ) - 1), Nat.cast_nonneg (α := ℝ) n]

private lemma width (K : ℝ) (kp : 0 < K) : ∀ᶠ n :
    ℕ in atTop, ((Ico (cut (n + 1) (-K)) (cut (n + 1) K)).card : ℝ) ≤ (2 * K + 2) * n := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (cut_pos K),
      eventually_gt_atTop 0] with n h hn
  rw [Nat.card_Ico]
  have u := Nat.floor_le h
  have l := Nat.lt_floor_add_one ((n + 1 : ℝ) * (Real.log (n + 1 : ℝ) + -K) / 2)
  let lo := cut (n + 1) (-K)
  let hi := cut (n + 1) K
  change ((hi - lo : ℕ) : ℝ) ≤ _
  by_cases le : lo ≤ hi
  · rw [Nat.cast_sub le]
    dsimp only [hi, lo, cut]
    push_cast at *
    have t : (1 : ℝ) ≤ n := by
      exact_mod_cast hn
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n - 1 by linarith) kp.le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le)]
    simp only [Nat.cast_zero]
    positivity
-- There are O(n) possible last-edge steps in any fixed offset window.

private lemma window_mass (K : ℝ) (kp : 0 < K) :
    Tendsto (fun n ↦ ∑ m ∈ Ico (cut (n + 1) (-K)) (cut (n + 1) K), orders (crossing (n := n +
    1) m)) atTop (𝓝 0) := by
  let H := Real.exp (K + 1)
  let W := 2 * K + 2
  have hp : 0 < H := Real.exp_pos _
  have wp : 0 < W := by
    dsimp [W]
    positivity
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact .of_forall fun n ↦ hb.trans_le (sum_nonneg (fun m _ ↦ frac_nonneg _ _))
  · intro ε ep
    let η := ε / (16 * W * H)
    have ηp : 0 < η := by
      dsimp [η]
      positivity
    have tail : ∀ᶠ n : ℕ in atTop, 4 * W / (n : ℝ) < ε / 2 :=
        (tendsto_const_div_atTop_nhds_zero_nat (4 * W)).eventually (gt_mem_nhds (by positivity))
    have shift := tendsto_add_atTop_nat 1
    have lo := (cut_lim (-K)).comp shift
    have hi := (cut_lim K).comp shift
    filter_upwards [lo.eventually (lt_mem_nhds (by linarith : -K - 1 < -K)),
        hi.eventually (gt_mem_nhds (by linarith : K < K + 1)), uniform_bad (K + 3) η ηp,
        denominator K, width K kp, tail, eventually_ge_atTop 2] with n low upper small den wd tiny
        hn
    let M := Ico (cut (n + 1) (-K)) (cut (n + 1) K)
    let N := Fintype.card (E (n + 1))
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have step (m) (hm : m ∈ M) : orders (crossing (n := n + 1) m) ≤ (1 + n * H * η) / ((n : ℝ) ^ 2 /
        4) := by
      obtain ⟨ml, mr⟩ := mem_Ico.mp hm
      have dm := den m mr.le
      have mn : m < N := by
        exact_mod_cast (show (m : ℝ) < N by change (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) - m at dm; nlinarith)
      have mon {i j : ℕ} (ij : i ≤ j) : Std (n + 1) i ≤ Std (n + 1) j := by
        unfold Std
        gcongr
      have L := low.trans_le (mon ml)
      have R := (mon mr.le).trans_lt upper
      have δ := delta_bound n m (by omega) mn.le
      have q := small m (abs_le.mpr (by constructor <;> linarith : -(K + 3) ≤ Std n m ∧ Std n m ≤
          K + 3))
      have a := avoid_bound n m (by omega) mn.le
      have e : Real.exp (-(Std (n + 1) m)) ≤ H := Real.exp_le_exp.mpr (by linarith)
      have z := one_step (n := n) (m := m) mn
      have same (o : EdgeOrder (n + 1)) : crossing m o ↔ pivot (pref o m) (o ⟨m, mn⟩) := by
        unfold crossing pivot
        rw [pref_step o ⟨m, mn⟩]
      change orders (crossing m) ≤ _
      rw [show crossing (n := n + 1) m = (fun o ↦ pivot (pref o m) (o ⟨m, mn⟩)) from funext fun o ↦
        propext (same o)]
      apply z.trans
      apply div_le_div₀ _ _ (by positivity) dm
      · positivity
      · have yn : 0 ≤ slice m (bad (n := n)) := frac_nonneg _ _
        have aa := a.trans (div_le_div_of_nonneg_right e (by positivity))
        calc
            _ ≤ 1 + (n + 1 : ℝ) * n * (H / (n + 1)) * η := by
              gcongr
            _ = _ := by
              field_simp
    apply lt_of_le_of_lt (sum_le_sum step)
    rw [sum_const, nsmul_eq_mul]
    have v := mul_le_mul_of_nonneg_right wd (by positivity : 0 ≤ (1 + n * H * η) / ((n : ℝ) ^ 2 /
        4))
    apply v.trans_lt
    have eq : W * n * ((1 + n * H * η) / ((n : ℝ) ^ 2 / 4)) = 4 * W / n + ε / 4 := by
      dsimp [η]
      field_simp
      ring
    change W * n * ((1 + n * H * η) / ((n : ℝ) ^ 2 / 4)) < ε
    rw [eq]
    linarith

/-- **Connectivity arrives with the last isolated vertex.** In a uniform ordering
of all edges on $n$ vertices, the first connected prefix and the first prefix with
no isolated vertex are the very same prefix with probability tending to one.

Source: Frieze–Karoński,
[§4.1, Theorem 4.2, pp. 75–76](https://www.math.cmu.edu/~af1p/Book.pdf#page=85).
The last-edge conditioning and vertex-deletion proof are derived here. -/
public theorem synchronized : Tendsto (fun n ↦ chance (fun o : EdgeOrder n ↦ coverTime o =
    connectTime o)) atTop (𝓝 1) := by
  have z : Tendsto (fun n ↦ chance (fun o : EdgeOrder n ↦
      coverTime o ≠ connectTime o)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact .of_forall fun n ↦ hb.trans_le (by rw [chance_eq]; exact frac_nonneg _ _)
    · intro b hb
      have left : Tendsto (fun K : ℝ ↦ gumbelCDF (-K)) atTop (𝓝 0) := by
        simpa [gumbelCDF, Function.comp_def] using
            Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_exp_atTop
      have right : Tendsto (fun K : ℝ ↦ gumbelCDF K) atTop (𝓝 1) := by
        simpa [gumbelCDF, Function.comp_def] using
            (Real.continuous_exp.tendsto (-(0 : ℝ))).comp Real.tendsto_exp_neg_atTop_nhds_zero.neg
      have tails := left.add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub right)
      rw [sub_self, add_zero] at tails
      obtain ⟨K, kp, bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and (tails.eventually
          (gt_mem_nhds hb))).exists
      have a := (gumbel_window _ _ (cut_lim (-K))).1.comp (tendsto_add_atTop_nat 1)
      have c := (gumbel_window _ _ (cut_lim K)).1.comp (tendsto_add_atTop_nat 1)
      have v := (a.add ((tendsto_const_nhds (x := (1 : ℝ))).sub c)).add (window_mass K kp)
      rw [add_zero] at v
      filter_upwards [v.eventually (gt_mem_nhds bound), eventually_ge_atTop 1] with n hn h1
      exact (window_bound (n + 1) _ _ (by omega)).trans_lt hn
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub z
  rw [sub_zero] at u
  apply u.congr
  intro n
  simp_rw [chance_eq]
  unfold orders
  rw [← frac_neg _ univ_nonempty]
  apply avg_congr
  intro o _
  simp

end MathlibExt.Combinatorics.ConnectivityTime
