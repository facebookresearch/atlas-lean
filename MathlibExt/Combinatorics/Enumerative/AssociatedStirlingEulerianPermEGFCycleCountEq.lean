/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Excedance generating functions with a prescribed number of cycles

This module proves `exp_circularPermEGF_eq_permEGF`, that the exponential of the circular
permutation series is the series of all permutations, and `permEGF_cycleCount_eq`, which gives
the series
`permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1` restricted to
permutations with `k` cycles as `L ^ k / k!` for any exponential logarithm `L` of the
full series. Pointing at the cycle containing the largest point gives a differential
equation relating the fixed-count series to the cycle series, whose unique solution is
the divided power of the cycle series; the logarithm then identifies any exponential
logarithm of the full series with the cycle series. The proof uses a private auxiliary
series `cycleEGF`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`) and Corollary 43
  (`jis-2025-25.5.7-cor-43`).
-/

namespace MetaMathlibExt

/-- Cycle exponential generating function: the excedance generating function restricted to
circular permutations (single-cycle permutations of a positive number of points). -/
private noncomputable def cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries R :=
  permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1

/-- Total excedance weight of the circular permutations of `n` points. -/
private noncomputable def cycWeightSum {R : Type*} [CommSemiring R] (x : R) (n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j),
    x ^ excedanceCount n σ

/-- Total excedance weight of the permutations of `n` points with exactly `k` cycles. -/
private noncomputable def kCycWeightSum {R : Type*} [CommRing R] (x : R) (n k : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => cycleQuotientCount σ = k),
    x ^ excedanceCount n σ

private theorem coeff_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    PowerSeries.coeff n (cycleEGF x) = ((n.factorial : ℚ)⁻¹) • cycWeightSum x n := by
  rw [cycleEGF, coeff_permExcedanceCycleEGF]
  simp only [cycWeightSum, one_pow, mul_one]

private theorem coeff_kCyc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n k : ℕ) :
    PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1) =
      ((n.factorial : ℚ)⁻¹) • kCycWeightSum x n k := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [kCycWeightSum, one_pow, mul_one]

private theorem coeff_full {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (n : ℕ) :
    PowerSeries.coeff n (permExcedanceCycleEGF (fun _ _ => True) x 1) =
      ((n.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), x ^ excedanceCount n σ := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), one_pow, mul_one]

private theorem logOf_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0) :
    PowerSeries.logOf (PowerSeries.subst L (PowerSeries.exp R)) = L := by
  have hsubst : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  rw [PowerSeries.logOf_eq]
  have hsub : PowerSeries.subst L (PowerSeries.exp R) - 1 =
      PowerSeries.subst L (PowerSeries.exp R - 1) := by
    rw [PowerSeries.subst_sub hsubst]
    simp [← PowerSeries.coe_substAlgHom hsubst]
  rw [hsub, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.exp_sub_one (A := R)) hsubst]
  rw [PowerSeries.subst_log_exp_sub_one R, PowerSeries.subst_X hsubst]

private theorem permEGF_zeroCycles {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 0) x 1 = 1 := by
  classical
  ext n
  rw [coeff_permExcedanceCycleEGF]
  cases n with
  | zero =>
    have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
    have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
      rw [cycleQuotientCount_eq]
      simp
    simp only [Finset.univ_unique, Finset.filter_singleton]
    simp [he, hc]
  | succ n =>
    have hcard : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) => cycleQuotientCount σ = 0)).card = 0 := by
      rw [← Fintype.card_subtype]
      simpa only [cycleQuotientCount_eq, Nat.stirlingFirst_succ_zero] using
        card_perm_cycleCount_eq_stirlingFirst (n + 1) 0
    rw [Finset.card_eq_zero.mp hcard]
    simp

-- Working with the orbit rather than the support also accounts for fixed points.
private noncomputable def orbitFinset {α : Type*} [Fintype α] (p : Equiv.Perm α) (x : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (p.SameCycle x)

private theorem mem_orbitFinset {α : Type*} [Fintype α] {p : Equiv.Perm α} {x y : α} :
    y ∈ orbitFinset p x ↔ p.SameCycle x y := by
  classical
  simp [orbitFinset]

private theorem orbitFinset_map {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (p : Equiv.Perm α) (q : Equiv.Perm β) (he : ∀ x, e (p x) = q (e x))
    (x : α) :
    (orbitFinset p x).map e = orbitFinset q (e x) := by
  have hpow (k : ℕ) (y : α) : e ((p ^ k) y) = (q ^ k) (e y) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, he, ih]
  ext y
  simp only [Finset.mem_map, mem_orbitFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := hz.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← hpow, hk]⟩
  · intro hy
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    exact ⟨(p ^ k) x, ⟨(k : ℤ), by rw [zpow_natCast]⟩, (hpow k x).trans hk⟩

private noncomputable def blockLabel {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => p.SameCycle (Fin.last n) x.castSucc

private theorem markedBlock_label {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    insert (Fin.last n) ((blockLabel p).map Fin.castSuccEmb) =
      orbitFinset p (Fin.last n) := by
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · exact iff_of_true (Finset.mem_insert_self _ _)
      (mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl _ _))
  · classical
    simp [blockLabel, mem_orbitFinset, Fin.castSucc_ne_last]

-- Increasing relabeling preserves comparisons, and each block acts trivially on the other.
private noncomputable def spliceBlocks {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) : Equiv.Perm (Fin N) :=
  p.viaEmbedding (s.orderEmbOfFin ha).toEmbedding *
    q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding

private theorem spliceBlocks_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin a) :
    spliceBlocks s ha hb p q (s.orderEmbOfFin ha x) = s.orderEmbOfFin ha (p x) := by
  have hx : s.orderEmbOfFin ha x ∉
      Set.range (sᶜ.orderEmbOfFin hb).toEmbedding := by
    change s.orderEmbOfFin ha x ∉ Set.range (sᶜ.orderEmbOfFin hb)
    simp [Finset.orderEmbOfFin_mem]
  rw [spliceBlocks, Equiv.Perm.mul_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  exact Equiv.Perm.viaEmbedding_apply _ _ _

private theorem spliceBlocks_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin b) :
    spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb x) = sᶜ.orderEmbOfFin hb (q x) := by
  have hx : sᶜ.orderEmbOfFin hb (q x) ∉
      Set.range (s.orderEmbOfFin ha).toEmbedding := by
    change sᶜ.orderEmbOfFin hb (q x) ∉ Set.range (s.orderEmbOfFin ha)
    simpa using (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb (q x)))
  rw [spliceBlocks, Equiv.Perm.mul_apply]
  have he := Equiv.Perm.viaEmbedding_apply q (sᶜ.orderEmbOfFin hb).toEmbedding x
  rw [show q.viaEmbedding (sᶜ.orderEmbOfFin hb).toEmbedding (sᶜ.orderEmbOfFin hb x) =
    sᶜ.orderEmbOfFin hb (q x) from he]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx

private theorem spliceBlocks_excedances {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    excedanceCount N (spliceBlocks s ha hb p q) =
      excedanceCount a p + excedanceCount b q := by
  classical
  let e := s.orderEmbOfFin ha
  let f := sᶜ.orderEmbOfFin hb
  let ep := (Finset.univ.filter fun x : Fin a => x < p x).map e.toEmbedding
  let eq := (Finset.univ.filter fun x : Fin b => x < q x).map f.toEmbedding
  have he (y : Fin a) : e y ∈ ep ↔ y < p y := by simp [ep]
  have hf (y : Fin b) : f y ∈ eq ↔ y < q y := by simp [eq]
  have hp {x : Fin N} : x ∈ ep → x ∈ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact s.orderEmbOfFin_mem ha y
  have hq {x : Fin N} : x ∈ eq → x ∉ s := by
    intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hb y)
  have hex : (Finset.univ.filter fun x => x < spliceBlocks s ha hb p q x) = ep ∪ eq := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hx : x ∈ s
    · obtain ⟨y, rfl⟩ : x ∈ Set.range e := by simpa [e] using hx
      rw [or_iff_left (fun h => hq h hx), he]
      change e y < spliceBlocks s ha hb p q (s.orderEmbOfFin ha y) ↔ _
      rw [spliceBlocks_left]
      exact e.lt_iff_lt
    · obtain ⟨y, rfl⟩ : x ∈ Set.range f := by simpa [f] using hx
      rw [or_iff_right (fun h => hx (hp h)), hf]
      change f y < spliceBlocks s ha hb p q (sᶜ.orderEmbOfFin hb y) ↔ _
      rw [spliceBlocks_right]
      exact f.lt_iff_lt
  symm
  simp only [excedanceCount, hex]
  have hd : Disjoint ep eq := Finset.disjoint_left.2 (fun _ hp' hq' => hq hq' (hp hp'))
  rw [Finset.card_union_of_disjoint hd]
  simp [ep, eq]

private theorem spliceBlocks_orbit_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin a) :
    (orbitFinset p x).map (s.orderEmbOfFin ha).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (s.orderEmbOfFin ha x) :=
  orbitFinset_map _ p _ (fun y => (spliceBlocks_left s ha hb p q y).symm) x

private theorem spliceBlocks_orbit_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin b) :
    (orbitFinset q x).map (sᶜ.orderEmbOfFin hb).toEmbedding =
      orbitFinset (spliceBlocks s ha hb p q) (sᶜ.orderEmbOfFin hb x) :=
  orbitFinset_map _ q _ (fun y => (spliceBlocks_right s ha hb p q y).symm) x

private theorem spliceBlocks_orbit_eq_iff {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) {x : Fin N} (hx : x ∈ s) :
    orbitFinset (spliceBlocks s ha hb p q) x = s ↔ ∀ y z, p.SameCycle y z := by
  obtain ⟨u, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
  rw [← spliceBlocks_orbit_left s ha hb p q u]
  constructor
  · intro h y z
    have hall (w : Fin a) : p.SameCycle u w := by
      have hw : s.orderEmbOfFin ha w ∈
          (orbitFinset p u).map (s.orderEmbOfFin ha).toEmbedding := by
        rw [h]
        exact s.orderEmbOfFin_mem ha w
      obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
      have hvw' : v = w := (s.orderEmbOfFin ha).injective hvw
      simpa [hvw', mem_orbitFinset] using hv
    exact (hall y).symm.trans (hall z)
  · intro h
    have huniv : orbitFinset p u = Finset.univ :=
      Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (h u y)
    rw [huniv, Finset.map_orderEmbOfFin_univ]

private noncomputable def restrictBlock {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) : Equiv.Perm (Fin a) :=
  (s.orderIsoOfFin ha).symm.toEquiv.permCongr (σ.subtypePerm hσ)

private theorem restrictBlock_apply {N a : ℕ} (s : Finset (Fin N)) (ha : s.card = a)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) (x : Fin a) :
    s.orderEmbOfFin ha (restrictBlock s ha σ hσ x) = σ (s.orderEmbOfFin ha x) := by
  change (↑((s.orderIsoOfFin ha) ((s.orderIsoOfFin ha).symm
    ((σ.subtypePerm hσ) ((s.orderIsoOfFin ha) x)))) : Fin N) = _
  simp

private theorem spliceBlocks_injective {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) :
    Function.Injective fun pq : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
      spliceBlocks s ha hb pq.1 pq.2 := by
  rintro ⟨p, q⟩ ⟨p', q'⟩ h
  change spliceBlocks s ha hb p q = spliceBlocks s ha hb p' q' at h
  apply Prod.ext
  · apply Equiv.ext
    intro x
    apply (s.orderEmbOfFin ha).injective
    rw [← spliceBlocks_left s ha hb p q, ← spliceBlocks_left s ha hb p' q', h]
  · apply Equiv.ext
    intro x
    apply (sᶜ.orderEmbOfFin hb).injective
    rw [← spliceBlocks_right s ha hb p q, ← spliceBlocks_right s ha hb p' q', h]

private theorem spliceBlocks_restrictBlock {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ x, σ x ∈ s ↔ x ∈ s) :
    spliceBlocks s ha hb (restrictBlock s ha σ hσ)
      (restrictBlock sᶜ hb σ (fun x => by
        simpa only [Finset.mem_compl] using not_congr (hσ x))) =
      σ := by
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hx
    rw [spliceBlocks_left, restrictBlock_apply]
  · obtain ⟨y, rfl⟩ : x ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hx
    rw [spliceBlocks_right, restrictBlock_apply]

private theorem orderEmbOfFin_orderIsoOfFin_symm {N a : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (x : Fin N) (hx : x ∈ s) :
    s.orderEmbOfFin ha ((s.orderIsoOfFin ha).symm ⟨x, hx⟩) = x := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp

private theorem orderIsoOfFin_symm_orderEmbOfFin {N a : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (u : Fin a) :
    (s.orderIsoOfFin ha).symm
        ⟨s.orderEmbOfFin ha u, s.orderEmbOfFin_mem ha u⟩ = u := by
  have hmem : (⟨s.orderEmbOfFin ha u, s.orderEmbOfFin_mem ha u⟩ : ↥s) =
      s.orderIsoOfFin ha u := by
    apply Subtype.ext
    simp [Finset.coe_orderIsoOfFin_apply]
  rw [hmem]
  simp

private theorem splice_sameCycle_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u v : Fin a) :
    (spliceBlocks s ha hb p q).SameCycle (s.orderEmbOfFin ha u)
        (s.orderEmbOfFin ha v) ↔
      p.SameCycle u v := by
  simp only [← mem_orbitFinset, ← spliceBlocks_orbit_left s ha hb p q u,
    Finset.mem_map]
  constructor
  · rintro ⟨w, hw, hwu⟩
    have hwu' : w = v := (s.orderEmbOfFin ha).injective hwu
    rwa [hwu'] at hw
  · intro h
    exact ⟨v, h, rfl⟩

private theorem splice_sameCycle_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u v : Fin b) :
    (spliceBlocks s ha hb p q).SameCycle (sᶜ.orderEmbOfFin hb u)
        (sᶜ.orderEmbOfFin hb v) ↔
      q.SameCycle u v := by
  simp only [← mem_orbitFinset, ← spliceBlocks_orbit_right s ha hb p q u,
    Finset.mem_map]
  constructor
  · rintro ⟨w, hw, hwu⟩
    have hwu' : w = v := (sᶜ.orderEmbOfFin hb).injective hwu
    rwa [hwu'] at hw
  · intro h
    exact ⟨v, h, rfl⟩

private theorem splice_pow_mem_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin a) (k : ℕ) :
    ((spliceBlocks s ha hb p q ^ k) (s.orderEmbOfFin ha u)) ∈ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨w, hw⟩ :
        ((spliceBlocks s ha hb p q ^ k) (s.orderEmbOfFin ha u)) ∈
          Set.range (s.orderEmbOfFin ha) := by simpa using ih
    rw [← hw, spliceBlocks_left s ha hb p q w]
    exact s.orderEmbOfFin_mem ha (p w)

private theorem splice_pow_mem_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin b) (k : ℕ) :
    ((spliceBlocks s ha hb p q ^ k) (sᶜ.orderEmbOfFin hb u)) ∈ sᶜ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨w, hw⟩ :
        ((spliceBlocks s ha hb p q ^ k) (sᶜ.orderEmbOfFin hb u)) ∈
          Set.range (sᶜ.orderEmbOfFin hb) := by simpa using ih
    rw [← hw, spliceBlocks_right s ha hb p q w]
    exact sᶜ.orderEmbOfFin_mem hb (q w)

private theorem splice_sameCycle_mem_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin a) (y : Fin N)
    (h : (spliceBlocks s ha hb p q).SameCycle (s.orderEmbOfFin ha u) y) : y ∈ s := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  exact splice_pow_mem_left s ha hb p q u k

private theorem splice_sameCycle_mem_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin b) (y : Fin N)
    (h : (spliceBlocks s ha hb p q).SameCycle (sᶜ.orderEmbOfFin hb u) y) :
    y ∈ sᶜ := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  exact splice_pow_mem_right s ha hb p q u k

private noncomputable def spliceQuotientToFun {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x : Fin N) :
    Quotient (Equiv.Perm.SameCycle.setoid p) ⊕
      Quotient (Equiv.Perm.SameCycle.setoid q) :=
  if hx : x ∈ s then Sum.inl (Quotient.mk _ ((s.orderIsoOfFin ha).symm ⟨x, hx⟩))
  else Sum.inr (Quotient.mk _ ((sᶜ.orderIsoOfFin hb).symm ⟨x, Finset.mem_compl.mpr hx⟩))

private theorem spliceQuotientToFun_eq {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (x y : Fin N)
    (hxy : (spliceBlocks s ha hb p q).SameCycle x y) :
    spliceQuotientToFun s ha hb p q x = spliceQuotientToFun s ha hb p q y := by
  classical
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · simp only [spliceQuotientToFun, dite_eq_left hx, dite_eq_left hy]
    congr 1
    apply Quotient.sound
    change p.SameCycle _ _
    have hxe := orderEmbOfFin_orderIsoOfFin_symm s ha x hx
    have hye := orderEmbOfFin_orderIsoOfFin_symm s ha y hy
    rw [← splice_sameCycle_left s ha hb p q, hxe, hye]
    exact hxy
  · exfalso
    have hxe := orderEmbOfFin_orderIsoOfFin_symm s ha x hx
    rw [← hxe] at hxy
    exact hy (splice_sameCycle_mem_left s ha hb p q _ _ hxy)
  · exfalso
    have hye := orderEmbOfFin_orderIsoOfFin_symm s ha y hy
    rw [← hye] at hxy
    exact hx (splice_sameCycle_mem_left s ha hb p q _ _ hxy.symm)
  · simp only [spliceQuotientToFun, dite_eq_right hx, dite_eq_right hy]
    congr 1
    apply Quotient.sound
    change q.SameCycle _ _
    have hxe := orderEmbOfFin_orderIsoOfFin_symm sᶜ hb x (Finset.mem_compl.mpr hx)
    have hye := orderEmbOfFin_orderIsoOfFin_symm sᶜ hb y (Finset.mem_compl.mpr hy)
    rw [← splice_sameCycle_right s ha hb p q, hxe, hye]
    exact hxy

private noncomputable def spliceQuotientEquiv {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    Quotient (Equiv.Perm.SameCycle.setoid (spliceBlocks s ha hb p q)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid p) ⊕
        Quotient (Equiv.Perm.SameCycle.setoid q) := by
  classical
  refine Equiv.ofBijective (Quotient.lift (spliceQuotientToFun s ha hb p q) ?_) ?_
  · intro x y hxy
    exact spliceQuotientToFun_eq s ha hb p q x y hxy
  · constructor
    · intro r t hrt
      refine Quotient.inductionOn₂ r t ?_ hrt
      intro x y hxy
      apply Quotient.sound
      change (spliceBlocks s ha hb p q).SameCycle x y
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
      · change spliceQuotientToFun s ha hb p q x =
          spliceQuotientToFun s ha hb p q y at hxy
        simp only [spliceQuotientToFun, dite_eq_left hx, dite_eq_left hy] at hxy
        have hxe := orderEmbOfFin_orderIsoOfFin_symm s ha x hx
        have hye := orderEmbOfFin_orderIsoOfFin_symm s ha y hy
        rw [← hxe, ← hye]
        apply (splice_sameCycle_left s ha hb p q _ _).mpr
        exact Quotient.exact (Sum.inl_injective hxy)
      · change spliceQuotientToFun s ha hb p q x =
          spliceQuotientToFun s ha hb p q y at hxy
        simp only [spliceQuotientToFun, dite_eq_left hx, dite_eq_right hy] at hxy
        exact (Sum.inl_ne_inr hxy).elim
      · change spliceQuotientToFun s ha hb p q x =
          spliceQuotientToFun s ha hb p q y at hxy
        simp only [spliceQuotientToFun, dite_eq_left hy, dite_eq_right hx] at hxy
        exact (Sum.inr_ne_inl hxy).elim
      · change spliceQuotientToFun s ha hb p q x =
          spliceQuotientToFun s ha hb p q y at hxy
        simp only [spliceQuotientToFun, dite_eq_right hx, dite_eq_right hy] at hxy
        have hxe := orderEmbOfFin_orderIsoOfFin_symm sᶜ hb x
          (Finset.mem_compl.mpr hx)
        have hye := orderEmbOfFin_orderIsoOfFin_symm sᶜ hb y
          (Finset.mem_compl.mpr hy)
        rw [← hxe, ← hye]
        apply (splice_sameCycle_right s ha hb p q _ _).mpr
        exact Quotient.exact (Sum.inr_injective hxy)
    · rintro (r | r)
      · refine Quotient.inductionOn r ?_
        intro u
        refine ⟨Quotient.mk _ (s.orderEmbOfFin ha u), ?_⟩
        change spliceQuotientToFun s ha hb p q (s.orderEmbOfFin ha u) = _
        rw [spliceQuotientToFun, dite_eq_left (s.orderEmbOfFin_mem ha u)]
        congr 1
        congr 1
        exact orderIsoOfFin_symm_orderEmbOfFin s ha u
      · refine Quotient.inductionOn r ?_
        intro u
        refine ⟨Quotient.mk _ (sᶜ.orderEmbOfFin hb u), ?_⟩
        change spliceQuotientToFun s ha hb p q (sᶜ.orderEmbOfFin hb u) = _
        rw [spliceQuotientToFun,
          dite_eq_right (Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hb u))]
        congr 1
        congr 1
        exact orderIsoOfFin_symm_orderEmbOfFin sᶜ hb u

private theorem cycleQuotientCount_splice {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    cycleQuotientCount (spliceBlocks s ha hb p q) =
      cycleQuotientCount p + cycleQuotientCount q := by
  simp only [cycleQuotientCount]
  rw [Nat.card_congr (spliceQuotientEquiv s ha hb p q), Nat.card_sum]

private theorem cycleQuotientCount_circular {m : ℕ} (p : Equiv.Perm (Fin m))
    (hm : 0 < m) (hp : ∀ x y, p.SameCycle x y) : cycleQuotientCount p = 1 := by
  simp only [cycleQuotientCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quotient.mk _ ⟨0, hm⟩⟩⟩
  intro r t
  refine Quotient.inductionOn₂ r t ?_
  intro x y
  exact Quotient.sound (hp x y)

private abbrev KCycPerm (n k : ℕ) :=
  {σ : Equiv.Perm (Fin n) // cycleQuotientCount σ = k}

private abbrev CircPerm (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // 0 < n ∧ ∀ x y, p.SameCycle x y}

private abbrev CycleCase (n k : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)),
    ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
    (CircPerm (j.val + 1) × KCycPerm (n - j.val) k)

private noncomputable def joinChoice {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) :
    Equiv.Perm (Fin (n + 1)) := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  exact spliceBlocks (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft hright p q

private theorem joinChoice_orbit {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) :
    orbitFinset (joinChoice t p q) (Fin.last n) =
      insert (Fin.last n) (t.val.map Fin.castSuccEmb) := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  exact (spliceBlocks_orbit_eq_iff (insert (Fin.last n) (t.val.map Fin.castSuccEmb))
    hleft hright p q (Finset.mem_insert_self _ _)).mpr hp

private theorem joinChoice_cycles {n j k : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) (hq : cycleQuotientCount q = k) :
    cycleQuotientCount (joinChoice t p q) = k + 1 := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  have hsplit : cycleQuotientCount (joinChoice t p q) =
      cycleQuotientCount p + cycleQuotientCount q :=
    cycleQuotientCount_splice (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft
      hright p q
  rw [hsplit, cycleQuotientCount_circular p (Nat.succ_pos j) hp, hq, add_comm]

private theorem joinChoice_excedances {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) :
    excedanceCount (n + 1) (joinChoice t p q) =
      excedanceCount (j + 1) p + excedanceCount (n - j) q := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  exact spliceBlocks_excedances (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft
    hright p q

private noncomputable def joinCase {n k : ℕ} (c : CycleCase n k) :
    KCycPerm (n + 1) (k + 1) := by
  rcases c with ⟨j, t, p, q⟩
  refine ⟨joinChoice t p.val q.val, ?_⟩
  exact joinChoice_cycles t p.val q.val p.property.2 q.property

private theorem joinChoice_label_injective {n j l : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (u : ↥((Finset.univ : Finset (Fin n)).powersetCard l))
    (p : Equiv.Perm (Fin (j + 1)))
    (q : Equiv.Perm (Fin (n - j))) (p' : Equiv.Perm (Fin (l + 1)))
    (q' : Equiv.Perm (Fin (n - l))) (hp : ∀ x y, p.SameCycle x y)
    (hp' : ∀ x y, p'.SameCycle x y)
    (h : joinChoice t p q = joinChoice u p' q') : t.val = u.val := by
  have hcalc : insert (Fin.last n) (t.val.map Fin.castSuccEmb) =
      insert (Fin.last n) (u.val.map Fin.castSuccEmb) := calc
    insert (Fin.last n) (t.val.map Fin.castSuccEmb)
        = orbitFinset (joinChoice t p q) (Fin.last n) :=
      (joinChoice_orbit t p q hp).symm
    _ = orbitFinset (joinChoice u p' q') (Fin.last n) := by rw [h]
    _ = insert (Fin.last n) (u.val.map Fin.castSuccEmb) :=
      joinChoice_orbit u p' q' hp'
  ext i
  have e1 : i.castSucc ∈ insert (Fin.last n) (t.val.map Fin.castSuccEmb) ↔
      i ∈ t.val := by
    simp [Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
  have e2 : i.castSucc ∈ insert (Fin.last n) (u.val.map Fin.castSuccEmb) ↔
      i ∈ u.val := by
    simp [Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
  rw [← e1, hcalc, e2]

private theorem joinChoice_injective {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p p' : Equiv.Perm (Fin (j + 1))) (q q' : Equiv.Perm (Fin (n - j)))
    (h : joinChoice t p q = joinChoice t p' q') : (p, q) = (p', q') := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  exact spliceBlocks_injective (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft
    hright h

private abbrev JoinCase (n : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)),
    ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
    (CircPerm (j.val + 1) × Equiv.Perm (Fin (n - j.val)))

private noncomputable def joinAll {n : ℕ} (c : JoinCase n) : Equiv.Perm (Fin (n + 1)) :=
  joinChoice c.2.1 c.2.2.1.val c.2.2.2

private theorem joinAll_bijective (n : ℕ) : Function.Bijective (joinAll (n := n)) := by
  constructor
  · rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ hval
    change joinChoice t p.val q = joinChoice t' p'.val q' at hval
    have ht : t.val = t'.val :=
      joinChoice_label_injective t t' p.val q p'.val q' p.property.2 p'.property.2 hval
    have hj : j = j' := Subtype.ext
      ((Finset.mem_powersetCard.mp t.property).2.symm.trans
        ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.property).2))
    subst j'
    have ht' : t = t' := Subtype.ext ht
    subst t'
    have hprod := joinChoice_injective t p.val p'.val q q' hval
    have hp' : p = p' := Subtype.ext (congrArg Prod.fst hprod)
    have hq' : q = q' := congrArg Prod.snd hprod
    subst p' q'
    rfl
  · intro σ
    let t₀ := blockLabel σ
    let s := insert (Fin.last n) (t₀.map Fin.castSuccEmb)
    have hs : s = orbitFinset σ (Fin.last n) := markedBlock_label σ
    have hjn : t₀.card ≤ n := by simpa using Finset.card_le_univ t₀
    let j : ↥(Finset.range (n + 1)) := ⟨t₀.card, Finset.mem_range.mpr (by omega)⟩
    let t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) :=
      ⟨t₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    have hmem : Fin.last n ∉ t₀.map Fin.castSuccEmb := by
      simp [Finset.mem_map, Fin.castSucc_ne_last]
    have ha : s.card = j.val + 1 := by
      have hcard : (insert (Fin.last n) (t₀.map Fin.castSuccEmb)).card =
          t₀.card + 1 := by
        rw [Finset.card_insert_of_notMem hmem, Finset.card_map]
      exact hcard
    have hb : sᶜ.card = n - j.val := by
      have hcard : (insert (Fin.last n) (t₀.map Fin.castSuccEmb))ᶜ.card =
          n - t₀.card := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
          Finset.card_map]
        omega
      exact hcard
    have hpres (x : Fin (n + 1)) : σ x ∈ s ↔ x ∈ s := by
      rw [hs, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
    let p := restrictBlock s ha σ hpres
    let q := restrictBlock sᶜ hb σ (fun x =>
      by simpa only [Finset.mem_compl] using not_congr (hpres x))
    have hjoin : joinChoice t p q = σ := spliceBlocks_restrictBlock s ha hb σ hpres
    have hp : ∀ x y, p.SameCycle x y := by
      apply (spliceBlocks_orbit_eq_iff s ha hb p q
        (Finset.mem_insert_self (Fin.last n) (t₀.map Fin.castSuccEmb))).mp
      change orbitFinset (joinChoice t p q) (Fin.last n) = s
      exact hjoin.symm ▸ hs.symm
    exact ⟨⟨j, t, ⟨p, ⟨by omega, hp⟩⟩, q⟩, hjoin⟩

private theorem joinCase_injective (n k : ℕ) :
    Function.Injective (joinCase (n := n) (k := k)) := by
  rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ h
  have hval : joinAll (n := n) ⟨j, t, p, q.val⟩ = joinAll ⟨j', t', p', q'.val⟩ :=
    congrArg Subtype.val h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp ((joinAll_bijective n).1 hval)
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, h4⟩ := h3
  rw [Subtype.ext h4]

private theorem joinCase_surjective (n k : ℕ) :
    Function.Surjective (joinCase (n := n) (k := k)) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨⟨j, t, p, q⟩, hjoin⟩ := (joinAll_bijective n).2 σ
  change joinChoice t p.val q = σ at hjoin
  have hq : cycleQuotientCount q = k := by
    have h1 : cycleQuotientCount (joinChoice t p.val q) = cycleQuotientCount q + 1 :=
      joinChoice_cycles t p.val q p.property.2 rfl
    rw [hjoin, hσ] at h1
    omega
  exact ⟨⟨j, t, p, ⟨q, hq⟩⟩, Subtype.ext hjoin⟩

private noncomputable def joinEquiv (n k : ℕ) :
    CycleCase n k ≃ KCycPerm (n + 1) (k + 1) :=
  Equiv.ofBijective joinCase ⟨joinCase_injective n k, joinCase_surjective n k⟩

private theorem card_orbitFinset_splice_left {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin a) :
    (orbitFinset (spliceBlocks s ha hb p q) (s.orderEmbOfFin ha u)).card =
      (orbitFinset p u).card := by
  rw [← spliceBlocks_orbit_left s ha hb p q u, Finset.card_map]

private theorem card_orbitFinset_splice_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (v : Fin b) :
    (orbitFinset (spliceBlocks s ha hb p q) (sᶜ.orderEmbOfFin hb v)).card =
      (orbitFinset q v).card := by
  rw [← spliceBlocks_orbit_right s ha hb p q v, Finset.card_map]

/-- The cycle lengths of a splice are those of its two blocks. -/
private theorem forall_card_orbitFinset_splice {N a b : ℕ} (ok : ℕ → Prop)
    (s : Finset (Fin N)) (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) :
    (∀ i, ok (orbitFinset (spliceBlocks s ha hb p q) i).card) ↔
      (∀ u, ok (orbitFinset p u).card) ∧ ∀ v, ok (orbitFinset q v).card := by
  constructor
  · intro h
    exact ⟨fun u => card_orbitFinset_splice_left s ha hb p q u ▸ h _,
      fun v => card_orbitFinset_splice_right s ha hb p q v ▸ h _⟩
  · rintro ⟨hp, hq⟩ i
    by_cases hi : i ∈ s
    · obtain ⟨u, rfl⟩ : i ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hi
      rw [card_orbitFinset_splice_left]
      exact hp u
    · obtain ⟨v, rfl⟩ : i ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hi
      rw [card_orbitFinset_splice_right]
      exact hq v

/-- The cycle lengths of `joinChoice t p q`, for a circular `p` on `j + 1` points, are `j + 1`
and the cycle lengths of `q`. -/
private theorem joinChoice_forall_card {n j : ℕ} (ok : ℕ → Prop)
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) :
    (∀ i, ok (orbitFinset (joinChoice t p q) i).card) ↔
      ok (j + 1) ∧ ∀ v, ok (orbitFinset q v).card := by
  have hmem : Fin.last n ∉ t.val.map Fin.castSuccEmb := by
    simp [Finset.mem_map, Fin.castSucc_ne_last]
  have hcard : t.val.card = j := (Finset.mem_powersetCard.mp t.property).2
  have hleft : (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
    rw [Finset.card_insert_of_notMem hmem, Finset.card_map, hcard]
  have hright : (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hmem,
      Finset.card_map, hcard]
    omega
  have hpu (u : Fin (j + 1)) : (orbitFinset p u).card = j + 1 := by
    rw [Finset.eq_univ_of_forall fun y => mem_orbitFinset.mpr (hp u y), Finset.card_univ,
      Fintype.card_fin]
  refine (forall_card_orbitFinset_splice ok (insert (Fin.last n)
    (t.val.map Fin.castSuccEmb)) hleft hright p q).trans ?_
  simp only [hpu]
  exact and_congr_left' ⟨fun h => h 0, fun h _ => h⟩

/-- Total weight `x ^ e(σ) * q ^ c(σ)` of the permutations of `m` points all of whose cycle
lengths satisfy `ok`. -/
private noncomputable def okWeightSum {R : Type*} [CommSemiring R] (ok : ℕ → Prop)
    [DecidablePred ok] (x q : R) (m : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ∀ i, ok (orbitFinset σ i).card),
    x ^ excedanceCount m σ * q ^ cycleQuotientCount σ

/-- Pointing at the cycle through the largest point, with cycle lengths restricted by `ok`. -/
private theorem okWeightSum_succ {R : Type*} [CommSemiring R] (ok : ℕ → Prop)
    [DecidablePred ok] (x q : R) (n : ℕ) :
    okWeightSum ok x q (n + 1) =
      q * ∑ j ∈ Finset.range (n + 1), if ok (j + 1) then
        (n.choose j : R) * (cycWeightSum x (j + 1) * okWeightSum ok x q (n - j)) else 0 := by
  classical
  let w : ∀ m, Equiv.Perm (Fin m) → R := fun m σ =>
    if ∀ i, ok (orbitFinset σ i).card then x ^ excedanceCount m σ * q ^ cycleQuotientCount σ
    else 0
  have hW (m : ℕ) : okWeightSum ok x q m = ∑ σ : Equiv.Perm (Fin m), w m σ := by
    rw [okWeightSum, Finset.sum_filter]
  have hweight (c : JoinCase n) : w (n + 1) (joinAll c) =
      if ok (c.1.val + 1) then
        q * (x ^ excedanceCount (c.1.val + 1) c.2.2.1.val * w (n - c.1.val) c.2.2.2)
      else 0 := by
    obtain ⟨j, t, p, r⟩ := c
    change (if ∀ i, ok (orbitFinset (joinChoice t p.val r) i).card then
        x ^ excedanceCount (n + 1) (joinChoice t p.val r) *
          q ^ cycleQuotientCount (joinChoice t p.val r) else 0) = _
    simp only [w]
    have hiff := joinChoice_forall_card ok t p.val r p.property.2
    rw [joinChoice_excedances, joinChoice_cycles t p.val r p.property.2 rfl]
    by_cases h1 : ok (j.val + 1)
    · by_cases h2 : ∀ v, ok (orbitFinset r v).card
      · simp only [hiff.mpr ⟨h1, h2⟩, h1, h2, implies_true, ↓reduceIte, pow_add, pow_succ]
        ring
      · have h3 : ¬ ∀ i, ok (orbitFinset (joinChoice t p.val r) i).card :=
          fun h => h2 (hiff.mp h).2
        simp only [h3, h1, h2, ↓reduceIte, mul_zero]
    · have h3 : ¬ ∀ i, ok (orbitFinset (joinChoice t p.val r) i).card :=
        fun h => h1 (hiff.mp h).1
      simp only [h3, h1, ↓reduceIte]
  have hC (m : ℕ) : (∑ p : CircPerm m, x ^ excedanceCount m p.val) = cycWeightSum x m := by
    rw [cycWeightSum]
    exact (Finset.sum_subtype
      (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin m) => 0 < m ∧ ∀ i j, σ.SameCycle i j))
      (fun _ => by simp)
      (fun σ => x ^ excedanceCount m σ)).symm
  have hcard (v : ℕ) (C : R) :
      (∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard v), C) = (n.choose v : R) * C := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hW, ← (Equiv.ofBijective _ (joinAll_bijective n)).sum_comp]
  simp only [Equiv.ofBijective_apply, hweight]
  rw [Fintype.sum_sigma, Finset.mul_sum,
    ← Finset.sum_coe_sort (Finset.range (n + 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : ok (j.val + 1)
  · simp only [h1, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hC, ← hW, hcard]
    ring
  · simp [h1]

private theorem pointing_identity {R : Type*} [CommRing R] (x : R)
    (n k : ℕ) :
    kCycWeightSum x (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k) := by
  have hweight : ∀ c : CycleCase n k,
      x ^ excedanceCount (n + 1) (joinCase c).val =
        x ^ excedanceCount (c.1.val + 1) c.2.2.1.val *
          x ^ excedanceCount (n - c.1.val) c.2.2.2.val := by
    intro c
    obtain ⟨j, t, p, q⟩ := c
    change x ^ excedanceCount (n + 1) (joinChoice t p.val q.val) =
      x ^ excedanceCount (j.val + 1) p.val * x ^ excedanceCount (n - j.val) q.val
    rw [joinChoice_excedances, pow_add]
  have hC : ∀ m, (∑ p : CircPerm m, x ^ excedanceCount m p.val) =
      cycWeightSum x m := by
    intro m
    rw [cycWeightSum]
    exact (Finset.sum_subtype
      (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin m) => 0 < m ∧ ∀ i j, σ.SameCycle i j))
      (fun _ => by simp)
      (fun σ => x ^ excedanceCount m σ)).symm
  have hK : ∀ m, (∑ q : KCycPerm m k, x ^ excedanceCount m q.val) =
      kCycWeightSum x m k := by
    intro m
    rw [kCycWeightSum]
    exact (Finset.sum_subtype
      (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin m) => cycleQuotientCount σ = k))
      (fun _ => by simp)
      (fun σ => x ^ excedanceCount m σ)).symm
  rw [kCycWeightSum,
    Finset.sum_subtype
      (p := fun σ : Equiv.Perm (Fin (n + 1)) => cycleQuotientCount σ = k + 1)
      (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) => cycleQuotientCount σ = k + 1))
      (fun _ => by simp)
      (fun σ => x ^ excedanceCount (n + 1) σ)]
  calc ∑ _σ : KCycPerm (n + 1) (k + 1), x ^ excedanceCount (n + 1) _σ.val
      = ∑ c : CycleCase n k, x ^ excedanceCount (n + 1) (joinCase c).val :=
        ((joinEquiv n k).sum_comp _).symm
    _ = ∑ c : CycleCase n k, (x ^ excedanceCount (c.1.val + 1) c.2.2.1.val *
        x ^ excedanceCount (n - c.1.val) c.2.2.2.val) :=
        Finset.sum_congr rfl fun c _ => hweight c
    _ = ∑ j : ↥(Finset.range (n + 1)),
        ∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
        ((∑ _p : CircPerm (j.val + 1), x ^ excedanceCount (j.val + 1) _p.val) *
        (∑ _q : KCycPerm (n - j.val) k,
          x ^ excedanceCount (n - j.val) _q.val)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact (Fintype.sum_prod_type _).trans
          (Fintype.sum_mul_sum
            (fun p : CircPerm (j.val + 1) => x ^ excedanceCount (j.val + 1) p.val)
            (fun q : KCycPerm (n - j.val) k =>
              x ^ excedanceCount (n - j.val) q.val)).symm
    _ = ∑ j : ↥(Finset.range (n + 1)),
        ∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
        (cycWeightSum x (j.val + 1) * kCycWeightSum x (n - j.val) k) := by
        simp only [hC, hK]
    _ = ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k) := by
        have hcard : ∀ v (C : R),
            (∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard v), C) =
            (n.choose v : R) * C := by
          intro v C
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        simp only [hcard]
        rw [Finset.sum_coe_sort (Finset.range (n + 1))
          (fun v => (n.choose v : R) *
            (cycWeightSum x (v + 1) * kCycWeightSum x (n - v) k))]

private theorem constantCoeff_cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    PowerSeries.constantCoeff (cycleEGF x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_cycleEGF]
  simp only [cycWeightSum]
  have hempty : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 0) => 0 < 0 ∧ ∀ i j, σ.SameCycle i j) = ∅ :=
    Finset.filter_false_of_mem (fun σ _ => by simp)
  rw [hempty]
  simp

private theorem coeff_zero_kCyc_succ {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (k : ℕ) :
    PowerSeries.coeff 0
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1) =
      0 := by
  rw [coeff_kCyc]
  simp only [kCycWeightSum]
  have hempty : Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 0) => cycleQuotientCount σ = k + 1) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    have h0 : cycleQuotientCount σ = 0 := by
      have hσ : σ = 1 := Equiv.ext fun i => Fin.elim0 i
      rw [hσ, cycleQuotientCount_eq]
      simp
    rw [h0]
    exact iff_of_false (by omega) not_false
  rw [hempty]
  simp

private theorem constantCoeff_kCyc_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) :
    PowerSeries.constantCoeff
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1) =
      0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_kCyc_succ x k

private theorem constantCoeff_pow_cycleEGF_succ {R : Type*} [CommRing R]
    [Algebra ℚ R] (x : R) (k : ℕ) :
    PowerSeries.constantCoeff
        (((((k + 1).factorial : ℚ)⁻¹) • (cycleEGF x) ^ (k + 1) :
          PowerSeries R)) = 0 := by
  rw [PowerSeries.constantCoeff_smul]
  have hC : PowerSeries.constantCoeff ((cycleEGF x) ^ (k + 1)) = 0 := by
    rw [map_pow, constantCoeff_cycleEGF, zero_pow (Nat.succ_ne_zero k)]
  rw [hC, smul_zero]

private theorem derivative_kCyc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (k : ℕ) :
    PowerSeries.derivative
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1) =
      PowerSeries.derivative (cycleEGF x) *
        permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 := by
  ext n
  have hscalar : ∀ j ≤ n,
      (((n + 1).factorial : ℚ)⁻¹ * (n.choose j : ℚ) * ((n + 1 : ℕ) : ℚ)) =
        (((j + 1).factorial : ℚ)⁻¹ * ((j + 1 : ℕ) : ℚ) *
        (((n - j).factorial : ℚ))⁻¹) := by
    intro j hj
    have h1 : (((n + 1).factorial : ℕ) : ℚ) =
        (((n + 1 : ℕ)) : ℚ) * (((n.factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.factorial_succ n
    have h2 : (((j + 1).factorial : ℕ) : ℚ) =
        (((j + 1 : ℕ)) : ℚ) * (((j.factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.factorial_succ j
    have hchoose : ((n.choose j : ℕ) : ℚ) * (((j.factorial : ℕ)) : ℚ) *
        (((n - j : ℕ).factorial : ℕ) : ℚ) = (((n.factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hn0 : (((n.factorial : ℕ)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hj0 : (((j.factorial : ℕ)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : (((n - j : ℕ).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnp1 : (((n + 1 : ℕ)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hjp1 : (((j + 1 : ℕ)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have e1 : ((((n + 1).factorial : ℕ)) : ℚ)⁻¹ * (((n + 1 : ℕ)) : ℚ) =
        ((((n.factorial : ℕ))) : ℚ)⁻¹ := by
      rw [h1, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hnp1, mul_one]
    have e2 : ((((j + 1).factorial : ℕ)) : ℚ)⁻¹ * (((j + 1 : ℕ)) : ℚ) =
        ((((j.factorial : ℕ))) : ℚ)⁻¹ := by
      rw [h2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hjp1, mul_one]
    have e3 : ((n.choose j : ℕ) : ℚ) * ((((n.factorial : ℕ))) : ℚ)⁻¹ =
        ((((j.factorial : ℕ))) : ℚ)⁻¹ * ((((n - j : ℕ).factorial : ℕ)) : ℚ)⁻¹ := by
      field_simp
      linear_combination hchoose
    calc ((n + 1).factorial : ℚ)⁻¹ * ((n.choose j : ℕ) : ℚ) * (((n + 1 : ℕ)) : ℚ)
          = ((n.choose j : ℕ) : ℚ) *
            (((((n + 1).factorial : ℕ)) : ℚ)⁻¹ * (((n + 1 : ℕ)) : ℚ)) := by
            ring
        _ = ((n.choose j : ℕ) : ℚ) * ((((n.factorial : ℕ))) : ℚ)⁻¹ := by
            rw [e1]
        _ = ((((j.factorial : ℕ))) : ℚ)⁻¹ *
            ((((n - j : ℕ).factorial : ℕ)) : ℚ)⁻¹ := e3
        _ = ((((j + 1).factorial : ℕ)) : ℚ)⁻¹ * (((j + 1 : ℕ)) : ℚ) *
            ((((n - j : ℕ).factorial : ℕ)) : ℚ)⁻¹ := by
            rw [← e2]
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.derivative (cycleEGF x)) *
        PowerSeries.coeff b
          (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1)) n,
    coeff_kCyc _ _ (k + 1)]
  simp only [PowerSeries.coeff_derivative, coeff_cycleEGF, coeff_kCyc,
    Algebra.smul_def]
  rw [pointing_identity x n k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by
    have hmem := Finset.mem_range.mp hj
    omega
  have hC0 : (n.choose j : R) = algebraMap ℚ R (((n.choose j : ℕ)) : ℚ) :=
    (map_natCast _ _).symm
  have hM : ((n : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ)) : ℚ) := by
    have e : (((n + 1 : ℕ)) : ℚ) = ((n : ℚ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [e, map_add, map_natCast, map_one]
  have hM1 : ((j : R) + 1) = algebraMap ℚ R (((j + 1 : ℕ)) : ℚ) := by
    have e : (((j + 1 : ℕ)) : ℚ) = ((j : ℚ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [e, map_add, map_natCast, map_one]
  rw [hC0, hM, hM1]
  have hsR := congrArg (algebraMap ℚ R) (hscalar j hj')
  simp only [map_mul] at hsR
  linear_combination
    (cycWeightSum x (j + 1) * kCycWeightSum x (n - j) k) * hsR

private theorem kCyc_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (k : ℕ) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycleEGF x) ^ k := by
  induction k with
  | zero => simpa using permEGF_zeroCycles x
  | succ k ih =>
    change permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = (k + 1)) x 1 =
      (((k + 1).factorial : ℚ)⁻¹) • (cycleEGF x) ^ (k + 1)
    have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
    apply PowerSeries.derivative.ext
    · rw [derivative_kCyc, ih, map_rat_smul (PowerSeries.derivative (R := R)),
        PowerSeries.derivative_pow, Nat.add_sub_cancel]
      have hk0 : (((k.factorial : ℕ)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hkp1 : (((k + 1 : ℕ)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfact : (((k + 1).factorial : ℕ) : ℚ) =
          (((k + 1 : ℕ)) : ℚ) * (((k.factorial : ℕ)) : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      have hscal : ((((k.factorial : ℕ))) : ℚ)⁻¹ =
          ((((k + 1).factorial : ℕ)) : ℚ)⁻¹ * (((k + 1 : ℕ)) : ℚ) := by
        rw [hfact, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hkp1, mul_one]
      have hcast : ((k + 1 : ℕ) : PowerSeries R) =
          algebraMap ℚ (PowerSeries R) (((k + 1 : ℕ)) : ℚ) :=
        (map_natCast _ _).symm
      rw [Algebra.smul_def, Algebra.smul_def, hcast]
      have hsR := congrArg (algebraMap ℚ (PowerSeries R)) hscal
      simp only [map_mul] at hsR
      linear_combination
        (PowerSeries.derivative (cycleEGF x) * (cycleEGF x) ^ k) * hsR
    · rw [constantCoeff_kCyc_succ, constantCoeff_pow_cycleEGF_succ]

private theorem cycleQuotientCount_le (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleQuotientCount σ ≤ n := by
  unfold cycleQuotientCount
  calc Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))
      ≤ Nat.card (Fin n) :=
        Nat.card_le_card_of_surjective _ Quotient.mk_surjective
    _ = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem subst_cycleEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.subst (cycleEGF x) (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  have hC0 : PowerSeries.constantCoeff (cycleEGF x) = 0 := constantCoeff_cycleEGF x
  have hsubst : PowerSeries.HasSubst (cycleEGF x) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hC0
  have hterm : ∀ (n d : ℕ), PowerSeries.coeff d (PowerSeries.exp R) •
      PowerSeries.coeff n ((cycleEGF x) ^ d) =
      PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = d) x 1) := by
    intro n d
    have h := congrArg (PowerSeries.coeff n) (kCyc_eq_pow x d)
    rw [PowerSeries.coeff_smul] at h
    rw [PowerSeries.coeff_exp, h]
    simp only [smul_eq_mul, Algebra.smul_def, one_div]
  ext n
  rw [PowerSeries.coeff_subst' hsubst, coeff_full]
  simp only [hterm]
  have hvanish : ∀ d ∉ Finset.range (n + 1), PowerSeries.coeff n
      (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = d) x 1) = 0 := by
    intro d hd
    have hd' : n < d := by
      rw [Finset.mem_range] at hd
      omega
    rw [coeff_kCyc, kCycWeightSum]
    have hempty : Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => cycleQuotientCount σ = d) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
      have hle := cycleQuotientCount_le n σ
      exact iff_of_false (by omega) not_false
    rw [hempty]
    simp
  have hsup : Function.support (fun d => PowerSeries.coeff n
      (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = d) x 1)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro d hd
    have hd' : PowerSeries.coeff n
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = d) x 1) ≠ 0 :=
      hd
    rw [Finset.mem_coe]
    by_contra hcon
    exact hd' (hvanish d hcon)
  rw [finsum_eq_sum_of_support_subset _ hsup]
  simp only [coeff_kCyc, Algebra.smul_def]
  rw [← Finset.mul_sum]
  congr 1
  simp only [kCycWeightSum]
  rw [Finset.sum_fiberwise_of_maps_to (fun σ _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cycleQuotientCount_le n σ)))]

/-- **Logarithm of the Eulerian generating function.** Let $R$ be a commutative $\mathbb{Q}$-algebra
and $x \in R$, and work with formal power series in $u$ over $R$. For a permutation $\sigma$ write
$e(\sigma)$ for its number of excedances (points $i$ with $\sigma(i) > i$), and let $S_n$ be the
set of permutations of $\{0, \dots, n-1\}$. Let
$A(x,u) = \sum_{n \ge 0} \sum_{\sigma \in S_n} x^{e(\sigma)} u^n/n!$ be the exponential generating
function of excedances over all permutations, and let $C(x,u)$ be the same sum restricted to
circular permutations, that is, to the permutations of $n \ge 1$ points that consist of a single
cycle. Then $\exp C(x,u) = A(x,u)$, that is, $C(x,u) = \ln A(x,u)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 6 (`jis-2025-25.5.7-thm-6`). -/
public theorem exp_circularPermEGF_eq_permEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 := by
  simpa only [cycleEGF] using subst_cycleEGF_eq x

/-- **Excedance generating function of permutations with $k$ cycles.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x \in R$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of
$\sigma$, fixed points included. Let
$A(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} \in R[[u]]$, the inner sum
over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and for $k \ge 0$ let $A_k(x,u)$ be the
same series with the inner sum restricted to the $\sigma$ with $c(\sigma) = k$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A_k(x,u) = L^k/k!$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 43 (`jis-2025-25.5.7-cor-43`). -/
public theorem permEGF_cycleCount_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1 = ((k.factorial : ℚ)⁻¹) • L ^ k
    := by
  have hC0 : PowerSeries.constantCoeff (cycleEGF x) = 0 := constantCoeff_cycleEGF x
  have hLC : L = cycleEGF x := by
    have e1 := logOf_subst_exp L hL0
    have e2 := logOf_subst_exp (cycleEGF x) hC0
    rw [hL] at e1
    rw [subst_cycleEGF_eq] at e2
    exact e1.symm.trans e2
  rw [hLC]
  exact kCyc_eq_pow x k

/-- **Pointing at the cycle through the largest point, cycle lengths restricted.** Let $R$ be a
commutative semiring, $x, q \in R$, let `ok` be a predicate on natural numbers and $n$ a natural
number. For a permutation $\sigma$ write $e(\sigma)$ for its number of excedances (points $i$ with
$\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points included, and call
$\sigma$ admissible when the length of each of its cycles, fixed points counted as cycles of
length one, satisfies `ok`. Let $W(m)$ be the sum of $x^{e(\sigma)} q^{c(\sigma)}$ over the
admissible permutations of $\{0, \dots, m-1\}$ and $C_{m}(x)$ the sum of $x^{e(\sigma)}$ over the
permutations of $\{0, \dots, m-1\}$, $m \ge 1$, that consist of a single cycle. Then
$$W(n+1) = q \sum_{\substack{0 \le j \le n \\ \mathrm{ok}(j+1)}} \binom{n}{j} C_{j+1}(x)\, W(n-j).$$
The $j$-th term counts the permutations whose cycle through the largest point has $j + 1$ points.
-/
public theorem sum_cycleLengths_succ_weight {R : Type*} [CommSemiring R] (ok : ℕ → Prop)
    [DecidablePred ok] (x q : R) (n : ℕ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
        ∀ i, ok (Finset.univ.filter (σ.SameCycle i)).card),
        x ^ excedanceCount (n + 1) σ * q ^ cycleQuotientCount σ =
      q * ∑ j ∈ Finset.range (n + 1), if ok (j + 1) then
        (n.choose j : R) *
          ((∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + 1)) =>
              0 < j + 1 ∧ ∀ a b, σ.SameCycle a b), x ^ excedanceCount (j + 1) σ) *
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n - j)) =>
              ∀ i, ok (Finset.univ.filter (σ.SameCycle i)).card),
              x ^ excedanceCount (n - j) σ * q ^ cycleQuotientCount σ) else 0 := by
  classical
  have horb (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
      Finset.univ.filter (σ.SameCycle i) = orbitFinset σ i := by
    ext y
    simp [mem_orbitFinset]
  have hW (m : ℕ) : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      ∀ i, ok (Finset.univ.filter (σ.SameCycle i)).card),
        x ^ excedanceCount m σ * q ^ cycleQuotientCount σ) = okWeightSum ok x q m := by
    simp only [okWeightSum, horb]
  simp only [hW]
  exact okWeightSum_succ ok x q n

end MetaMathlibExt
