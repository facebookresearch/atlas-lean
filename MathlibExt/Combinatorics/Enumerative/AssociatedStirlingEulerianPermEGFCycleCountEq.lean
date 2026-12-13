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
import MathlibExt.RingTheory.PowerSeries.ExponentialDifferentialEquation
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-!
# Excedance generating functions with a prescribed number of cycles

This module proves `permEGF_cycleCount_eq`, which gives the series
`permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = k) x 1` restricted to
permutations with `k` cycles as `L ^ k / k!` for any exponential logarithm `L` of the
full series. Pointing at the cycle containing the largest point gives a differential
equation relating the fixed-count series to the cycle series, whose unique solution is
the divided power of the cycle series; the logarithm then identifies any exponential
logarithm of the full series with the cycle series. The same cycle-splitting bijection
specialized to cycles of one fixed length proves `rCyclePermEGF_eq_exp`. The proof uses
a private auxiliary series `cycleEGF`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 21 (`jis-2025-25.5.7-thm-21`) and Corollary 43
  (`jis-2025-25.5.7-cor-43`).
-/

namespace MetaMathlibExt

/-- Cycle exponential generating function: the excedance generating function restricted to
circular permutations (single-cycle permutations of a positive number of points). -/
private noncomputable def cycleEGF {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries R :=
  permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1

/-- Total excedance weight of the circular permutations of `n` points. -/
private noncomputable def cycWeightSum {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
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

private theorem sum_circPerm_weight_eq_cycWeightSum {R : Type*} [CommRing R]
    (x : R) (n : ℕ) :
    (∑ p : CircPerm n, x ^ excedanceCount n p.val) = cycWeightSum x n := by
  rw [cycWeightSum]
  exact (Finset.sum_subtype
    (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => 0 < n ∧ ∀ i j, σ.SameCycle i j))
    (fun _ => by simp) (fun σ => x ^ excedanceCount n σ)).symm

private abbrev CycleCase (n k : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)),
    ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
    (CircPerm (j.val + 1) × KCycPerm (n - j.val) k)

private theorem joinChoice_left_card {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) :
    (insert (Fin.last n) (t.val.map Fin.castSuccEmb)).card = j + 1 := by
  rw [Finset.card_insert_of_notMem (by simp [Finset.mem_map, Fin.castSucc_ne_last]),
    Finset.card_map, (Finset.mem_powersetCard.mp t.property).2]

private theorem joinChoice_right_card {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j)) :
    (insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.card = n - j := by
  rw [Finset.card_compl, Fintype.card_fin, joinChoice_left_card t]
  omega

private noncomputable def joinChoice {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) :
    Equiv.Perm (Fin (n + 1)) := by
  have hleft := joinChoice_left_card t
  have hright := joinChoice_right_card t
  exact spliceBlocks (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft hright p q

private theorem joinChoice_orbit {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) :
    orbitFinset (joinChoice t p q) (Fin.last n) =
      insert (Fin.last n) (t.val.map Fin.castSuccEmb) := by
  have hleft := joinChoice_left_card t
  have hright := joinChoice_right_card t
  exact (spliceBlocks_orbit_eq_iff (insert (Fin.last n) (t.val.map Fin.castSuccEmb))
    hleft hright p q (Finset.mem_insert_self _ _)).mpr hp

private theorem joinChoice_cycles {n j k : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) (hq : cycleQuotientCount q = k) :
    cycleQuotientCount (joinChoice t p q) = k + 1 := by
  have hleft := joinChoice_left_card t
  have hright := joinChoice_right_card t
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
  have hleft := joinChoice_left_card t
  have hright := joinChoice_right_card t
  exact spliceBlocks_excedances (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft
    hright p q

private noncomputable def joinCase {n k : ℕ} (c : CycleCase n k) :
    KCycPerm (n + 1) (k + 1) := by
  rcases c with ⟨j, t, p, q⟩
  refine ⟨joinChoice t p.val q.val, ?_⟩
  exact joinChoice_cycles t p.val q.val p.property.2 q.property

private theorem joinCase_val {n k : ℕ} (j : ↥(Finset.range (n + 1)))
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val))
    (p : CircPerm (j.val + 1))
    (q : KCycPerm (n - j.val) k) :
    (joinCase (n := n) (k := k) ⟨j, t, p, q⟩).val = joinChoice t p.val q.val :=
  rfl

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
  have hleft := joinChoice_left_card t
  have hright := joinChoice_right_card t
  exact spliceBlocks_injective (insert (Fin.last n) (t.val.map Fin.castSuccEmb)) hleft
    hright h

private theorem joinCase_injective (n k : ℕ) :
    Function.Injective (joinCase (n := n) (k := k)) := by
  rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ h
  have hval := congrArg (fun σ : KCycPerm (n + 1) (k + 1) => σ.val) h
  rw [joinCase_val, joinCase_val] at hval
  clear h
  have ht : t.val = t'.val :=
    joinChoice_label_injective t t' p.val q.val p'.val q'.val p.property.2
      p'.property.2 hval
  have hj : j = j' := Subtype.ext
    ((Finset.mem_powersetCard.mp t.property).2.symm.trans
      ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.property).2))
  subst j'
  have ht' : t = t' := Subtype.ext ht
  subst t'
  have hprod := joinChoice_injective t p.val p'.val q.val q'.val hval
  clear hval
  have hp : p.val = p'.val := congrArg Prod.fst hprod
  have hq : q.val = q'.val := congrArg Prod.snd hprod
  have hp' : p = p' := Subtype.ext hp
  have hq' : q = q' := Subtype.ext hq
  subst p' q'
  rfl

private theorem joinCase_surjective (n k : ℕ) :
    Function.Surjective (joinCase (n := n) (k := k)) := by
  rintro ⟨σ, hσ⟩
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
  have hq : cycleQuotientCount q = k := by
    have hsplit : cycleQuotientCount (joinChoice t p q) =
        cycleQuotientCount p + cycleQuotientCount q :=
      cycleQuotientCount_splice s ha hb p q
    rw [hjoin, hσ, cycleQuotientCount_circular p (by omega) hp] at hsplit
    omega
  refine ⟨⟨j, t, ⟨p, ⟨by omega, hp⟩⟩, ⟨q, hq⟩⟩, ?_⟩
  exact Subtype.ext hjoin

private noncomputable def joinEquiv (n k : ℕ) :
    CycleCase n k ≃ KCycPerm (n + 1) (k + 1) :=
  Equiv.ofBijective joinCase ⟨joinCase_injective n k, joinCase_surjective n k⟩

private theorem pointing_identity {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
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
        simp only [sum_circPerm_weight_eq_cycWeightSum, hK]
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

private theorem factorial_choose_succ_identity (n j : ℕ) (hj : j ≤ n) :
    ((n + 1).factorial : ℚ)⁻¹ * (n.choose j : ℚ) * (n + 1 : ℚ) =
      ((j + 1).factorial : ℚ)⁻¹ * (j + 1 : ℚ) * ((n - j).factorial : ℚ)⁻¹ := by
  have h1 : (((n + 1).factorial : ℕ) : ℚ) =
      (n + 1 : ℚ) * (n.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ n
  have h2 : (((j + 1).factorial : ℕ) : ℚ) =
      (j + 1 : ℚ) * (j.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ j
  have hchoose : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hnp1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have hjp1 : (j + 1 : ℚ) ≠ 0 := by positivity
  have e1 : ((n + 1).factorial : ℚ)⁻¹ * (n + 1 : ℚ) =
      (n.factorial : ℚ)⁻¹ := by
    rw [h1, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hnp1, mul_one]
  have e2 : ((j + 1).factorial : ℚ)⁻¹ * (j + 1 : ℚ) =
      (j.factorial : ℚ)⁻¹ := by
    rw [h2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hjp1, mul_one]
  have e3 : (n.choose j : ℚ) * (n.factorial : ℚ)⁻¹ =
      (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := by
    field_simp
    linear_combination hchoose
  calc
    _ = (n.choose j : ℚ) * (((n + 1).factorial : ℚ)⁻¹ * (n + 1 : ℚ)) := by ring
    _ = (n.choose j : ℚ) * (n.factorial : ℚ)⁻¹ := by rw [e1]
    _ = (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := e3
    _ = _ := by rw [← e2]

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
    simpa only [Nat.cast_add, Nat.cast_one] using factorial_choose_succ_identity n j hj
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

private theorem card_orbitFinset_eq_filter {α : Type*} [Fintype α] [DecidableEq α]
    {p : Equiv.Perm α} {x : α} :
    (orbitFinset p x).card = (Finset.univ.filter (p.SameCycle x)).card := by
  apply congrArg Finset.card
  ext y
  rw [mem_orbitFinset]
  simp

/-- A permutation split at the cycle containing its largest point, without recording its
number of cycles. -/
private abbrev PermCycleCase (n : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)),
    ↥((Finset.univ : Finset (Fin n)).powersetCard j.val) ×
      (CircPerm (j.val + 1) × Equiv.Perm (Fin (n - j.val)))

private noncomputable def joinPermCycleCase {n : ℕ} (c : PermCycleCase n) :
    Equiv.Perm (Fin (n + 1)) :=
  joinChoice c.2.1 c.2.2.1.val c.2.2.2

private theorem joinPermCycleCase_injective (n : ℕ) :
    Function.Injective (joinPermCycleCase (n := n)) := by
  rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ h
  have ht : t.val = t'.val :=
    joinChoice_label_injective t t' p.val q p'.val q' p.property.2 p'.property.2 h
  have hj : j = j' := Subtype.ext
    ((Finset.mem_powersetCard.mp t.property).2.symm.trans
      ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.property).2))
  subst j'
  have ht' : t = t' := Subtype.ext ht
  subst t'
  have hprod := joinChoice_injective t p.val p'.val q q' h
  have hp : p = p' := Subtype.ext (congrArg Prod.fst hprod)
  have hq : q = q' := congrArg Prod.snd hprod
  subst p' q'
  rfl

private theorem joinPermCycleCase_surjective (n : ℕ) :
    Function.Surjective (joinPermCycleCase (n := n)) := by
  intro σ
  have hpos : 0 < cycleQuotientCount σ := by
    rw [cycleQuotientCount]
    let _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
      ⟨Quotient.mk _ (Fin.last n)⟩
    exact Nat.card_pos
  let k := cycleQuotientCount σ - 1
  have hk : cycleQuotientCount σ = k + 1 := by
    dsimp only [k]
    omega
  obtain ⟨c, hc⟩ := joinCase_surjective n k (⟨σ, hk⟩ : KCycPerm (n + 1) (k + 1))
  obtain ⟨j, t, p, q⟩ := c
  refine ⟨⟨j, t, p, q.val⟩, ?_⟩
  exact congrArg Subtype.val hc

private noncomputable def joinPermCycleEquiv (n : ℕ) :
    PermCycleCase n ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective joinPermCycleCase
    ⟨joinPermCycleCase_injective n, joinPermCycleCase_surjective n⟩

private theorem joinChoice_orbit_left {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) (u : Fin (j + 1)) :
    (orbitFinset p u).map
        ((insert (Fin.last n) (t.val.map Fin.castSuccEmb)).orderEmbOfFin
          (joinChoice_left_card t)).toEmbedding =
      orbitFinset (joinChoice t p q)
        ((insert (Fin.last n) (t.val.map Fin.castSuccEmb)).orderEmbOfFin
          (joinChoice_left_card t) u) := by
  let s := insert (Fin.last n) (t.val.map Fin.castSuccEmb)
  have ha : s.card = j + 1 := by simpa only [s] using joinChoice_left_card t
  have hb : sᶜ.card = n - j := by simpa only [s] using joinChoice_right_card t
  simpa only [joinChoice] using spliceBlocks_orbit_left s ha hb p q u

private theorem joinChoice_orbit_right {n j : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j))) (u : Fin (n - j)) :
    (orbitFinset q u).map
        ((insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.orderEmbOfFin
          (joinChoice_right_card t)).toEmbedding =
      orbitFinset (joinChoice t p q)
        ((insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.orderEmbOfFin
          (joinChoice_right_card t) u) := by
  let s := insert (Fin.last n) (t.val.map Fin.castSuccEmb)
  have ha : s.card = j + 1 := by simpa only [s] using joinChoice_left_card t
  have hb : sᶜ.card = n - j := by simpa only [s] using joinChoice_right_card t
  simpa only [joinChoice] using spliceBlocks_orbit_right s ha hb p q u

private theorem isRCyclePerm_joinChoice_iff {n j r : ℕ}
    (t : ↥((Finset.univ : Finset (Fin n)).powersetCard j))
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j)))
    (hp : ∀ x y, p.SameCycle x y) :
    IsRCyclePerm r (n + 1) (joinChoice t p q) ↔
      j + 1 = r ∧ IsRCyclePerm r (n - j) q := by
  constructor
  · intro h
    have hj := h (Fin.last n)
    rw [← card_orbitFinset_eq_filter] at hj
    rw [joinChoice_orbit t p q hp] at hj
    have hj' : j + 1 = r := by
      rw [joinChoice_left_card t] at hj
      exact hj
    refine ⟨hj', fun u => ?_⟩
    rw [← card_orbitFinset_eq_filter]
    have hu := h
        ((insert (Fin.last n) (t.val.map Fin.castSuccEmb))ᶜ.orderEmbOfFin
          (joinChoice_right_card t) u)
    rw [← card_orbitFinset_eq_filter] at hu
    rw [← joinChoice_orbit_right t p q u, Finset.card_map] at hu
    exact hu
  · rintro ⟨hj, hq⟩ u
    suffices (orbitFinset (joinChoice t p q) u).card = r by
      rw [card_orbitFinset_eq_filter] at this
      exact this
    let s := insert (Fin.last n) (t.val.map Fin.castSuccEmb)
    have ha : s.card = j + 1 := by simpa only [s] using joinChoice_left_card t
    have hb : sᶜ.card = n - j := by simpa only [s] using joinChoice_right_card t
    by_cases hu : u ∈ s
    · obtain ⟨v, rfl⟩ : u ∈ Set.range (s.orderEmbOfFin ha) := by simpa using hu
      rw [← joinChoice_orbit_left t p q v, Finset.card_map]
      have horbit : orbitFinset p v = Finset.univ :=
        Finset.eq_univ_of_forall fun w => mem_orbitFinset.mpr (hp v w)
      rw [horbit, Finset.card_univ, Fintype.card_fin, hj]
    · obtain ⟨v, rfl⟩ : u ∈ Set.range (sᶜ.orderEmbOfFin hb) := by simpa using hu
      rw [← joinChoice_orbit_right t p q v, Finset.card_map]
      have hv := hq v
      rw [← card_orbitFinset_eq_filter] at hv
      exact hv

private noncomputable def rCycleWeightSum {R : Type*} [CommRing R]
    (x : R) (r n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (IsRCyclePerm r n), x ^ excedanceCount n σ

private theorem rCycleWeightSum_succ {R : Type*} [CommRing R] (x : R) (r n : ℕ)
    (hr : 2 ≤ r) :
    rCycleWeightSum x r (n + 1) =
      if r - 1 ≤ n then
        (n.choose (r - 1) : R) *
          (cycWeightSum x r * rCycleWeightSum x r (n - (r - 1)))
      else 0 := by
  classical
  have hR (m : ℕ) :
      (∑ q : Equiv.Perm (Fin m),
        if IsRCyclePerm r m q then x ^ excedanceCount m q else 0) =
        rCycleWeightSum x r m := by
    rw [rCycleWeightSum, ← Finset.sum_filter]
  rw [rCycleWeightSum, Finset.sum_filter]
  calc
    (∑ σ : Equiv.Perm (Fin (n + 1)),
        if IsRCyclePerm r (n + 1) σ then x ^ excedanceCount (n + 1) σ else 0) =
        ∑ c : PermCycleCase n,
          if IsRCyclePerm r (n + 1) (joinPermCycleCase c) then
            x ^ excedanceCount (n + 1) (joinPermCycleCase c) else 0 :=
      ((joinPermCycleEquiv n).sum_comp _).symm
    _ = ∑ j : ↥(Finset.range (n + 1)),
        ∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
          ∑ p : CircPerm (j.val + 1),
            ∑ q : Equiv.Perm (Fin (n - j.val)),
              if j.val + 1 = r ∧ IsRCyclePerm r (n - j.val) q then
                x ^ excedanceCount (j.val + 1) p.val *
                  x ^ excedanceCount (n - j.val) q
              else 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      change (if IsRCyclePerm r (n + 1) (joinChoice t p.val q) then
          x ^ excedanceCount (n + 1) (joinChoice t p.val q) else 0) = _
      simp only [isRCyclePerm_joinChoice_iff t p.val q p.property.2]
      rw [joinChoice_excedances, pow_add]
    _ = ∑ j : ↥(Finset.range (n + 1)),
        if j.val + 1 = r then
          (n.choose j.val : R) *
            (cycWeightSum x (j.val + 1) * rCycleWeightSum x r (n - j.val))
        else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val + 1 = r
      · rw [ite_eq_left hj]
        simp only [hj, true_and]
        have hinner :
            (∑ p : CircPerm (j.val + 1),
              ∑ q : Equiv.Perm (Fin (n - j.val)),
                if IsRCyclePerm r (n - j.val) q then
                  x ^ excedanceCount (j.val + 1) p.val *
                    x ^ excedanceCount (n - j.val) q
                else 0) =
              cycWeightSum x (j.val + 1) * rCycleWeightSum x r (n - j.val) := by
          calc
            _ = ∑ p : CircPerm (j.val + 1),
                x ^ excedanceCount (j.val + 1) p.val *
                  (∑ q : Equiv.Perm (Fin (n - j.val)),
                    if IsRCyclePerm r (n - j.val) q then
                      x ^ excedanceCount (n - j.val) q else 0) := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro q _
              by_cases hq : IsRCyclePerm r (n - j.val) q <;> simp [hq]
            _ = (∑ p : CircPerm (j.val + 1),
                  x ^ excedanceCount (j.val + 1) p.val) *
                (∑ q : Equiv.Perm (Fin (n - j.val)),
                  if IsRCyclePerm r (n - j.val) q then
                    x ^ excedanceCount (n - j.val) q else 0) := by
              rw [Finset.sum_mul]
            _ = _ := by rw [sum_circPerm_weight_eq_cycWeightSum, hR]
        rw [show (∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
            ∑ p : CircPerm (j.val + 1),
              ∑ q : Equiv.Perm (Fin (n - j.val)),
                if IsRCyclePerm r (n - j.val) q then
                  x ^ excedanceCount (j.val + 1) p.val *
                    x ^ excedanceCount (n - j.val) q else 0) =
              ∑ _t : ↥((Finset.univ : Finset (Fin n)).powersetCard j.val),
                (cycWeightSum x (j.val + 1) *
                  rCycleWeightSum x r (n - j.val)) from
            Finset.sum_congr rfl fun _ _ => hinner]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          hj]
      · rw [ite_eq_right hj]
        apply Finset.sum_eq_zero
        intro t _
        apply Finset.sum_eq_zero
        intro p _
        apply Finset.sum_eq_zero
        intro q _
        simp [hj]
    _ = _ := by
      rw [Finset.sum_coe_sort (Finset.range (n + 1))
        (fun j => if j + 1 = r then
          (n.choose j : R) * (cycWeightSum x (j + 1) * rCycleWeightSum x r (n - j))
        else 0)]
      by_cases hrn : r - 1 ≤ n
      · rw [ite_eq_left hrn, Finset.sum_eq_single (r - 1)]
        · have hr' : r - 1 + 1 = r := by omega
          simp [hr']
        · intro j hj hne
          rw [ite_eq_right]
          omega
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · rw [ite_eq_right hrn]
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right]
        intro heq
        have hjn := Finset.mem_range.mp hj
        omega

private theorem coeff_rCyclePermEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r n : ℕ) :
    PowerSeries.coeff n (permExcedanceCycleEGF (IsRCyclePerm r) x 1) =
      ((n.factorial : ℚ)⁻¹) • rCycleWeightSum x r n := by
  rw [coeff_permExcedanceCycleEGF]
  simp only [rCycleWeightSum, one_pow, mul_one]

private theorem circularRCycle_coefficient {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    (((r.factorial : ℚ)⁻¹) •
      (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) =
      ((r.factorial : ℚ)⁻¹) • cycWeightSum x r := by
  have h := congrArg (PowerSeries.coeff r) (circularRCyclePermEGF_eq x r hr)
  rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_C_mul_X_pow] at h
  simp only [one_pow, mul_one, ite_true] at h
  have hf : Finset.univ.filter (fun σ : Equiv.Perm (Fin r) =>
      ((0 < r ∧ ∀ i j, σ.SameCycle i j) ∧ True)) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin r) =>
        0 < r ∧ ∀ i j, σ.SameCycle i j) := by
    ext σ
    simp
  rw [hf] at h
  simpa only [cycWeightSum] using h.symm

private theorem derivative_rCyclePermEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRCyclePerm r) x 1) =
      PowerSeries.derivative
          (permExcedanceCycleEGF
            (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r) x 1) *
        permExcedanceCycleEGF (IsRCyclePerm r) x 1 := by
  let a : R := ((r.factorial : ℚ)⁻¹) •
    (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)
  rw [circularRCyclePermEGF_eq x r hr]
  have ha : a = ((r.factorial : ℚ)⁻¹) • cycWeightSum x r := by
    exact circularRCycle_coefficient x r hr
  have hder : PowerSeries.derivative
      (PowerSeries.C a * (PowerSeries.X : PowerSeries R) ^ r) =
      PowerSeries.C a * PowerSeries.C (r : R) * PowerSeries.X ^ (r - 1) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X_pow]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  rw [show PowerSeries.C (((r.factorial : ℚ)⁻¹) •
      (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
      PowerSeries.X ^ r = PowerSeries.C a * PowerSeries.X ^ r by rfl, hder]
  have hform :
      (PowerSeries.C a * PowerSeries.C (r : R) * PowerSeries.X ^ (r - 1)) *
          permExcedanceCycleEGF (IsRCyclePerm r) x 1 =
        PowerSeries.C (a * (r : R)) *
          (PowerSeries.X ^ (r - 1) * permExcedanceCycleEGF (IsRCyclePerm r) x 1) := by
    rw [← map_mul]
    ring
  rw [hform]
  ext n
  rw [PowerSeries.coeff_derivative, coeff_rCyclePermEGF,
    rCycleWeightSum_succ x r n hr, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  by_cases hn : r - 1 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, coeff_rCyclePermEGF, ha]
    simp only [Algebra.smul_def]
    have hr' : r - 1 + 1 = r := by omega
    have hs := factorial_choose_succ_identity n (r - 1) hn
    rw [hr'] at hs
    have hrQ : ((r - 1 : ℕ) : ℚ) + 1 = (r : ℚ) := by
      exact_mod_cast hr'
    rw [hrQ] at hs
    have hchoose : (n.choose (r - 1) : R) =
        algebraMap ℚ R (n.choose (r - 1) : ℚ) := (map_natCast _ _).symm
    have hn1 : ((n : R) + 1) = algebraMap ℚ R (n + 1 : ℚ) := by
      rw [map_add, map_natCast, map_one]
    have hrR : (r : R) = algebraMap ℚ R (r : ℚ) := (map_natCast _ _).symm
    rw [hchoose, hn1, hrR]
    have hsR := congrArg (algebraMap ℚ R) hs
    simp only [map_mul] at hsR
    linear_combination
      (cycWeightSum x r * rCycleWeightSum x r (n - (r - 1))) * hsR
  · rw [ite_eq_right hn, ite_eq_right hn]
    simp

/-- **Excedance generating function of permutations with all cycles of length $r$.** Let $R$ be
a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ let $\operatorname{exc}(\sigma)$ be the number of points $i$ with
$\sigma(i) > i$, and let $A_{r-1}(x) = \sum_{\sigma} x^{\operatorname{exc}(\sigma)}$, summed
over all permutations of $\{0, \dots, r-2\}$. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{\operatorname{exc}(\sigma)} u^n/n!$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed points
counted as cycles of length one) have length exactly $r$. Then, as formal power series in $u$
over $R$,
$$A^{(r)}(x,u) = \exp\left(\frac{x A_{r-1}(x)\, u^r}{r!}\right).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 21 (`jis-2025-25.5.7-thm-21`). -/
public theorem rCyclePermEGF_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRCyclePerm r) x 1 =
      PowerSeries.subst
        (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
          PowerSeries.X ^ r)
        (PowerSeries.exp R) := by
  let F := permExcedanceCycleEGF
    (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = r) x 1
  rw [← circularRCyclePermEGF_eq x r hr]
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    dsimp only [F]
    rw [circularRCyclePermEGF_eq x r hr]
    simp [show r ≠ 0 by omega]
  have hA : PowerSeries.constantCoeff
      (permExcedanceCycleEGF (IsRCyclePerm r) x 1) = 1 := by
    have hp : IsRCyclePerm r 0 (1 : Equiv.Perm (Fin 0)) := fun i => Fin.elim0 i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_permExcedanceCycleEGF]
    simp [Finset.univ_unique, Finset.filter_singleton, hp, excedanceCount]
  change permExcedanceCycleEGF (IsRCyclePerm r) x 1 =
    PowerSeries.subst F (PowerSeries.exp R)
  exact PowerSeries.eq_subst_exp_of_derivative (F := F) hF0 hA
    (derivative_rCyclePermEGF x r hr)

end MetaMathlibExt
