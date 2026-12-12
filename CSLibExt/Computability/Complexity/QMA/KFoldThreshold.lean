/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator
public import CSLibExt.Computability.Complexity.QMA.KFoldCircuit
public import CSLibExt.Computability.Complexity.QMA.ThresholdAmplification
public import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction

/-!
# The k-fold threshold identity

The `k`-fold threshold verifier `kfoldGates` runs `k` copies of one verifier on disjoint
registers, counts the copies whose output qubit is set and accepts when at least `T` are. For
every witness vector `Ψ` on the `k` witness blocks, entangled across blocks or not, its
acceptance weight is `Re ⟪Ψ, T_k Ψ⟫`, where `T_k` is the threshold operator of the acceptance
operator of one copy; for a unit vector this is the acceptance probability. Before the counter,
on a product witness, the state factors into the input and clean counter state on the bits
outside the copies and the verifier's output state on each copy. One copy with threshold one
accepts exactly as the verifier does. The identity needs `|x| + m + a > 0`: with no verifier
qubits every copy output sits at position `0`, which is also the first counter work cell, so
the counter layout is not injective even for one copy.

Source: error reduction by parallel repetition attributed by Marriott and Watrous to Kitaev
(A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.2); threshold construction from C. Marriott and
J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14 (2005), 122-152,
Section 3 (the discussion after Theorem 3.2).
-/

@[expose] public section

open scoped BigOperators Matrix
open Cslib.Complexity.Classes
namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-- Positions of the bits outside every copy: the input, then the counter. -/
def kfoldRestPos (k n m a r : ℕ) : ℕ :=
  if r < n then r else kfoldWorkBase k n m a + (r - n)

/-! ### Bits and views -/

/-- Bit `q < a` of `v % 2 ^ a` is bit `q` of `v`. -/
private theorem kfold_qBit_mod {a q : ℕ} (v : ℕ) (hq : q < a) :
    qBit q (v % 2 ^ a) = qBit q v := by
  apply Fin.ext
  simp only [qBit]
  show ((v % 2 ^ a) / 2 ^ q) % 2 = (v / 2 ^ q) % 2
  have hle : q ≤ a := Nat.le_of_lt hq
  have ha : a = q + (a - q) := (Nat.add_sub_cancel' hle).symm
  conv_lhs => rw [ha, pow_add]
  rw [Nat.mod_mul_right_div_self]
  have hdvd : 2 ∣ 2 ^ (a - q) := by
    have hpos : 0 < a - q := Nat.sub_pos_of_lt hq
    calc 2 = 2 ^ 1 := by norm_num
      _ ∣ 2 ^ (a - q) := pow_dvd_pow 2 (by omega : 1 ≤ a - q)
  exact Nat.mod_mod_of_dvd _ hdvd
/-- Bit `q` of `v / 2 ^ a` is bit `a + q` of `v`. -/
private theorem kfold_qBit_div (a q v : ℕ) : qBit q (v / 2 ^ a) = qBit (a + q) v := by
  apply Fin.ext
  simp only [qBit]
  show ((v / 2 ^ a) / 2 ^ q) % 2 = (v / 2 ^ (a + q)) % 2
  rw [Nat.div_div_eq_div_mul, pow_add]
/-- Two views are equal when they read equal bits. -/
private theorem kfold_relabelView_ext {n N N' : ℕ} {π π' : ℕ → ℕ} {u : Fin (2 ^ N)}
    {v : Fin (2 ^ N')} (h : ∀ q, q < n → qBit (π q) u.val = qBit (π' q) v.val) :
    QuantumGates.relabelView n π u = QuantumGates.relabelView n π' v := by
  apply QuantumGates.fin_eq_of_qBit_eq
  intro k hk
  rw [QuantumGates.qBit_relabelView _ _ _ hk, QuantumGates.qBit_relabelView _ _ _ hk]
  exact h k hk
/-- A view of a view is the view along the composed positions, for position maps where every
source position below `n` is sent below `n'` by `σ` (hypothesis `hσ`). -/
private theorem kfold_relabelView_relabelView {n n' N : ℕ} {σ π : ℕ → ℕ}
    (hσ : ∀ q, q < n → σ q < n') (u : Fin (2 ^ N)) :
    QuantumGates.relabelView n σ (QuantumGates.relabelView n' π u) =
      QuantumGates.relabelView n (fun q => π (σ q)) u := by
  apply QuantumGates.fin_eq_of_qBit_eq
  intro q hq
  rw [QuantumGates.qBit_relabelView _ _ _ hq,
    QuantumGates.qBit_relabelView _ _ _ (hσ q hq),
    QuantumGates.qBit_relabelView _ _ _ hq]
/-- A tensor product reads its low factor on bits `0, …, a - 1` and its high factor on bits
`a, …, a + b - 1`. -/
private theorem kfold_tensorProd_apply {a b : ℕ} (φ : Fin (2 ^ a) → ℂ) (χ : Fin (2 ^ b) → ℂ)
    (s : Fin (2 ^ (a + b))) :
    tensorProd φ χ s = φ (QuantumGates.relabelView a (fun q => q) s) *
      χ (QuantumGates.relabelView b (fun q => a + q) s) := by
  simp only [tensorProd]
  congr 1
  · congr 1
    apply QuantumGates.fin_eq_of_qBit_eq
    intro q hq
    have h1 : qBit q (s.val % 2 ^ a) = qBit q s.val := kfold_qBit_mod s.val hq
    have h2 : qBit q (QuantumGates.relabelView a (fun q => q) s).val =
        qBit ((fun q => q) q) s.val :=
      QuantumGates.qBit_relabelView a (fun q => q) s hq
    simp only at h2
    rw [h1, h2]
  · congr 1
    apply QuantumGates.fin_eq_of_qBit_eq
    intro q hq
    have h1 : qBit q (s.val / 2 ^ a) = qBit (a + q) s.val := kfold_qBit_div a q s.val
    have h2 : qBit q (QuantumGates.relabelView b (fun q => a + q) s).val =
        qBit ((fun q => a + q) q) s.val :=
      QuantumGates.qBit_relabelView b (fun q => a + q) s hq
    simp only at h2
    rw [h1, h2]
/-- Block digit `i` is the view of the `m` bits from position `i * m` on. -/
private theorem kfold_blockDigit_eq {k m : ℕ} (i : Fin k) (s : Fin (2 ^ (k * m))) :
    blockDigit k m i s = QuantumGates.relabelView m (fun r => i.val * m + r) s := by
  apply QuantumGates.fin_eq_of_qBit_eq
  intro q hq
  simp only [blockDigit]
  have hmod : qBit q (s.val / 2 ^ (i.val * m) % 2 ^ m) =
      qBit q (s.val / 2 ^ (i.val * m)) :=
    kfold_qBit_mod _ hq
  have hdiv : qBit q (s.val / 2 ^ (i.val * m)) = qBit (i.val * m + q) s.val :=
    kfold_qBit_div _ q s.val
  have hview : qBit q (QuantumGates.relabelView m (fun r => i.val * m + r) s).val =
      qBit ((fun r => i.val * m + r) q) s.val :=
    QuantumGates.qBit_relabelView m (fun r => i.val * m + r) s hq
  simp only at hview
  rw [hmod, hdiv, hview]
/-- The all-zero state is `1` exactly at the index whose bits are all clear. -/
private theorem kfold_zeroState_apply {a : ℕ} (s : Fin (2 ^ a)) :
    zeroState a s = if ∀ q, q < a → qBit q s.val = 0 then 1 else 0 := by
  have hzero : ∀ k : ℕ, qBit k 0 = 0 := by
    intro k
    apply Fin.ext
    simp only [qBit]
    show (0 / 2 ^ k) % 2 = (0 : Fin 2).val
    simp
  simp only [zeroState]
  have hall : (∀ q, q < a → qBit q s.val = 0) ↔ s.val = 0 := by
    constructor
    · intro h
      have hz : ∀ k, k < a → qBit k s.val = qBit k (0 : Fin (2 ^ a)).val := by
        intro k hk
        rw [h k hk]
        change (0 : Fin 2) = qBit k 0
        exact (hzero k).symm
      have hst : s = (0 : Fin (2 ^ a)) := QuantumGates.fin_eq_of_qBit_eq hz
      have hval := congrArg Fin.val hst
      simpa using hval
    · intro hs q hq
      rw [hs]
      exact hzero q
  simp only [hall]
/-- Where the basis state of `x` is `1`, it is the indicator of that index. -/
private theorem kfold_basisState_apply {x : List Bool} {t : Fin (2 ^ x.length)}
    (ht : basisState x t = 1) (s : Fin (2 ^ x.length)) :
    basisState x s = if s = t then 1 else 0 := by
  have htval : t.val = qNumOf x := by
    by_contra hcon
    simp only [basisState, hcon] at ht
    norm_num at ht
  simp only [basisState, ← htval]
  by_cases hst : s = t
  · subst hst
    simp
  · have hval : ¬ s.val = t.val := fun h => hst (Fin.ext h)
    simp [hst, hval]
/-- A basis witness is the block product of its basis digits. -/
private theorem kfold_single_eq_blockProd {k m : ℕ} (w : Fin (2 ^ (k * m))) :
    (Pi.single w 1 : Fin (2 ^ (k * m)) → ℂ) =
      blockProd (fun i => Pi.single (blockDigit k m i w) 1) := by
  funext s
  simp only [blockProd, Pi.single_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, forall_true_left]
  have hall : (∀ i, blockDigit k m i s = blockDigit k m i w) ↔ s = w := by
    constructor
    · intro h
      have hsymm : (blockEquiv k m).symm s = (blockEquiv k m).symm w := by
        funext i
        rw [blockEquiv_symm_apply, blockEquiv_symm_apply]
        exact h i
      have hinj := (blockEquiv k m).symm.injective
      exact hinj hsymm
    · intro h
      subst h
      intro i
      rfl
  simp only [hall]
/-- The state of the bits outside the copies has squared norm one. -/
private theorem kfold_star_dotProduct_rest (x : List Bool) (j : ℕ) :
    star (tensorProd (basisState x) (zeroState j)) ⬝ᵥ
      tensorProd (basisState x) (zeroState j) = 1 := by
  have hstar : ∀ z : ℂ, star z * z = ↑(Complex.normSq z) := by
    intro z
    rw [Complex.star_def]
    exact (Complex.normSq_eq_conj_mul_self).symm
  have hre : ∀ z : ℂ, (starRingEnd ℂ z * z).re = Complex.normSq z := by
    intro z
    rw [← Complex.normSq_eq_conj_mul_self]
    exact Complex.ofReal_re _
  have hsq : sqNorm (tensorProd (basisState x) (zeroState j)) = 1 := by
    rw [sqNorm_tensorProd, sqNorm_basisState, sqNorm_zeroState, mul_one]
  have hsum : (∑ s, Complex.normSq (tensorProd (basisState x) (zeroState j) s)) = 1 := by
    have hsq2 : sqNorm (tensorProd (basisState x) (zeroState j)) =
        ∑ s, Complex.normSq (tensorProd (basisState x) (zeroState j) s) := by
      simp only [sqNorm, hre]
    rw [hsq] at hsq2
    exact hsq2.symm
  have hdot : star (tensorProd (basisState x) (zeroState j)) ⬝ᵥ
      tensorProd (basisState x) (zeroState j) =
      ∑ s, (↑(Complex.normSq (tensorProd (basisState x) (zeroState j) s)) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, hstar]
  rw [hdot, ← Complex.ofReal_sum]
  rw [hsum]
  simp

/-! ### Layout -/

/-- The register is `k` copies of `n + m + a` qubits and `n + (k + 2)` further qubits. -/
private theorem kfold_width (k n m a : ℕ) :
    n + k * m + kfoldAncilla k n a = k * (n + m + a) + (n + (k + 2)) := by
  simp only [kfoldAncilla]
  ring
/-- Rest positions lie in the register. -/
private theorem kfoldRestPos_lt {k n m a r : ℕ} (hr : r < n + (k + 2)) :
    kfoldRestPos k n m a r < n + k * m + kfoldAncilla k n a := by
  by_cases h : r < n
  · simp only [kfoldRestPos, kfoldWorkBase, kfoldAncilla, h, ite_true]
    omega
  · simp only [kfoldRestPos, kfoldWorkBase, kfoldAncilla, h, ite_false]
    omega
/-- Rest positions avoid every copy position. -/
private theorem kfoldCopyPos_ne_kfoldRestPos {k n m a i q : ℕ} (hi : i < k)
    (hq : q < n + m + a) (r : ℕ) :
    kfoldCopyPos k n m a i q ≠ kfoldRestPos k n m a r := by
  obtain ⟨hlo, hhi⟩ := kfoldCopyPos_mem hi hq
  by_cases h : r < n
  · simp only [kfoldRestPos, h, ite_true]
    omega
  · simp only [kfoldRestPos, h, ite_false]
    omega
/-- Every position of the register is a copy position or a rest position. -/
private theorem kfold_cover {k n m a p : ℕ} (hp : p < n + k * m + kfoldAncilla k n a) :
    (∃ i : Fin k, ∃ q, q < n + m + a ∧ kfoldCopyPos k n m a i.val q = p) ∨
      ∃ r, r < n + (k + 2) ∧ kfoldRestPos k n m a r = p := by
  have hW : kfoldWorkBase k n m a = n + k * m + k * (n + a) := rfl
  have htot : n + k * m + kfoldAncilla k n a = kfoldWorkBase k n m a + (k + 2) := by
    unfold kfoldAncilla kfoldWorkBase
    ring
  rw [htot] at hp
  have hle : n + k * m ≤ kfoldWorkBase k n m a := by
    unfold kfoldWorkBase
    omega
  by_cases h1 : p < n
  · refine Or.inr ⟨p, by omega, ?_⟩
    simp only [kfoldRestPos, h1, ite_true]
  · by_cases h2 : p < n + k * m
    · have hkm : 0 < k * m := by omega
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h
        · simp [h0] at hkm
        · exact h
      have hmod : (p - n) % m < m := Nat.mod_lt _ hm
      have hdiv : (p - n) / m < k := by
        rw [Nat.div_lt_iff_lt_mul hm]
        omega
      have hq1 : ¬ n + (p - n) % m < n := by omega
      have hq2 : n + (p - n) % m < n + m := by omega
      have hqmem : n + (p - n) % m < n + m + a := by omega
      have hpos : kfoldCopyPos k n m a ((p - n) / m) (n + (p - n) % m) = p := by
        simp only [kfoldCopyPos, hq1, hq2, ite_false, ite_true]
        have hdm := Nat.div_add_mod (p - n) m
        have hcomm : (p - n) / m * m = m * ((p - n) / m) := mul_comm _ _
        omega
      exact Or.inl ⟨⟨(p - n) / m, hdiv⟩, n + (p - n) % m, hqmem, hpos⟩
    · by_cases h3 : p < kfoldWorkBase k n m a
      · have hka : 0 < k * (n + a) := by omega
        have hw : 0 < n + a := by
          rcases Nat.eq_zero_or_pos (n + a) with h0 | h
          · simp [h0] at hka
          · exact h
        set off := p - (n + k * m) with hoff
        have hmod : off % (n + a) < n + a := Nat.mod_lt _ hw
        have hdiv : off / (n + a) < k := by
          rw [Nat.div_lt_iff_lt_mul hw]
          omega
        by_cases ht : off % (n + a) < n
        · have hqmem : off % (n + a) < n + m + a := by omega
          have hpos : kfoldCopyPos k n m a (off / (n + a)) (off % (n + a)) = p := by
            simp only [kfoldCopyPos, ht, ite_true]
            have hdm := Nat.div_add_mod off (n + a)
            have hcomm : off / (n + a) * (n + a) = (n + a) * (off / (n + a)) :=
              mul_comm _ _
            omega
          exact Or.inl ⟨⟨_, hdiv⟩, _, hqmem, hpos⟩
        · have hq1 : ¬ off % (n + a) + m < n := by omega
          have hq2 : ¬ off % (n + a) + m < n + m := by omega
          have hqmem : off % (n + a) + m < n + m + a := by omega
          have hpos : kfoldCopyPos k n m a (off / (n + a)) (off % (n + a) + m) = p := by
            simp only [kfoldCopyPos, hq1, hq2, ite_false]
            have hdm := Nat.div_add_mod off (n + a)
            have hcomm : off / (n + a) * (n + a) = (n + a) * (off / (n + a)) :=
              mul_comm _ _
            omega
          exact Or.inl ⟨⟨_, hdiv⟩, _, hqmem, hpos⟩
      · have hrlt : n + (p - kfoldWorkBase k n m a) < n + (k + 2) := by omega
        have hrneg : ¬ n + (p - kfoldWorkBase k n m a) < n := by omega
        have hpos : kfoldRestPos k n m a (n + (p - kfoldWorkBase k n m a)) = p := by
          simp only [kfoldRestPos, hrneg, ite_false]
          omega
        exact Or.inr ⟨_, hrlt, hpos⟩
/-- Counter input `i` is the output qubit of copy `i`. -/
private theorem kfoldCounterLayout_castSucc (k n m a : ℕ) (i : Fin k) :
    kfoldCounterLayout k n m a
        (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.castSucc i)) =
      kfoldCopyPos k n m a i.val 0 := by
  have h1 : (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.castSucc i)).val < k := by
    simpa only [Fin.val_castAdd, Fin.val_castSucc] using i.2
  unfold kfoldCounterLayout
  rw [ite_eq_left h1, Fin.val_castAdd, Fin.val_castSucc]
/-- The counter target is `kfoldTarget`. -/
private theorem kfoldCounterLayout_last (k n m a : ℕ) :
    kfoldCounterLayout k n m a (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)) =
      kfoldTarget k n m a := by
  have h1 : ¬ (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)).val < k := by
    simp only [Fin.val_castAdd, Fin.val_last]
    omega
  have h2 : (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)).val = k := by
    simp only [Fin.val_castAdd, Fin.val_last]
  unfold kfoldCounterLayout
  rw [ite_eq_right h1, ite_eq_left h2]
/-- Counter work cell `j` is `kfoldWorkBase + j`. -/
private theorem kfoldCounterLayout_natAdd (k n m a : ℕ)
    (j : Fin (QuantumGates.thresholdWork k)) :
    kfoldCounterLayout k n m a (Fin.natAdd (k + 1) j) = kfoldWorkBase k n m a + j.val := by
  have hv : (Fin.natAdd (k + 1) j).val = k + 1 + j.val := Fin.val_natAdd _ _
  have h1 : ¬ (Fin.natAdd (k + 1) j).val < k := by omega
  have h2 : ¬ (Fin.natAdd (k + 1) j).val = k := by omega
  unfold kfoldCounterLayout
  rw [ite_eq_right h1, ite_eq_right h2]
  omega

/-! ### Fan-out -/

/-- The basis-index map along which the fan-out pulls back (`applyCircuit_kfoldFanoutGates`). -/
private def kfoldFanoutIndex (k n m a : ℕ) (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    Fin (2 ^ (n + k * m + kfoldAncilla k n a)) :=
  ((List.range k).flatMap fun i => (List.range n).map fun q =>
      (q, kfoldCopyPos k n m a i q)).foldr
    (fun p t => QuantumGates.cnotIndex (n + k * m + kfoldAncilla k n a) p.1 p.2 t) u

/-- Bit `p` is unchanged by a CNOT fold with no target `p`. -/
private theorem qBit_foldr_cnotIndex_of_notMem {N : ℕ} {l : List (ℕ × ℕ)}
    {p : ℕ} (h : ∀ q ∈ l, q.2 ≠ p) (u : Fin (2 ^ N)) :
    qBit p (l.foldr (fun pr t => QuantumGates.cnotIndex N pr.1 pr.2 t) u).val =
      qBit p u.val := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hhd : hd.2 ≠ p := h hd List.mem_cons_self
      have htl : ∀ q ∈ tl, q.2 ≠ p :=
        fun q hq => h q (List.mem_cons_of_mem hd hq)
      have ih' : qBit p
          (tl.foldr (fun pr t => QuantumGates.cnotIndex N pr.1 pr.2 t) u).val =
          qBit p u.val := ih htl
      have hstep : ∀ v : Fin (2 ^ N),
          qBit p (QuantumGates.cnotIndex N hd.1 hd.2 v).val =
            qBit p v.val := by
        intro v
        unfold QuantumGates.cnotIndex
        by_cases hc : qBit hd.1 v.val = 1
        · simp only [hc, ↓reduceIte]
          exact QuantumGates.qBit_flipBit_of_ne (Ne.symm hhd) v
        · simp only [hc, ↓reduceIte]
      calc qBit p (QuantumGates.cnotIndex N hd.1 hd.2
              (tl.foldr (fun pr t => QuantumGates.cnotIndex N pr.1 pr.2 t) u)).val
          = qBit p
              (tl.foldr (fun pr t => QuantumGates.cnotIndex N pr.1 pr.2 t) u).val :=
            hstep _
        _ = qBit p u.val := ih'

/-- Bit `t` after a CNOT fold containing `(c, t)` adds control `c`,
    given `t < N`, `(l.map Prod.snd).Nodup`,
    and `q.1 ≠ q'.2` for all `q ∈ l` and `q' ∈ l`. -/
private theorem qBit_foldr_cnotIndex_mem {N : ℕ} {l : List (ℕ × ℕ)} {c t : ℕ}
    (hmem : (c, t) ∈ l) (htN : t < N)
    (hnodup : (l.map Prod.snd).Nodup)
    (hct : ∀ q ∈ l, ∀ q' ∈ l, q.1 ≠ q'.2) (u : Fin (2 ^ N)) :
    qBit t (l.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u).val =
      qBit t u.val + qBit c u.val := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      simp only [List.map_cons] at hnodup
      rw [List.nodup_cons] at hnodup
      obtain ⟨hnotmem, hnodup_tl⟩ := hnodup
      have hct_tl : ∀ q ∈ tl, ∀ q' ∈ tl, q.1 ≠ q'.2 := by
        intro q hq q' hq'
        exact hct q (List.mem_cons_of_mem hd hq) q' (List.mem_cons_of_mem hd hq')
      by_cases heq : hd = (c, t)
      · subst heq
        have ht_notmem : t ∉ tl.map Prod.snd := by
          simpa using hnotmem
        have htail_t : ∀ q ∈ tl, q.2 ≠ t := by
          intro q hq hqq
          apply ht_notmem
          exact List.mem_map.mpr ⟨q, hq, hqq⟩
        have htail_c : ∀ q ∈ tl, q.2 ≠ c := by
          intro q hq hqq
          have hcontra :=
            hct (c, t) List.mem_cons_self q (List.mem_cons_of_mem (c, t) hq)
          simp only at hcontra
          exact hcontra hqq.symm
        have Ht : qBit t
              (tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u).val =
            qBit t u.val := qBit_foldr_cnotIndex_of_notMem htail_t u
        have Hc : qBit c
              (tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u).val =
            qBit c u.val := qBit_foldr_cnotIndex_of_notMem htail_c u
        set v := tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u with hv
        have hgoal : qBit t (QuantumGates.cnotIndex N c t v).val =
            qBit t u.val + qBit c u.val := by
          unfold QuantumGates.cnotIndex
          by_cases hc : qBit c v.val = 1
          · simp only [hc, ↓reduceIte]
            rw [QuantumGates.qBit_flipBit_self htN v]
            have hc_u : qBit c u.val = 1 := by rw [← Hc, hc]
            rw [Ht, hc_u]
          · simp only [hc, ↓reduceIte]
            rw [Ht]
            have hc_u_ne : qBit c u.val ≠ 1 := by rw [← Hc]; exact hc
            have h01 : ∀ y : Fin 2, y ≠ 1 → y = 0 := by decide
            have hc0 : qBit c u.val = 0 := h01 _ hc_u_ne
            rw [hc0, add_zero]
        simpa [hv] using hgoal
      · have hmem_tl : (c, t) ∈ tl := by
          have h := List.mem_cons.mp hmem
          cases h with
          | inl heq' => exact absurd heq'.symm heq
          | inr hmem' => exact hmem'
        have ih' : qBit t
              (tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u).val =
            qBit t u.val + qBit c u.val := ih hmem_tl hnodup_tl hct_tl
        have ht_mem : t ∈ tl.map Prod.snd :=
          List.mem_map.mpr ⟨(c, t), hmem_tl, rfl⟩
        have hhd_ne : hd.2 ≠ t := by
          intro hcontra
          apply hnotmem
          simpa [hcontra.symm] using ht_mem
        have hstep_all : ∀ v : Fin (2 ^ N),
            qBit t (QuantumGates.cnotIndex N hd.1 hd.2 v).val =
              qBit t v.val := by
          intro v
          unfold QuantumGates.cnotIndex
          by_cases hc : qBit hd.1 v.val = 1
          · simp only [hc, ↓reduceIte]
            exact QuantumGates.qBit_flipBit_of_ne (Ne.symm hhd_ne) v
          · simp only [hc, ↓reduceIte]
        calc qBit t (QuantumGates.cnotIndex N hd.1 hd.2
                (tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u)).val
            = qBit t
                (tl.foldr (fun pr s => QuantumGates.cnotIndex N pr.1 pr.2 s) u).val :=
              hstep_all _
          _ = qBit t u.val + qBit c u.val := ih'

/-- The fan-out adds input bit `q` into input slot `q` of copy `i`. -/
private theorem qBit_kfoldFanoutIndex_slot {k n m a i q : ℕ} (hi : i < k) (hq : q < n)
    (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    qBit (kfoldCopyPos k n m a i q) (kfoldFanoutIndex k n m a u).val =
      qBit (kfoldCopyPos k n m a i q) u.val + qBit q u.val := by
  have hq' : q < n + m + a := by omega
  have hmem : (q, kfoldCopyPos k n m a i q) ∈
      (List.range k).flatMap (fun i => (List.range n).map fun q =>
        (q, kfoldCopyPos k n m a i q)) := by
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩⟩
  have htN : kfoldCopyPos k n m a i q < n + k * m + kfoldAncilla k n a := by
    have hmem' := kfoldCopyPos_mem hi hq'
    have hbase : kfoldWorkBase k n m a < n + k * m + kfoldAncilla k n a := by
      unfold kfoldWorkBase kfoldAncilla
      omega
    exact lt_trans hmem'.2 hbase
  have hchar : ∀ p ∈
      (List.range k).flatMap (fun i => (List.range n).map fun q =>
        (q, kfoldCopyPos k n m a i q)),
      p.1 < n ∧ n ≤ p.2 := by
    intro p hmem_p
    rw [List.mem_flatMap] at hmem_p
    obtain ⟨i0, hi0_mem, hinner⟩ := hmem_p
    have hi0 : i0 < k := List.mem_range.mp hi0_mem
    rw [List.mem_map] at hinner
    obtain ⟨q0, hq0_mem, heq⟩ := hinner
    have hq0 : q0 < n := List.mem_range.mp hq0_mem
    have hq0' : q0 < n + m + a := by omega
    have hslot := (kfoldCopyPos_mem hi0 hq0').1
    have h1 : p.1 = q0 := by rw [← heq]
    have h2 : p.2 = kfoldCopyPos k n m a i0 q0 := by rw [← heq]
    rw [h1, h2]
    exact ⟨hq0, hslot⟩
  have hct : ∀ q ∈
      (List.range k).flatMap (fun i => (List.range n).map fun q =>
        (q, kfoldCopyPos k n m a i q)),
      ∀ q' ∈
        (List.range k).flatMap (fun i => (List.range n).map fun q =>
          (q, kfoldCopyPos k n m a i q)),
      q.1 ≠ q'.2 := by
    intro q hq_mem q' hq'_mem
    have hq1 := (hchar q hq_mem).1
    have hq2 := (hchar q' hq'_mem).2
    omega
  have hnodup : ((((List.range k).flatMap fun i => (List.range n).map fun q =>
      (q, kfoldCopyPos k n m a i q))).map Prod.snd).Nodup := by
    rw [List.map_flatMap]
    have hinner : ∀ i : ℕ,
        (((List.range n).map fun q => (q, kfoldCopyPos k n m a i q)).map Prod.snd) =
        (List.range n).map (fun q => kfoldCopyPos k n m a i q) := by
      intro i
      rw [List.map_map]
      rfl
    simp only [hinner]
    rw [List.nodup_flatMap]
    constructor
    · intro i hi_mem
      have hi0 : i < k := List.mem_range.mp hi_mem
      apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy hxy
      have hx' : x < n := List.mem_range.mp hx
      have hy' : y < n := List.mem_range.mp hy
      have hx'' : x < n + m + a := by omega
      have hy'' : y < n + m + a := by omega
      by_contra hne
      exact (kfoldCopyPos_injOn hi0 x y hx'' hy'' hne) hxy
    · apply List.Nodup.pairwise_of_forall_ne List.nodup_range
      intro i1 hi1 i2 hi2 hne
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx2
      rw [List.mem_map] at hx hx2
      obtain ⟨q1, hq1_mem, hq1_eq⟩ := hx
      obtain ⟨q2, hq2_mem, hq2_eq⟩ := hx2
      have hi1' : i1 < k := List.mem_range.mp hi1
      have hi2' : i2 < k := List.mem_range.mp hi2
      have hq1 : q1 < n := List.mem_range.mp hq1_mem
      have hq2 : q2 < n := List.mem_range.mp hq2_mem
      have hq1' : q1 < n + m + a := by omega
      have hq2' : q2 < n + m + a := by omega
      have heq : kfoldCopyPos k n m a i1 q1 =
          kfoldCopyPos k n m a i2 q2 := by rw [hq1_eq, hq2_eq]
      exact kfoldCopyPos_ne hi1' hi2' hne hq1' hq2' heq
  unfold kfoldFanoutIndex
  exact qBit_foldr_cnotIndex_mem hmem htN hnodup hct u

/-- The fan-out keeps every bit outside the input slots. -/
private theorem qBit_kfoldFanoutIndex_of_ne {k n m a p : ℕ}
    (hp : ∀ i q, i < k → q < n → kfoldCopyPos k n m a i q ≠ p)
    (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    qBit p (kfoldFanoutIndex k n m a u).val = qBit p u.val := by
  have h : ∀ q ∈
      (List.range k).flatMap (fun i => (List.range n).map fun q =>
        (q, kfoldCopyPos k n m a i q)),
      q.2 ≠ p := by
    intro q hq
    rw [List.mem_flatMap] at hq
    obtain ⟨i0, hi0_mem, hinner⟩ := hq
    have hi0 : i0 < k := List.mem_range.mp hi0_mem
    rw [List.mem_map] at hinner
    obtain ⟨q0, hq0_mem, heq⟩ := hinner
    have hq0 : q0 < n := List.mem_range.mp hq0_mem
    have hslot : kfoldCopyPos k n m a i0 q0 ≠ p := hp i0 q0 hi0 hq0
    have h2 : q.2 = kfoldCopyPos k n m a i0 q0 := by rw [← heq]
    rw [h2]
    exact hslot
  unfold kfoldFanoutIndex
  exact qBit_foldr_cnotIndex_of_notMem h u

/-! ### Product structure -/

/-- After the fan-out, on a product witness, the state is the layout product of the input and
clean counter state and the initial verifier state of each copy. -/
private theorem applyCircuit_kfoldFanoutGates_blockProd {x : List Bool} {m a k : ℕ}
    (ψ : Fin k → Fin (2 ^ m) → ℂ)
    (u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a))) :
    applyCircuit (x.length + k * m + kfoldAncilla k x.length a) (kfoldFanoutGates k x.length m a)
        (tensorProd (tensorProd (basisState x) (blockProd ψ))
          (zeroState (kfoldAncilla k x.length a))) u =
      tensorProd (basisState x) (zeroState (k + 2))
          (QuantumGates.relabelView (x.length + (k + 2)) (kfoldRestPos k x.length m a) u) *
        ∏ i : Fin k, tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a)
          (QuantumGates.relabelView (x.length + m + a) (kfoldCopyPos k x.length m a i.val) u) := by
  rw [applyCircuit_kfoldFanoutGates]
  have hdef : kfoldFanoutIndex k x.length m a u =
      (((List.range k).flatMap fun i => (List.range x.length).map fun q =>
        (q, kfoldCopyPos k x.length m a i q)).foldr
        (fun p t => QuantumGates.cnotIndex (x.length + k * m + kfoldAncilla k x.length a) p.1 p.2 t)
        u) := rfl
  rw [← hdef]
  set w := kfoldFanoutIndex k x.length m a u with hw
  simp only [kfold_tensorProd_apply, blockProd, kfold_blockDigit_eq]
  have hwit : ∀ i : Fin k, ∀ r : ℕ, r < m → i.val * m + r < k * m := by
    intro i r hr
    have hik : i.val + 1 ≤ k := by have h := i.isLt; omega
    have hle : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m hik
    have e : (i.val + 1) * m = i.val * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have hlt : i.val * m + r < i.val * m + m := Nat.add_lt_add_left hr (i.val * m)
    omega
  have ca : QuantumGates.relabelView x.length (fun q => q) (QuantumGates.relabelView
      (x.length + k * m) (fun q => q) w) = QuantumGates.relabelView x.length (fun q => q) w :=
    kfold_relabelView_relabelView (fun q hq => by omega) w
  have cb : QuantumGates.relabelView (k * m) (fun q => x.length + q) (QuantumGates.relabelView
      (x.length + k * m) (fun q => q) w) = QuantumGates.relabelView (k * m)
      (fun q => x.length + q) w :=
    kfold_relabelView_relabelView (fun q hq => by omega) w
  have cc : ∀ i : Fin k, QuantumGates.relabelView m (fun r => i.val * m + r)
      (QuantumGates.relabelView (k * m) (fun q => x.length + q) w) =
      QuantumGates.relabelView m (fun r => x.length + (i.val * m + r)) w :=
    fun i => kfold_relabelView_relabelView (fun r hr => hwit i r hr) w
  have cd : QuantumGates.relabelView x.length (fun q => q) (QuantumGates.relabelView
      (x.length + (k + 2)) (kfoldRestPos k x.length m a) u) = QuantumGates.relabelView x.length
      (fun q => kfoldRestPos k x.length m a q) u :=
    kfold_relabelView_relabelView (fun q hq => by omega) u
  have ce : QuantumGates.relabelView (k + 2) (fun q => x.length + q) (QuantumGates.relabelView
      (x.length + (k + 2)) (kfoldRestPos k x.length m a) u) = QuantumGates.relabelView (k + 2)
      (fun q => kfoldRestPos k x.length m a (x.length + q)) u :=
    kfold_relabelView_relabelView (fun q hq => by omega) u
  have cf : ∀ i : Fin k, QuantumGates.relabelView (x.length + m) (fun q => q)
      (QuantumGates.relabelView (x.length + m + a) (kfoldCopyPos k x.length m a i.val) u) =
      QuantumGates.relabelView (x.length + m)
        (fun q => kfoldCopyPos k x.length m a i.val q) u :=
    fun i => kfold_relabelView_relabelView (fun q hq => by omega) u
  have cg : ∀ i : Fin k, QuantumGates.relabelView x.length (fun q => q) (QuantumGates.relabelView
      (x.length + m) (fun q => kfoldCopyPos k x.length m a i.val q) u) =
      QuantumGates.relabelView x.length (fun q => kfoldCopyPos k x.length m a i.val q) u :=
    fun i => kfold_relabelView_relabelView (fun q hq => by omega) u
  have ch : ∀ i : Fin k, QuantumGates.relabelView m (fun r => x.length + r)
      (QuantumGates.relabelView (x.length + m)
        (fun q => kfoldCopyPos k x.length m a i.val q) u) = QuantumGates.relabelView m
      (fun r => kfoldCopyPos k x.length m a i.val (x.length + r)) u :=
    fun i => kfold_relabelView_relabelView (fun r hr => by omega) u
  have ci : ∀ i : Fin k, QuantumGates.relabelView a (fun t => x.length + m + t)
      (QuantumGates.relabelView (x.length + m + a) (kfoldCopyPos k x.length m a i.val) u) =
      QuantumGates.relabelView a
        (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u :=
    fun i => kfold_relabelView_relabelView (fun t ht => by omega) u
  simp only [ca, cb, cc, cd, ce, cf, cg, ch, ci]
  have bslot : ∀ (i q : ℕ), i < k → q < x.length →
      kfoldCopyPos k x.length m a i q = x.length + k * m + i * (x.length + a) + q := by
    intro i q hi hq; unfold kfoldCopyPos
    rw [ite_eq_left hq]
  have bwit : ∀ (i r : ℕ), i < k → r < m →
      kfoldCopyPos k x.length m a i (x.length + r) = x.length + (i * m + r) := by
    intro i r hi hr; unfold kfoldCopyPos
    rw [ite_eq_right (by omega : ¬ x.length + r < x.length)]
    rw [ite_eq_left (by omega : x.length + r < x.length + m)]
    omega
  have banc : ∀ (i t : ℕ), i < k → t < a →
      kfoldCopyPos k x.length m a i (x.length + m + t) =
        x.length + k * m + i * (x.length + a) + (x.length + t) := by
    intro i t hi ht; unfold kfoldCopyPos
    rw [ite_eq_right (by omega : ¬ x.length + m + t < x.length)]
    rw [ite_eq_right (by omega : ¬ x.length + m + t < x.length + m)]
    omega
  have brest0 : ∀ r : ℕ, r < x.length → kfoldRestPos k x.length m a r = r := by
    intro r hr; unfold kfoldRestPos
    rw [ite_eq_left hr]
  have brest1 : ∀ c : ℕ, c < k + 2 →
      kfoldRestPos k x.length m a (x.length + c) = kfoldWorkBase k x.length m a + c := by
    intro c hc; unfold kfoldRestPos
    rw [ite_eq_right (by omega : ¬ x.length + c < x.length)]
    omega
  have hin_slot : ∀ q : ℕ, q < x.length → ∀ i' q', i' < k → q' < x.length →
      kfoldCopyPos k x.length m a i' q' ≠ q := by
    intro q hq i' q' hi' hq'
    have hmem := (kfoldCopyPos_mem hi' (by omega : q' < x.length + m + a)).1
    omega
  have hctr_slot : ∀ c : ℕ, c < k + 2 → ∀ i' q', i' < k → q' < x.length →
      kfoldCopyPos k x.length m a i' q' ≠ kfoldWorkBase k x.length m a + c := by
    intro c hc i' q' hi' hq'
    have hmem := (kfoldCopyPos_mem hi' (by omega : q' < x.length + m + a)).2
    omega
  have hwit_slot : ∀ i : Fin k, ∀ r : ℕ, r < m → ∀ i' q', i' < k → q' < x.length →
      kfoldCopyPos k x.length m a i' q' ≠ x.length + (i.val * m + r) := by
    intro i r hr i' q' hi' hq'
    have hslot := bslot i' q' hi' hq'
    have hlt : i.val * m + r < k * m := hwit i r hr
    omega
  have hanc_slot : ∀ (i t : ℕ), i < k → t < a → ∀ i' q', i' < k → q' < x.length →
      kfoldCopyPos k x.length m a i' q' ≠
        x.length + k * m + i * (x.length + a) + (x.length + t) := by
    intro i t hi ht i' q' hi' hq'
    have hslot := bslot i' q' hi' hq'
    intro hcon; rw [hslot] at hcon
    have hcon2 : i' * (x.length + a) + q' = i * (x.length + a) + (x.length + t) := by omega
    have hmod := congrArg (· % (x.length + a)) hcon2
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at hmod
    rw [Nat.mod_eq_of_lt (by omega : q' < x.length + a),
      Nat.mod_eq_of_lt (by omega : x.length + t < x.length + a)] at hmod
    omega
  have hsum : ∀ a b : Fin 2, a + b = 0 ↔ a = b := by decide
  have hW : kfoldWorkBase k x.length m a = x.length + k * m + k * (x.length + a) := rfl
  have hAnc : kfoldAncilla k x.length a = k * (x.length + a) + (k + 2) := rfl
  have eBin : QuantumGates.relabelView x.length (fun q => q) w =
      QuantumGates.relabelView x.length (fun q => q) u :=
    kfold_relabelView_ext fun q hq => qBit_kfoldFanoutIndex_of_ne (hin_slot q hq) u
  have ePsi : ∀ i : Fin k, QuantumGates.relabelView m (fun r => x.length + (i.val * m + r)) w =
      QuantumGates.relabelView m
        (fun r => kfoldCopyPos k x.length m a i.val (x.length + r)) u :=
    fun i => kfold_relabelView_ext fun r hr => by
      simp only [bwit i.val r i.isLt hr]
      exact qBit_kfoldFanoutIndex_of_ne (hwit_slot i r hr) u
  have eRest : QuantumGates.relabelView x.length (fun q => kfoldRestPos k x.length m a q) u =
      QuantumGates.relabelView x.length (fun q => q) u :=
    kfold_relabelView_ext fun q hq => by simp only [brest0 q hq]
  simp only [eBin, ePsi, eRest]
  have hB01 : ∀ t : Fin (2 ^ x.length), basisState x t = 0 ∨ basisState x t = 1 := by
    intro t
    have hBx : basisState x t = if t.val = qNumOf x then 1 else 0 := rfl
    by_cases h : t.val = qNumOf x
    · exact Or.inr (by rw [hBx, ite_eq_left h])
    · exact Or.inl (by rw [hBx, ite_eq_right h])
  rcases hB01 (QuantumGates.relabelView x.length (fun q => q) u) with hB0 | hB1
  · rw [hB0]; simp
  · rw [hB1]; simp only [one_mul]
    have hfac : ∀ a b c : ℂ, (a * b) * c = b * (a * c) := fun a b c => by ring
    simp only [hfac]
    rw [Finset.prod_mul_distrib]
    have hifmul : ∀ P Q : Prop, ∀ [Decidable P] [Decidable Q],
        (if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0) = if (P ∧ Q) then 1 else 0 := by
      intro P Q _ _
      by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]
    have push_phi : ∀ q : ℕ, q < kfoldAncilla k x.length a →
        qBit q (QuantumGates.relabelView (kfoldAncilla k x.length a)
          (fun q => x.length + k * m + q) w).val = qBit (x.length + k * m + q) w.val :=
      fun q hq => QuantumGates.qBit_relabelView (kfoldAncilla k x.length a)
        (fun q => x.length + k * m + q) w (hq := hq)
    have hPhiP : (∀ q, q < kfoldAncilla k x.length a →
        qBit q (QuantumGates.relabelView (kfoldAncilla k x.length a)
          (fun q => x.length + k * m + q) w).val = 0) ↔
        (∀ p, x.length + k * m ≤ p → p < x.length + k * m + kfoldAncilla k x.length a →
          qBit p w.val = 0) := by
      constructor
      · intro h p hp1 hp2
        have hq0 : p - (x.length + k * m) < kfoldAncilla k x.length a := by omega
        have h0 := h (p - (x.length + k * m)) hq0
        rw [push_phi (p - (x.length + k * m)) hq0] at h0
        have hsub : x.length + k * m + (p - (x.length + k * m)) = p := by omega
        rw [hsub] at h0
        exact h0
      · intro h q hq
        have h0 := h (x.length + k * m + q) (by omega) (by omega)
        rw [push_phi q hq]
        exact h0
    have push_ctr : ∀ c : ℕ, c < k + 2 →
        qBit c (QuantumGates.relabelView (k + 2)
          (fun q => kfoldRestPos k x.length m a (x.length + q)) u).val =
          qBit (kfoldWorkBase k x.length m a + c) u.val := by
      intro c hc
      have h1 : qBit c (QuantumGates.relabelView (k + 2)
          (fun q => kfoldRestPos k x.length m a (x.length + q)) u).val =
          qBit (kfoldRestPos k x.length m a (x.length + c)) u.val :=
        QuantumGates.qBit_relabelView (k + 2)
          (fun q => kfoldRestPos k x.length m a (x.length + q)) u (hq := hc)
      rw [brest1 c hc] at h1; exact h1
    have push_anc : ∀ (i : Fin k) (t : ℕ), t < a →
        qBit t (QuantumGates.relabelView a
          (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u).val =
          qBit (x.length + k * m + i.val * (x.length + a) + (x.length + t)) u.val := by
      intro i t ht
      have h1 : qBit t (QuantumGates.relabelView a
          (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u).val =
          qBit (kfoldCopyPos k x.length m a i.val (x.length + m + t)) u.val :=
        QuantumGates.qBit_relabelView a
          (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u (hq := ht)
      rw [banc i.val t i.isLt ht] at h1; exact h1
    have hiff : (∀ p, x.length + k * m ≤ p → p < x.length + k * m + kfoldAncilla k x.length a →
        qBit p w.val = 0) ↔
        ((∀ c, c < k + 2 → qBit c (QuantumGates.relabelView (k + 2)
          (fun q => kfoldRestPos k x.length m a (x.length + q)) u).val = 0) ∧
        ∀ i : Fin k, (QuantumGates.relabelView x.length
          (fun q => kfoldCopyPos k x.length m a i.val q) u =
          QuantumGates.relabelView x.length (fun q => q) u) ∧
        ∀ t, t < a → qBit t (QuantumGates.relabelView a
          (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u).val = 0) := by
      constructor
      · intro h
        constructor
        · intro c hc
          rw [push_ctr c hc]
          have h0 := h (kfoldWorkBase k x.length m a + c) (by omega) (by omega)
          have ho := qBit_kfoldFanoutIndex_of_ne (hctr_slot c hc) u
          exact ho.symm.trans h0
        · intro i
          constructor
          · apply kfold_relabelView_ext
            intro q hq
            simp only [bslot i.val q i.isLt hq]
            have hmem := (kfoldCopyPos_mem i.isLt (by omega : q < x.length + m + a)).2
            have hb := bslot i.val q i.isLt hq
            have h0 := h (x.length + k * m + i.val * (x.length + a) + q) (by omega)
              (by omega)
            have hs := qBit_kfoldFanoutIndex_slot i.isLt hq u
            rw [hb] at hs
            exact (hsum _ _).mp (by rw [← hs]; exact h0)
          · intro t ht
            rw [push_anc i t ht]
            have hmem := (kfoldCopyPos_mem i.isLt
              (by omega : x.length + m + t < x.length + m + a)).2
            have hb := banc i.val t i.isLt ht
            have h0 := h (x.length + k * m + i.val * (x.length + a) + (x.length + t)) (by omega)
              (by omega)
            have ho := qBit_kfoldFanoutIndex_of_ne (hanc_slot i.val t i.isLt ht) u
            exact ho.symm.trans h0
      · intro h p hp1 hp2
        obtain ⟨hQ, hR⟩ := h
        rcases kfold_cover hp2 with ⟨i, q', hq', hcp⟩ | ⟨r, hr, hrp⟩
        · by_cases h1 : q' < x.length
          · have hVe := (hR i).1
            have hbit : qBit q' (QuantumGates.relabelView x.length
                (fun q => kfoldCopyPos k x.length m a i.val q) u).val =
                qBit q' (QuantumGates.relabelView x.length (fun q => q) u).val := by rw [hVe]
            have p1 : qBit q' (QuantumGates.relabelView x.length
                (fun q => kfoldCopyPos k x.length m a i.val q) u).val =
                qBit (kfoldCopyPos k x.length m a i.val q') u.val :=
              QuantumGates.qBit_relabelView x.length
                (fun q => kfoldCopyPos k x.length m a i.val q) u (hq := h1)
            have p2 : qBit q' (QuantumGates.relabelView x.length (fun q => q) u).val =
                qBit q' u.val := QuantumGates.qBit_relabelView x.length (fun q => q) u (hq := h1)
            rw [p1, p2] at hbit
            rw [hcp] at hbit
            have hs := qBit_kfoldFanoutIndex_slot i.isLt h1 u
            rw [hcp] at hs
            rw [hs, hbit]; exact (hsum _ _).mpr rfl
          · by_cases h2 : q' < x.length + m
            · have hsub : q' - x.length < m := by omega
              have hbw := bwit i.val (q' - x.length) i.isLt hsub
              have heq : x.length + (q' - x.length) = q' := by omega
              rw [heq] at hbw
              rw [hbw] at hcp
              have hlt : i.val * m + (q' - x.length) < k * m := hwit i (q' - x.length) hsub
              omega
            · have ht : q' - (x.length + m) < a := by omega
              have heq : x.length + m + (q' - (x.length + m)) = q' := by omega
              have hb := banc i.val (q' - (x.length + m)) i.isLt ht
              rw [heq] at hb
              rw [hb] at hcp
              rw [← hcp]
              have ho := qBit_kfoldFanoutIndex_of_ne
                (hanc_slot i.val (q' - (x.length + m)) i.isLt ht) u
              rw [ho]
              have ha0 := (hR i).2 (q' - (x.length + m)) ht
              rw [push_anc i (q' - (x.length + m)) ht] at ha0
              exact ha0
        · by_cases h1 : r < x.length
          · rw [brest0 r h1] at hrp; omega
          · have hc : r - x.length < k + 2 := by omega
            have heq : x.length + (r - x.length) = r := by omega
            have hb := brest1 (r - x.length) hc
            rw [heq] at hb
            rw [hb] at hrp
            rw [← hrp]
            have ho := qBit_kfoldFanoutIndex_of_ne (hctr_slot (r - x.length) hc) u
            rw [ho]
            have hc0 := hQ (r - x.length) hc
            rw [push_ctr (r - x.length) hc] at hc0
            exact hc0
    have hZhi := kfold_zeroState_apply (s := QuantumGates.relabelView (kfoldAncilla k x.length a)
      (fun q => x.length + k * m + q) w)
    have hZc := kfold_zeroState_apply (s := QuantumGates.relabelView (k + 2)
      (fun q => kfoldRestPos k x.length m a (x.length + q)) u)
    have hS := fun i : Fin k => kfold_basisState_apply hB1 (s := QuantumGates.relabelView x.length
      (fun q => kfoldCopyPos k x.length m a i.val q) u)
    have hA := fun i : Fin k => kfold_zeroState_apply (s := QuantumGates.relabelView a
      (fun t => kfoldCopyPos k x.length m a i.val (x.length + m + t)) u)
    simp only [hZhi, hZc, hS, hA, hifmul]
    rw [Finset.prod_boole]; simp only [Finset.mem_univ, true_imp_iff]
    have hrear : ∀ a b c : ℂ, a * (b * c) = b * (a * c) := fun a b c => by ring
    rw [hrear]; simp only [hifmul]
    have hifful := hPhiP.trans hiff
    by_cases hP : (∀ q, q < kfoldAncilla k x.length a → qBit q (QuantumGates.relabelView
        (kfoldAncilla k x.length a) (fun q => x.length + k * m + q) w).val = 0)
    · rw [ite_eq_left hP, ite_eq_left (hifful.mp hP)]
    · rw [ite_eq_right hP, ite_eq_right (fun h => hP (hifful.mpr h))]

/-- Applying the copy-`t` gates to a layout product runs `gs` on copy `t` alone, leaving the
rest factor and the other copies unchanged, for well-formed gates (`hgs`) with `ht : t < k`. -/
private theorem kfold_oneCopy_update {n m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (n + m + a) g)
    (t : ℕ) (ht : t < k)
    (ρf : Fin (2 ^ (n + (k + 2))) → ℂ)
    (C : Fin k → Fin (2 ^ (n + m + a)) → ℂ)
    (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    applyCircuit (n + k * m + kfoldAncilla k n a)
        (gs.map (QuantumGates.relabelGate (kfoldCopyPos k n m a t)))
        (fun v => ρf (QuantumGates.relabelView (n + (k + 2))
          (kfoldRestPos k n m a) v) *
          ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) v)) u =
      ρf (QuantumGates.relabelView (n + (k + 2))
        (kfoldRestPos k n m a) u) *
        ∏ i : Fin k, (Function.update C ⟨t, ht⟩
          (applyCircuit (n + m + a) gs (C ⟨t, ht⟩))) i
          (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u) := by
  have hWB : kfoldWorkBase k n m a ≤
      n + k * m + kfoldAncilla k n a := by
    have h : n + k * m + kfoldAncilla k n a =
        kfoldWorkBase k n m a + (k + 2) := by
      unfold kfoldAncilla kfoldWorkBase
      ring
    rw [h]
    exact Nat.le_add_right _ _
  have hinj : ∀ q q', q < n + m + a → q' < n + m + a → q ≠ q' →
      kfoldCopyPos k n m a t q ≠
        kfoldCopyPos k n m a t q' :=
    kfoldCopyPos_injOn ht
  have hπ : ∀ q, q < n + m + a →
      kfoldCopyPos k n m a t q <
        n + k * m + kfoldAncilla k n a := by
    intro q hq
    exact Nat.lt_of_lt_of_le (kfoldCopyPos_mem ht hq |>.2) hWB
  rw [QuantumGates.applyCircuit_map_relabelGate hgs hinj hπ]
  have hdisjR : ∀ q q', q < n + m + a → q' < n + (k + 2) →
      kfoldCopyPos k n m a t q ≠ kfoldRestPos k n m a q' := by
    intro q q' hq hr
    exact kfoldCopyPos_ne_kfoldRestPos ht hq q'
  have hrest : ∀ s : Fin (2 ^ (n + m + a)),
      QuantumGates.relabelView (n + (k + 2))
        (kfoldRestPos k n m a)
        (QuantumGates.relabelInsert (n + m + a)
          (kfoldCopyPos k n m a t) s u) =
        QuantumGates.relabelView (n + (k + 2))
          (kfoldRestPos k n m a) u := by
    intro s
    exact QuantumGates.relabelView_relabelInsert_of_disjoint hdisjR s u
  have hown : ∀ s : Fin (2 ^ (n + m + a)),
      QuantumGates.relabelView (n + m + a)
        (kfoldCopyPos k n m a t)
        (QuantumGates.relabelInsert (n + m + a)
          (kfoldCopyPos k n m a t) s u) = s := by
    intro s
    exact QuantumGates.relabelView_relabelInsert hinj hπ s u
  have hother : ∀ (i : Fin k), i ≠ ⟨t, ht⟩ →
      ∀ s : Fin (2 ^ (n + m + a)),
        QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val)
          (QuantumGates.relabelInsert (n + m + a)
            (kfoldCopyPos k n m a t) s u) =
          QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u := by
    intro i hi s
    have hii' : t ≠ i.val := fun heq => hi (Fin.ext heq.symm)
    have hdisj : ∀ q q', q < n + m + a → q' < n + m + a →
        kfoldCopyPos k n m a t q ≠
          kfoldCopyPos k n m a i.val q' := by
      intro q q' hq hq'
      exact kfoldCopyPos_ne ht i.isLt hii' hq hq'
    exact QuantumGates.relabelView_relabelInsert_of_disjoint hdisj s u
  have hsplitS : ∀ s : Fin (2 ^ (n + m + a)),
      (∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
        (kfoldCopyPos k n m a i.val)
        (QuantumGates.relabelInsert (n + m + a)
          (kfoldCopyPos k n m a t) s u))) =
      C ⟨t, ht⟩ s * ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
        C i (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u) := by
    intro s
    have h1 := Fintype.prod_eq_mul_prod_compl (⟨t, ht⟩ : Fin k)
      (fun i : Fin k => C i (QuantumGates.relabelView (n + m + a)
        (kfoldCopyPos k n m a i.val)
        (QuantumGates.relabelInsert (n + m + a)
          (kfoldCopyPos k n m a t) s u)))
    have ha : C ⟨t, ht⟩ (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a (⟨t, ht⟩ : Fin k).val)
          (QuantumGates.relabelInsert (n + m + a)
            (kfoldCopyPos k n m a t) s u)) =
        C ⟨t, ht⟩ s := by
      have hv : QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a (⟨t, ht⟩ : Fin k).val)
          (QuantumGates.relabelInsert (n + m + a)
            (kfoldCopyPos k n m a t) s u) = s :=
        hown s
      exact congrArg (C ⟨t, ht⟩) hv
    have hc : (∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
        C i (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val)
          (QuantumGates.relabelInsert (n + m + a)
            (kfoldCopyPos k n m a t) s u))) =
        ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
          C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ ⟨t, ht⟩ := by
        intro heq
        have hmem : i ∈ ({⟨t, ht⟩} : Finset (Fin k)) :=
          Finset.mem_singleton.mpr heq
        have hnot : i ∉ ({⟨t, ht⟩} : Finset (Fin k)) :=
          Finset.mem_compl.mp hi
        exact hnot hmem
      have hv := hother i hne s
      exact congrArg (C i) hv
    rw [h1, ha, hc]
  have hfun : (fun s : Fin (2 ^ (n + m + a)) =>
      ρf (QuantumGates.relabelView (n + (k + 2))
        (kfoldRestPos k n m a)
        (QuantumGates.relabelInsert (n + m + a)
          (kfoldCopyPos k n m a t) s u)) *
        ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val)
          (QuantumGates.relabelInsert (n + m + a)
            (kfoldCopyPos k n m a t) s u))) =
      ((ρf (QuantumGates.relabelView (n + (k + 2))
        (kfoldRestPos k n m a) u) *
        ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
          C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u)) •
        C ⟨t, ht⟩) := by
    funext s
    rw [hrest s, hsplitS s]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  set K : ℂ := ρf (QuantumGates.relabelView (n + (k + 2))
      (kfoldRestPos k n m a) u) *
      ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
        C i (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u) with hK
  have hcirc := applyCircuit_eq_circuitMatrix_mulVec (N := n + m + a)
    (gs := gs) hgs (K • C ⟨t, ht⟩)
  have hsmul := Matrix.mulVec_smul
    (circuitMatrix (n + m + a) gs) K (C ⟨t, ht⟩)
  have hcirc2 := applyCircuit_eq_circuitMatrix_mulVec (N := n + m + a)
    (gs := gs) hgs (C ⟨t, ht⟩)
  have hlin : applyCircuit (n + m + a) gs (K • C ⟨t, ht⟩) =
      K • applyCircuit (n + m + a) gs (C ⟨t, ht⟩) := by
    rw [hcirc, hsmul, ← hcirc2]
  rw [hlin]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsplitU : (∏ i : Fin k,
      (Function.update C ⟨t, ht⟩
        (applyCircuit (n + m + a) gs (C ⟨t, ht⟩))) i
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u)) =
      applyCircuit (n + m + a) gs (C ⟨t, ht⟩)
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a t) u) *
        ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
          C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u) := by
    have h1 := Fintype.prod_eq_mul_prod_compl (⟨t, ht⟩ : Fin k)
      (fun i : Fin k => (Function.update C ⟨t, ht⟩
        (applyCircuit (n + m + a) gs (C ⟨t, ht⟩))) i
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u))
    have ha : (Function.update C ⟨t, ht⟩
        (applyCircuit (n + m + a) gs (C ⟨t, ht⟩)))
        ⟨t, ht⟩
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a (⟨t, ht⟩ : Fin k).val) u) =
        applyCircuit (n + m + a) gs (C ⟨t, ht⟩)
          (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a t) u) := by
      rw [Function.update_self]
    have hc : (∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
        (Function.update C ⟨t, ht⟩
          (applyCircuit (n + m + a) gs (C ⟨t, ht⟩))) i
          (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u)) =
        ∏ i ∈ ({⟨t, ht⟩}ᶜ : Finset (Fin k)),
          C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) u) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ ⟨t, ht⟩ := by
        intro heq
        have hmem : i ∈ ({⟨t, ht⟩} : Finset (Fin k)) :=
          Finset.mem_singleton.mpr heq
        have hnot : i ∉ ({⟨t, ht⟩} : Finset (Fin k)) :=
          Finset.mem_compl.mp hi
        exact hnot hmem
      rw [Function.update_of_ne hne]
    rw [h1, ha, hc]
  rw [hsplitU, hK]
  ring

/-- On a layout product, the copies run the verifier on every copy factor, for gates well-formed
on `n + m + a` wires (`hgs`). -/
private theorem applyCircuit_kfoldCopyGates_layout {n m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (n + m + a) g) (ρf : Fin (2 ^ (n + (k + 2))) → ℂ)
    (C : Fin k → Fin (2 ^ (n + m + a)) → ℂ) (u : Fin (2 ^ (n + k * m + kfoldAncilla k n a))) :
    applyCircuit (n + k * m + kfoldAncilla k n a) (kfoldCopyGates k n m a gs)
        (fun v => ρf (QuantumGates.relabelView (n + (k + 2)) (kfoldRestPos k n m a) v) *
          ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a) (kfoldCopyPos k n m a i.val) v))
        u =
      ρf (QuantumGates.relabelView (n + (k + 2)) (kfoldRestPos k n m a) u) *
        ∏ i : Fin k, applyCircuit (n + m + a) gs (C i)
          (QuantumGates.relabelView (n + m + a) (kfoldCopyPos k n m a i.val) u) := by
  have key : ∀ (t : ℕ), t ≤ k →
      ∀ v : Fin (2 ^ (n + k * m + kfoldAncilla k n a)),
        applyCircuit (n + k * m + kfoldAncilla k n a)
          ((List.range t).flatMap fun i =>
            gs.map (QuantumGates.relabelGate
              (kfoldCopyPos k n m a i)))
          (fun w => ρf (QuantumGates.relabelView (n + (k + 2))
            (kfoldRestPos k n m a) w) *
            ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
              (kfoldCopyPos k n m a i.val) w)) v =
        ρf (QuantumGates.relabelView (n + (k + 2))
          (kfoldRestPos k n m a) v) *
          ∏ i : Fin k, (if i.val < t then
            applyCircuit (n + m + a) gs (C i) else C i)
            (QuantumGates.relabelView (n + m + a)
              (kfoldCopyPos k n m a i.val) v) := by
    intro t
    induction t with
    | zero =>
      intro ht v
      have hpre : (List.range 0).flatMap (fun i =>
          gs.map (QuantumGates.relabelGate
            (kfoldCopyPos k n m a i))) = [] := rfl
      have hif : ∀ i : Fin k,
          (if i.val < 0 then
            applyCircuit (n + m + a) gs (C i) else C i) =
          C i := by
        intro i
        exact ite_eq_right (Nat.not_lt_zero _)
      have hprod : (∏ i : Fin k,
          (if i.val < 0 then
            applyCircuit (n + m + a) gs (C i) else C i)
            (QuantumGates.relabelView (n + m + a)
              (kfoldCopyPos k n m a i.val) v)) =
          ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
            (kfoldCopyPos k n m a i.val) v) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hif i]
      rw [hpre, hprod]
      rfl
    | succ t ih =>
      intro ht v
      have htt : t < k := Nat.lt_of_succ_le ht
      have ht' : t ≤ k := Nat.le_of_succ_le ht
      have hflat : ((List.range t.succ).flatMap fun i =>
          gs.map (QuantumGates.relabelGate
            (kfoldCopyPos k n m a i))) =
          ((List.range t).flatMap fun i =>
            gs.map (QuantumGates.relabelGate
              (kfoldCopyPos k n m a i))) ++
          gs.map (QuantumGates.relabelGate
            (kfoldCopyPos k n m a t)) := by
        rw [List.range_succ, List.flatMap_append,
          List.flatMap_singleton]
      have hfun : applyCircuit (n + k * m + kfoldAncilla k n a)
          ((List.range t).flatMap fun i =>
            gs.map (QuantumGates.relabelGate
              (kfoldCopyPos k n m a i)))
          (fun w => ρf (QuantumGates.relabelView (n + (k + 2))
            (kfoldRestPos k n m a) w) *
            ∏ i : Fin k, C i (QuantumGates.relabelView (n + m + a)
              (kfoldCopyPos k n m a i.val) w)) =
          (fun w => ρf (QuantumGates.relabelView (n + (k + 2))
            (kfoldRestPos k n m a) w) *
            ∏ i : Fin k, (if i.val < t then
              applyCircuit (n + m + a) gs (C i) else C i)
              (QuantumGates.relabelView (n + m + a)
                (kfoldCopyPos k n m a i.val) w)) := by
        funext w
        exact ih ht' w
      rw [hflat, applyCircuit_append, hfun]
      have hone := kfold_oneCopy_update hgs t htt ρf
        (fun j => if j.val < t then
          applyCircuit (n + m + a) gs (C j) else C j) v
      rw [hone]
      have hUpdEq : Function.update
          (fun j => if j.val < t then
            applyCircuit (n + m + a) gs (C j) else C j)
          ⟨t, htt⟩
          (applyCircuit (n + m + a) gs
            ((fun j => if j.val < t then
              applyCircuit (n + m + a) gs (C j) else C j)
              ⟨t, htt⟩)) =
          (fun j => if j.val < t.succ then
            applyCircuit (n + m + a) gs (C j) else C j) := by
        funext j
        by_cases hj : j = ⟨t, htt⟩
        · subst hj
          rw [Function.update_self]
          have hCt : (fun k => if k.val < t then
              applyCircuit (n + m + a) gs (C k) else C k)
              ⟨t, htt⟩ = C ⟨t, htt⟩ :=
            ite_eq_right (Nat.lt_irrefl _)
          have hCtS : (if (⟨t, htt⟩ : Fin k).val < t.succ then
              applyCircuit (n + m + a) gs (C ⟨t, htt⟩) else
              C ⟨t, htt⟩) =
              applyCircuit (n + m + a) gs (C ⟨t, htt⟩) :=
            ite_eq_left (Nat.lt_succ_self _)
          rw [hCt]
          exact hCtS.symm
        · rw [Function.update_of_ne hj]
          have hvalNe : j.val ≠ t := fun heq => hj (Fin.ext heq)
          by_cases hlt : j.val < t
          · have hltS : j.val < t.succ := by omega
            have h1 : (if j.val < t then
                applyCircuit (n + m + a) gs (C j) else C j) =
                applyCircuit (n + m + a) gs (C j) :=
              ite_eq_left hlt
            have h2 : (if j.val < t.succ then
                applyCircuit (n + m + a) gs (C j) else C j) =
                applyCircuit (n + m + a) gs (C j) :=
              ite_eq_left hltS
            rw [h1, h2]
          · have hltS : ¬ j.val < t.succ := by omega
            have h1 : (if j.val < t then
                applyCircuit (n + m + a) gs (C j) else C j) =
                C j :=
              ite_eq_right hlt
            have h2 : (if j.val < t.succ then
                applyCircuit (n + m + a) gs (C j) else C j) =
                C j :=
              ite_eq_right hltS
            rw [h1, h2]
      rw [hUpdEq]
  have hfinal := key k (le_refl k) u
  have hCk : ∀ i : Fin k,
      (if i.val < k then
        applyCircuit (n + m + a) gs (C i) else C i) =
      applyCircuit (n + m + a) gs (C i) := by
    intro i
    exact ite_eq_left i.isLt
  have hprodK : (∏ i : Fin k,
      (if i.val < k then
        applyCircuit (n + m + a) gs (C i) else C i)
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u)) =
      ∏ i : Fin k, applyCircuit (n + m + a) gs (C i)
        (QuantumGates.relabelView (n + m + a)
          (kfoldCopyPos k n m a i.val) u) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hCk i]
  rw [hprodK] at hfinal
  unfold kfoldCopyGates at *
  exact hfinal

/-- **Product structure before the counter.** On a product witness, fan-out and the copies give
the state whose amplitude factors into the input-and-clean-counter state on the bits outside the
copies and, for each copy, the verifier's output state on that copy's bits.
This holds for well-formed gates: every gate of `gs` is well-formed on `x.length + m + a` wires
(`hgs`), since an out-of-range gate can break the factorization. -/
theorem applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_blockProd
    {x : List Bool} {m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g)
    (ψ : Fin k → Fin (2 ^ m) → ℂ) (u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a))) :
    applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
        (tensorProd (tensorProd (basisState x) (blockProd ψ))
          (zeroState (kfoldAncilla k x.length a))) u =
      tensorProd (basisState x) (zeroState (k + 2))
          (QuantumGates.relabelView (x.length + (k + 2)) (kfoldRestPos k x.length m a) u) *
        ∏ i : Fin k, applyCircuit (x.length + m + a) gs
          (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a))
          (QuantumGates.relabelView (x.length + m + a)
            (kfoldCopyPos k x.length m a i.val) u) := by
  rw [applyCircuit_append]
  have hfan : applyCircuit
      (x.length + k * m + kfoldAncilla k x.length a)
      (kfoldFanoutGates k x.length m a)
      (tensorProd (tensorProd (basisState x) (blockProd ψ))
        (zeroState (kfoldAncilla k x.length a))) =
      (fun v => tensorProd (basisState x) (zeroState (k + 2))
        (QuantumGates.relabelView (x.length + (k + 2))
          (kfoldRestPos k x.length m a) v) *
        ∏ i : Fin k, tensorProd (tensorProd (basisState x) (ψ i))
          (zeroState a)
          (QuantumGates.relabelView (x.length + m + a)
            (kfoldCopyPos k x.length m a i.val) v)) := by
    funext v
    exact applyCircuit_kfoldFanoutGates_blockProd ψ v
  rw [hfan]
  exact applyCircuit_kfoldCopyGates_layout hgs _ _ u

/-! ### The threshold identity -/

/-- The copy outputs of a basis index. -/
private def kfoldOutBits (k n m a : ℕ) {N : ℕ} (s : Fin (2 ^ N)) : Fin k → Bool :=
  fun i => decide (qBit (kfoldCopyPos k n m a i.val 0) s.val = 1)

/-- The pre-counter state as a matrix on the witness register. -/
private noncomputable def kfoldPreMatrix (x : List Bool) (m a k : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a))) (Fin (2 ^ (k * m))) ℂ :=
  circuitMatrix (x.length + k * m + kfoldAncilla k x.length a)
      (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs) *
    witnessEmbedding x (k * m) (kfoldAncilla k x.length a)

/-- `kfoldPreMatrix` maps a witness to the pre-counter state, assuming `gs` well-formed
and `0 < x.length + m + a`. -/
private theorem kfoldPreMatrix_mulVec {x : List Bool} {m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (Ψ : Fin (2 ^ (k * m)) → ℂ) :
    kfoldPreMatrix x m a k gs *ᵥ Ψ =
      applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ) (zeroState (kfoldAncilla k x.length a))) := by
  have hpre : ∀ g ∈ kfoldFanoutGates k x.length m a ++
      kfoldCopyGates k x.length m a gs,
      QGateWellFormed (x.length + k * m + kfoldAncilla k x.length a) g := by
    intro g hg
    have hfull := kfoldGates_wellFormed (k := k) (T := 0) hgs hN
    have hdef : kfoldGates k 0 x.length m a gs =
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs) ++
        (QuantumGates.thresholdCounterGates k 0
            (kfoldCounterLayout k x.length m a) ++
          [outputSwap (kfoldTarget k x.length m a)]) := by
      unfold kfoldGates
      rw [List.append_assoc]
    have hmem : g ∈ kfoldGates k 0 x.length m a gs := by
      rw [hdef]
      exact List.mem_append_left _ hg
    exact hfull g hmem
  unfold kfoldPreMatrix
  rw [← Matrix.mulVec_mulVec]
  rw [witnessEmbedding_mulVec]
  exact (applyCircuit_eq_circuitMatrix_mulVec hpre _).symm

/-- Before the counter, the counter work cells and target are clear, for `gs` well-formed
and `0 < x.length + m + a`: the amplitude at `s` is `0` whenever the bit at
`kfoldWorkBase k x.length m a + j` is set, for any `j < k + 2`. -/
private theorem applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_eq_zero
    {x : List Bool} {m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (Ψ : Fin (2 ^ (k * m)) → ℂ) {j : ℕ} (hj : j < k + 2)
    (s : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)))
    (hs : qBit (kfoldWorkBase k x.length m a + j) s.val = 1) :
    applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ) (zeroState (kfoldAncilla k x.length a))) s =
      0 := by
  have hpre : ∀ g ∈ kfoldFanoutGates k x.length m a ++
      kfoldCopyGates k x.length m a gs,
      QGateWellFormed (x.length + k * m + kfoldAncilla k x.length a) g := by
    intro g hg
    have hfull := kfoldGates_wellFormed (k := k) (T := 0) hgs hN
    have hdef : kfoldGates k 0 x.length m a gs =
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs) ++
        (QuantumGates.thresholdCounterGates k 0
            (kfoldCounterLayout k x.length m a) ++
          [outputSwap (kfoldTarget k x.length m a)]) := by
      unfold kfoldGates
      rw [List.append_assoc]
    have hmem : g ∈ kfoldGates k 0 x.length m a gs := by
      rw [hdef]
      exact List.mem_append_left _ hg
    exact hfull g hmem
  have hpos : ∀ g ∈ kfoldFanoutGates k x.length m a ++
      kfoldCopyGates k x.length m a gs,
      g.1 < kfoldWorkBase k x.length m a ∧
        g.2.1 < kfoldWorkBase k x.length m a := by
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · unfold kfoldFanoutGates at hg
      rw [List.mem_flatMap] at hg
      obtain ⟨i, himem, hg⟩ := hg
      rw [List.mem_range] at himem
      rw [List.mem_map] at hg
      obtain ⟨q, hqmem, rfl⟩ := hg
      rw [List.mem_range] at hqmem
      have hqW : q < kfoldWorkBase k x.length m a := by
        unfold kfoldWorkBase
        omega
      have hcpW : kfoldCopyPos k x.length m a i q <
          kfoldWorkBase k x.length m a :=
        (kfoldCopyPos_mem himem (by omega : q < x.length + m + a)).2
      unfold QuantumGates.controlledGate
      split
      · exact ⟨hqW, hcpW⟩
      · exact ⟨hcpW, hqW⟩
    · unfold kfoldCopyGates at hg
      rw [List.mem_flatMap] at hg
      obtain ⟨i, himem, hg⟩ := hg
      rw [List.mem_range] at himem
      rw [List.mem_map] at hg
      obtain ⟨g0, hg0mem, rfl⟩ := hg
      have hwf := hgs g0 hg0mem
      have hq1 : g0.1 < x.length + m + a := lt_trans hwf.1 hwf.2.1
      have hq2 : g0.2.1 < x.length + m + a := hwf.2.1
      have hb1 : kfoldCopyPos k x.length m a i g0.1 <
          kfoldWorkBase k x.length m a :=
        (kfoldCopyPos_mem himem hq1).2
      have hb2 : kfoldCopyPos k x.length m a i g0.2.1 <
          kfoldWorkBase k x.length m a :=
        (kfoldCopyPos_mem himem hq2).2
      unfold QuantumGates.relabelGate
      split
      · exact ⟨hb1, hb2⟩
      · exact ⟨hb2, hb1⟩
  have hgate : ∀ g ∈ kfoldFanoutGates k x.length m a ++
      kfoldCopyGates k x.length m a gs,
      QGateWellFormed (x.length + k * m + kfoldAncilla k x.length a) g ∧
        kfoldWorkBase k x.length m a + j ≠ g.1 ∧
        kfoldWorkBase k x.length m a + j ≠ g.2.1 := by
    intro g hg
    refine ⟨hpre g hg, ?_, ?_⟩
    · have h1 := (hpos g hg).1
      omega
    · have h2 := (hpos g hg).2
      omega
  have hψ : ∀ t : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      qBit (kfoldWorkBase k x.length m a + j) t.val ≠ 0 →
      tensorProd (tensorProd (basisState x) Ψ)
        (zeroState (kfoldAncilla k x.length a)) t = 0 := by
    intro t ht
    have hdiv : t.val / 2 ^ (x.length + k * m) ≠ 0 := by
      intro hcon
      apply ht
      have hsplit : kfoldWorkBase k x.length m a + j =
          (x.length + k * m) + (k * (x.length + a) + j) := by
        unfold kfoldWorkBase
        omega
      have hjAnc : k * (x.length + a) + j < kfoldAncilla k x.length a := by
        have hj0 : j < k + 2 := hj
        unfold kfoldAncilla
        omega
      have hpow : (2 : ℕ) ^ ((x.length + k * m) + (k * (x.length + a) + j)) =
          2 ^ (x.length + k * m) * 2 ^ (k * (x.length + a) + j) :=
        pow_add _ _ _
      have hzero : t.val / 2 ^ (kfoldWorkBase k x.length m a + j) = 0 := by
        rw [hsplit, hpow, ← Nat.div_div_eq_div_mul, hcon]
        exact Nat.zero_div _
      have hmod : (t.val / 2 ^ (kfoldWorkBase k x.length m a + j)) % 2 = 0 := by
        rw [hzero]
      unfold qBit
      simp [hmod]
    have hbound : t.val / 2 ^ (x.length + k * m) <
        2 ^ kfoldAncilla k x.length a := by
      have h : t.val <
          2 ^ kfoldAncilla k x.length a * 2 ^ (x.length + k * m) := by
        calc t.val < 2 ^ ((x.length + k * m) + kfoldAncilla k x.length a) :=
              t.isLt
          _ = 2 ^ (x.length + k * m) * 2 ^ kfoldAncilla k x.length a := by
            rw [pow_add]
          _ = 2 ^ kfoldAncilla k x.length a * 2 ^ (x.length + k * m) := by
            rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h
    have hexpand : tensorProd (tensorProd (basisState x) Ψ)
        (zeroState (kfoldAncilla k x.length a)) t =
        (tensorProd (basisState x) Ψ)
          ⟨t.val % 2 ^ (x.length + k * m), Nat.mod_lt _ (by positivity)⟩ *
        (zeroState (kfoldAncilla k x.length a))
          ⟨t.val / 2 ^ (x.length + k * m), hbound⟩ := rfl
    have hfac : (zeroState (kfoldAncilla k x.length a))
        ⟨t.val / 2 ^ (x.length + k * m), hbound⟩ = 0 := by
      change (if t.val / 2 ^ (x.length + k * m) = 0 then (1 : ℂ) else 0) = 0
      simp [hdiv]
    rw [hexpand, hfac, mul_zero]
  have hne : qBit (kfoldWorkBase k x.length m a + j) s.val ≠ 0 := by
    rw [hs]
    decide
  exact QuantumGates.applyCircuit_eq_zero_of_qBit_ne hgate 0 hψ s hne

/-- One copy restricted to output `c`: the sesquilinear form of `Q_x` (`c = true`) or of
`1 - Q_x` (`c = false`), for `gs` well-formed. -/
private theorem kfold_copy_pattern_sum {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (c : Bool)
    (φ ψ : Fin (2 ^ m) → ℂ) :
    ∑ t : Fin (2 ^ (x.length + m + a)),
        star (applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x) φ) (zeroState a)) t) *
          ((if decide (qBit 0 t.val = 1) = c then (1 : ℂ) else 0) *
            applyCircuit (x.length + m + a) gs
              (tensorProd (tensorProd (basisState x) ψ) (zeroState a)) t) =
      star φ ⬝ᵥ ((if c then acceptOp x m a gs else 1 - acceptOp x m a gs) *ᵥ ψ) := by
  cases c with
  | true =>
    simp only [ite_true]
    rw [star_dotProduct_acceptOp_mulVec hgs]
    simp only [dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro t _
    unfold acceptProjector
    rw [Matrix.mulVec_diagonal]
    by_cases h : qBit 0 t.val = 1 <;> simp [h]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [star_dotProduct_one_sub_acceptOp_mulVec hgs]
    simp only [dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply]
    unfold acceptProjector
    rw [Matrix.mulVec_diagonal]
    by_cases h : qBit 0 t.val = 1 <;> simp [h]

/-- On product witnesses, the pattern-restricted inner product of two pre-counter states is the
product over the copies of the output-restricted inner products. Requires `gs` well-formed and
`0 < x.length + m + a`, the latter identifying each copy's output bit with bit `0` of its view. -/
private theorem kfold_pattern_sum_blockProd {x : List Bool} {m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (b : Fin k → Bool) (φ ψ : Fin k → Fin (2 ^ m) → ℂ) :
    ∑ s : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
        star (applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
            (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
            (tensorProd (tensorProd (basisState x) (blockProd φ))
              (zeroState (kfoldAncilla k x.length a))) s) *
          ((if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
            applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
              (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
              (tensorProd (tensorProd (basisState x) (blockProd ψ))
                (zeroState (kfoldAncilla k x.length a))) s) =
      ∏ i : Fin k, ∑ t : Fin (2 ^ (x.length + m + a)),
        star (applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x) (φ i)) (zeroState a)) t) *
          ((if decide (qBit 0 t.val = 1) = b i then (1 : ℂ) else 0) *
            applyCircuit (x.length + m + a) gs
              (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a)) t) := by
  have hq0 : 0 < x.length + m + a := hN
  have hN' : x.length + k * m + kfoldAncilla k x.length a
      = k * (x.length + m + a) + (x.length + (k + 2)) := by
    simp only [kfoldAncilla]
    ring
  have hbij : Function.Bijective
      (fun u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)) =>
        ((fun i : Fin k => QuantumGates.relabelView (x.length + m + a)
            (kfoldCopyPos k x.length m a i.val) u),
          QuantumGates.relabelView (x.length + (k + 2))
            (kfoldRestPos k x.length m a) u)) :=
    QuantumGates.bijective_relabelView_family (n := x.length + m + a)
      (R := x.length + (k + 2))
      (N := x.length + k * m + kfoldAncilla k x.length a)
      (fun (i : Fin k) (q : ℕ) => kfoldCopyPos k x.length m a i.val q)
      (kfoldRestPos k x.length m a)
      (fun p hp => kfold_cover hp) hN'
  simp only [applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_blockProd (hgs := hgs)]
  have hind : ∀ s : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      (if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0)
      = ∏ i, (if decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i
          then (1 : ℂ) else 0) := by
    intro s
    have hper : ∀ i : Fin k, (kfoldOutBits k x.length m a s i = b i)
        ↔ (decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i) := by
      intro i
      simp only [kfoldOutBits]
      have hrw := QuantumGates.qBit_relabelView (x.length + m + a)
        (kfoldCopyPos k x.length m a i.val) s hq0
      rw [← hrw]
    have hP : (kfoldOutBits k x.length m a s = b)
        ↔ ∀ i, decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i := by
      rw [funext_iff]
      exact forall_congr' hper
    by_cases h : kfoldOutBits k x.length m a s = b
    · have hQ : ∀ i, decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i :=
        fun i => (hP.mp h) i
      simp only [h, hQ, ite_true, Finset.prod_const_one]
    · have hQ : ∃ i, ¬ decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i :=
        not_forall.mp (fun hall => h (hP.mpr hall))
      obtain ⟨i, hi⟩ := hQ
      have h0 : (if decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a i.val) s).val = 1) = b i
          then (1 : ℂ) else 0) = 0 := by simp only [hi, ite_false]
      have hR : (∏ j, (if decide (qBit 0 (QuantumGates.relabelView (x.length + m + a)
          (kfoldCopyPos k x.length m a j.val) s).val = 1) = b j
          then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp only [h, ite_false, hR]
  refine (Fintype.sum_bijective _ hbij _
    (fun tr : (Fin k → Fin (2 ^ (x.length + m + a))) ×
      Fin (2 ^ (x.length + (k + 2))) =>
      (star (tensorProd (basisState x) (zeroState (k + 2)) tr.2)
        * tensorProd (basisState x) (zeroState (k + 2)) tr.2)
      * ∏ i, (star (applyCircuit (x.length + m + a) gs
          (tensorProd (tensorProd (basisState x) (φ i)) (zeroState a)) (tr.1 i))
        * ((if decide (qBit 0 (tr.1 i).val = 1) = b i then (1 : ℂ) else 0)
          * applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a))
            (tr.1 i)))) ?_).trans ?_
  · intro s
    dsimp only
    simp only [hind s, star_mul', star_prod, Finset.prod_mul_distrib]
    ring
  · simp only [Fintype.sum_prod_type]
    have hfactor : ∀ t : Fin k → Fin (2 ^ (x.length + m + a)),
        (∑ r, (star (tensorProd (basisState x) (zeroState (k + 2)) r)
          * tensorProd (basisState x) (zeroState (k + 2)) r)
          * ∏ i, (star (applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x) (φ i)) (zeroState a)) (t i))
          * ((if decide (qBit 0 (t i).val = 1) = b i then (1 : ℂ) else 0)
            * applyCircuit (x.length + m + a) gs
              (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a))
              (t i))))
        = (∑ r, star (tensorProd (basisState x) (zeroState (k + 2)) r)
          * tensorProd (basisState x) (zeroState (k + 2)) r)
          * ∏ i, (star (applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x) (φ i)) (zeroState a)) (t i))
          * ((if decide (qBit 0 (t i).val = 1) = b i then (1 : ℂ) else 0)
            * applyCircuit (x.length + m + a) gs
              (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a))
              (t i))) :=
      fun t => (Finset.sum_mul _ _ _).symm
    simp only [hfactor]
    have hrest : (star (tensorProd (basisState x) (zeroState (k + 2))))
        ⬝ᵥ (tensorProd (basisState x) (zeroState (k + 2))) = 1 :=
      kfold_star_dotProduct_rest x (k + 2)
    simp only [dotProduct, Pi.star_apply] at hrest
    simp only [hrest, one_mul]
    exact (Fintype.prod_sum (fun i t => star (applyCircuit (x.length + m + a) gs
      (tensorProd (tensorProd (basisState x) (φ i)) (zeroState a)) t)
      * ((if decide (qBit 0 t.val = 1) = b i then (1 : ℂ) else 0)
        * applyCircuit (x.length + m + a) gs
          (tensorProd (tensorProd (basisState x) (ψ i)) (zeroState a)) t))).symm

/-- **Pattern operators.** Compressed by the pre-counter matrix, the projector onto the basis
states whose copy outputs read `b` is the threshold block operator of `b`, for well-formed
gates on a nonzero verifier register. -/
private theorem kfoldPreMatrix_pattern {x : List Bool} {m a k : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (b : Fin k → Bool) :
    (kfoldPreMatrix x m a k gs)ᴴ *
        Matrix.diagonal (fun s => if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
        kfoldPreMatrix x m a k gs =
      thresholdBlockOp (acceptOp x m a gs) b := by
  ext s t
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_assoc]
  have hcolS' : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      kfoldPreMatrix x m a k gs u s =
        (kfoldPreMatrix x m a k gs *ᵥ blockProd (fun i =>
          Pi.single (blockDigit k m i s) 1)) u := by
    intro u
    have hMs : (kfoldPreMatrix x m a k gs *ᵥ Pi.single s 1) u =
        kfoldPreMatrix x m a k gs u s := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have hblk : (kfoldPreMatrix x m a k gs *ᵥ Pi.single s 1) u =
        (kfoldPreMatrix x m a k gs *ᵥ blockProd (fun i =>
          Pi.single (blockDigit k m i s) 1)) u := by
      rw [kfold_single_eq_blockProd s]
    rw [← hMs, hblk]
  have hcolS : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      kfoldPreMatrix x m a k gs u s =
        applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
          (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
          (tensorProd (tensorProd (basisState x) (blockProd (fun i =>
            Pi.single (blockDigit k m i s) 1)))
            (zeroState (kfoldAncilla k x.length a))) u :=
    fun u => (hcolS' u).trans
      (congrFun (kfoldPreMatrix_mulVec hgs hN (blockProd (fun i =>
        Pi.single (blockDigit k m i s) 1))) u)
  have hcolT' : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      kfoldPreMatrix x m a k gs u t =
        (kfoldPreMatrix x m a k gs *ᵥ blockProd (fun i =>
          Pi.single (blockDigit k m i t) 1)) u := by
    intro u
    have hMs : (kfoldPreMatrix x m a k gs *ᵥ Pi.single t 1) u =
        kfoldPreMatrix x m a k gs u t := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have hblk : (kfoldPreMatrix x m a k gs *ᵥ Pi.single t 1) u =
        (kfoldPreMatrix x m a k gs *ᵥ blockProd (fun i =>
          Pi.single (blockDigit k m i t) 1)) u := by
      rw [kfold_single_eq_blockProd t]
    rw [← hMs, hblk]
  have hcolT : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      kfoldPreMatrix x m a k gs u t =
        applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
          (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
          (tensorProd (tensorProd (basisState x) (blockProd (fun i =>
            Pi.single (blockDigit k m i t) 1)))
            (zeroState (kfoldAncilla k x.length a))) u :=
    fun u => (hcolT' u).trans
      (congrFun (kfoldPreMatrix_mulVec hgs hN (blockProd (fun i =>
        Pi.single (blockDigit k m i t) 1))) u)
  have hgoal : (∑ u : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
        star (kfoldPreMatrix x m a k gs u s) *
          ((if kfoldOutBits k x.length m a u = b then (1 : ℂ) else 0) *
            kfoldPreMatrix x m a k gs u t)) =
      (∏ i : Fin k,
        ∑ w : Fin (2 ^ (x.length + m + a)),
          star (applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x)
              (Pi.single (blockDigit k m i s) 1)) (zeroState a)) w) *
          ((if decide (qBit 0 w.val = 1) = b i then (1 : ℂ) else 0) *
            applyCircuit (x.length + m + a) gs
            (tensorProd (tensorProd (basisState x)
              (Pi.single (blockDigit k m i t) 1)) (zeroState a)) w)) := by
    simp only [hcolS, hcolT]
    exact kfold_pattern_sum_blockProd hgs hN b
      (fun i => Pi.single (blockDigit k m i s) 1)
      (fun i => Pi.single (blockDigit k m i t) 1)
  rw [hgoal]
  have hcopy : ∀ (φ ψ : Fin (2 ^ m) → ℂ) (c : Bool),
      (∑ w : Fin (2 ^ (x.length + m + a)),
        star (applyCircuit (x.length + m + a) gs
          (tensorProd (tensorProd (basisState x) φ) (zeroState a)) w) *
        ((if decide (qBit 0 w.val = 1) = c then (1 : ℂ) else 0) *
          applyCircuit (x.length + m + a) gs
          (tensorProd (tensorProd (basisState x) ψ) (zeroState a)) w)) =
      star φ ⬝ᵥ ((if c then acceptOp x m a gs
        else 1 - acceptOp x m a gs) *ᵥ ψ) := by
    intro φ ψ c
    exact kfold_copy_pattern_sum hgs c φ ψ
  simp only [hcopy, thresholdBlockOp, blockOp]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h : b i <;>
    simp [h, dotProduct, Pi.star_apply, Pi.single_apply, Matrix.col_apply,
      Finset.sum_ite_eq']

/-- **k-fold threshold identity.** For well-formed gates on a nonzero verifier register, and
every witness vector `Ψ` on `k * m` qubits, normalized or not, entangled or not, the
acceptance weight of the `k`-fold threshold-`T` verifier is `Re ⟪Ψ, T_k Ψ⟫` for the threshold
operator of the acceptance operator of one copy; for a unit vector it is the acceptance
probability. -/
theorem acceptProb_applyCircuit_kfoldGates {x : List Bool} {m a k T : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (Ψ : Fin (2 ^ (k * m)) → ℂ) :
    acceptProb (applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldGates k T x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ) (zeroState (kfoldAncilla k x.length a)))) =
      (star Ψ ⬝ᵥ (thresholdOp k (acceptOp x m a gs) (T : ℝ) *ᵥ Ψ)).re := by
  have hL : Function.Injective (kfoldCounterLayout k x.length m a) :=
    kfoldCounterLayout_injective hN
  have hLN : ∀ i, kfoldCounterLayout k x.length m a i <
      x.length + k * m + kfoldAncilla k x.length a :=
    fun i => kfoldCounterLayout_lt i
  have htgt : 0 < kfoldCounterLayout k x.length m a
      (Fin.castAdd (QuantumGates.thresholdWork k) (Fin.last k)) := by
    rw [kfoldCounterLayout_last]
    simp only [kfoldTarget, kfoldWorkBase]
    omega
  have hφ : ∀ s : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      (qBit (kfoldCounterLayout k x.length m a (Fin.castAdd
          (QuantumGates.thresholdWork k) (Fin.last k))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork k),
          qBit (kfoldCounterLayout k x.length m a
            (Fin.natAdd (k + 1) j)) s.val = 1) →
      applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ)
          (zeroState (kfoldAncilla k x.length a))) s = 0 := by
    intro s hs
    obtain ht | ⟨j, hj⟩ := hs
    · rw [kfoldCounterLayout_last] at ht
      unfold kfoldTarget at ht
      exact applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_eq_zero hgs hN Ψ
        (j := k + 1) (by omega) s ht
    · rw [kfoldCounterLayout_natAdd] at hj
      have hj2 : j.val < k + 2 := by
        have hlt := j.isLt
        simp only [QuantumGates.thresholdWork] at hlt
        omega
      exact applyCircuit_kfoldFanoutGates_append_kfoldCopyGates_eq_zero hgs hN Ψ hj2 s hj
  have hread :=
    acceptProb_applyCircuit_thresholdCounterGates_outputSwap (T := T)
      hL hLN htgt _ hφ
  have hG : kfoldGates k T x.length m a gs =
      (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs) ++
      (QuantumGates.thresholdCounterGates k T
          (kfoldCounterLayout k x.length m a) ++
        [outputSwap (kfoldCounterLayout k x.length m a (Fin.castAdd
          (QuantumGates.thresholdWork k) (Fin.last k)))]) := by
    unfold kfoldGates
    rw [← List.append_assoc (kfoldFanoutGates k x.length m a)
      (kfoldCopyGates k x.length m a gs) _, ← kfoldCounterLayout_last]
  rw [hG, applyCircuit_append, hread]
  simp only [kfoldCounterLayout_castSucc]
  have hOB : ∀ s : Fin (2 ^ (x.length + k * m + kfoldAncilla k x.length a)),
      (fun i : Fin k => decide (qBit
        (kfoldCopyPos k x.length m a i.val 0) s.val = 1)) =
        kfoldOutBits k x.length m a s := by
    exact fun s => rfl
  simp only [hOB]
  have hpre : applyCircuit (x.length + k * m + kfoldAncilla k x.length a)
        (kfoldFanoutGates k x.length m a ++ kfoldCopyGates k x.length m a gs)
        (tensorProd (tensorProd (basisState x) Ψ)
          (zeroState (kfoldAncilla k x.length a))) =
      kfoldPreMatrix x m a k gs *ᵥ Ψ :=
    (kfoldPreMatrix_mulVec hgs hN Ψ).symm
  rw [hpre]
  have hpat : ∀ b : Fin k → Bool,
      thresholdBlockOp (acceptOp x m a gs) b =
        (kfoldPreMatrix x m a k gs)ᴴ *
          Matrix.diagonal (fun s =>
            if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
          kfoldPreMatrix x m a k gs :=
    fun b => (kfoldPreMatrix_pattern hgs hN b).symm
  have hsum : (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        thresholdBlockOp (acceptOp x m a gs) b) =
      (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        (kfoldPreMatrix x m a k gs)ᴴ *
          Matrix.diagonal (fun s =>
            if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
          kfoldPreMatrix x m a k gs) :=
    Finset.sum_congr rfl (fun b _ => hpat b)
  unfold thresholdOp
  rw [hsum, Matrix.sum_mulVec, dotProduct_sum]
  have hdot : ∀ b : Fin k → Bool, ∀ _ : b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
      star Ψ ⬝ᵥ (((kfoldPreMatrix x m a k gs)ᴴ *
        Matrix.diagonal (fun s =>
          if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
        kfoldPreMatrix x m a k gs) *ᵥ Ψ) =
      star (kfoldPreMatrix x m a k gs *ᵥ Ψ) ⬝ᵥ
        ((Matrix.diagonal (fun s =>
          if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0)) *ᵥ
          (kfoldPreMatrix x m a k gs *ᵥ Ψ)) := by
    intro b _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hsum2 : (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        star Ψ ⬝ᵥ (((kfoldPreMatrix x m a k gs)ᴴ *
          Matrix.diagonal (fun s =>
            if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0) *
          kfoldPreMatrix x m a k gs) *ᵥ Ψ)) =
      (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        star (kfoldPreMatrix x m a k gs *ᵥ Ψ) ⬝ᵥ
          ((Matrix.diagonal (fun s =>
            if kfoldOutBits k x.length m a s = b then (1 : ℂ) else 0)) *ᵥ
            (kfoldPreMatrix x m a k gs *ᵥ Ψ))) :=
    Finset.sum_congr rfl hdot
  rw [hsum2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply,
    starRingEnd_apply]
  simp only [Complex.re_sum]
  rw [Finset.sum_comm]
  have hcollapse : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla
      k x.length a)), ∀ b : Fin k → Bool,
      (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
        ((if kfoldOutBits k x.length m a u = b then (1 : ℂ) else 0) *
          (kfoldPreMatrix x m a k gs *ᵥ Ψ) u)).re =
        (if kfoldOutBits k x.length m a u = b then
          (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
            (kfoldPreMatrix x m a k gs *ᵥ Ψ) u).re else 0) := by
    intro u b
    by_cases hb : kfoldOutBits k x.length m a u = b <;> simp [hb]
  have hinner : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla
      k x.length a)),
      (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
          ((if kfoldOutBits k x.length m a u = b then (1 : ℂ) else 0) *
            (kfoldPreMatrix x m a k gs *ᵥ Ψ) u)).re) =
      (if (T : ℝ) ≤ acceptCount (kfoldOutBits k x.length m a u) then
        (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
          (kfoldPreMatrix x m a k gs *ᵥ Ψ) u).re else 0) := by
    intro u
    have h2 : (∑ b ∈ Finset.univ.filter
          (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
          (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
            ((if kfoldOutBits k x.length m a u = b then (1 : ℂ) else 0) *
              (kfoldPreMatrix x m a k gs *ᵥ Ψ) u)).re) =
        ∑ b ∈ Finset.univ.filter
          (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
          (if kfoldOutBits k x.length m a u = b then
            (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
              (kfoldPreMatrix x m a k gs *ᵥ Ψ) u).re else 0) :=
      Finset.sum_congr rfl (fun b _ => hcollapse u b)
    rw [h2, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hfinal : ∀ u : Fin (2 ^ (x.length + k * m + kfoldAncilla
      k x.length a)), ∀ _ : u ∈ Finset.univ,
      (if (T : ℝ) ≤ acceptCount (kfoldOutBits k x.length m a u) then
        (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
          (kfoldPreMatrix x m a k gs *ᵥ Ψ) u).re else 0) =
      (∑ b ∈ Finset.univ.filter
        (fun b : Fin k → Bool => (T : ℝ) ≤ acceptCount b),
        (star ((kfoldPreMatrix x m a k gs *ᵥ Ψ) u) *
          ((if kfoldOutBits k x.length m a u = b then (1 : ℂ) else 0) *
            (kfoldPreMatrix x m a k gs *ᵥ Ψ) u)).re) := by
    intro u _
    rw [hinner u]
  exact Finset.sum_congr rfl hfinal

/-- **One copy recovers the verifier**: at `k = 1`, `T = 1`, for well-formed gates on a nonzero
verifier register, with the witness transported along the identification of `2 ^ (1 * m)` with
`2 ^ m` by the displayed cast. -/
theorem acceptProb_applyCircuit_kfoldGates_one {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (hN : 0 < x.length + m + a)
    (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + 1 * m + kfoldAncilla 1 x.length a)
        (kfoldGates 1 1 x.length m a gs)
        (tensorProd (tensorProd (basisState x)
          (fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s)))
          (zeroState (kfoldAncilla 1 x.length a)))) =
      acceptProb (applyCircuit (x.length + m + a) gs
        (tensorProd (tensorProd (basisState x) ψ) (zeroState a))) := by
  have hmain := acceptProb_applyCircuit_kfoldGates (x := x) (m := m) (a := a)
    (k := 1) (T := 1) (gs := gs) hgs hN
    (fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s))
  have hsingle :=
    acceptProb_applyCircuit_eq_re_star_dotProduct_acceptOp_mulVec hgs ψ
  rw [hmain, hsingle]
  have hsub := thresholdOp_one_submatrix (acceptOp x m a gs)
    (show (0 : ℝ) < ((1 : ℕ) : ℝ) by norm_num)
    (show ((1 : ℕ) : ℝ) ≤ 1 by norm_num)
  refine congrArg Complex.re ?_
  unfold dotProduct
  refine Fintype.sum_equiv
    (finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) _ _ ?_
  intro s
  have hΨe : ∀ t : Fin (2 ^ (1 * m)),
      (fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s)) t =
        ψ ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) t) := by
    intro t
    change ψ _ = ψ _
    congr 1
  have hround : ∀ h1 : 2 ^ m = 2 ^ (1 * m),
      ∀ h2 : 2 ^ (1 * m) = 2 ^ m, ∀ u : Fin (2 ^ (1 * m)),
      Fin.cast h1 ((finCongr h2) u) = u := by
    intro h1 h2 u
    rw [finCongr_apply, Fin.cast_cast]
    exact Fin.cast_eq_self u
  have hMentry : ∀ u v : Fin (2 ^ (1 * m)),
      (thresholdOp 1 (acceptOp x m a gs) ((1 : ℕ) : ℝ)) u v =
        (acceptOp x m a gs)
          ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) u)
          ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) v) := by
    intro u v
    have hentry := congrFun (congrFun hsub
      ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) u))
      ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) v)
    rw [Matrix.submatrix_apply] at hentry
    rw [← hentry, hround _ _ u, hround _ _ v]
  have hmul : (thresholdOp 1 (acceptOp x m a gs) ((1 : ℕ) : ℝ) *ᵥ
        fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s)) s =
      (acceptOp x m a gs *ᵥ ψ)
        ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) s) := by
    unfold Matrix.mulVec
    refine Fintype.sum_equiv
      (finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) _ _ ?_
    intro t
    simp only [hΨe t, hMentry s t]
  have hstar : star (fun s => ψ (Fin.cast (by rw [Nat.one_mul]) s)) s =
      star ψ ((finCongr (by rw [Nat.one_mul] : 2 ^ (1 * m) = 2 ^ m)) s) := by
    exact congrArg star (hΨe s)
  rw [hstar, hmul]

end Cslib.Complexity.Classes.QMA
