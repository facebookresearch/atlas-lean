/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UnitInterval

/-!
# XOR sketches recover a single edge of a vertex cut

This module defines edge names, vertex XOR sketches and their aggregates over vertex sets,
together with Bernoulli level sampling, and proves that the aggregate over a vertex set
equals the XOR of the names of the edges crossing the cut. In particular a singleton cut
reveals its unique edge, and for every nonempty cut some sampling level isolates exactly one
cut edge with at least a positive absolute constant probability.

Source: Bruce M. Kapron, Valerie King and Ben Mountjoy,
*Dynamic graph connectivity in polylogarithmic worst case time*, SODA 2013.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.XorSketch

open MeasureTheory ProbabilityTheory

/-- Concatenate the binary encodings of the smaller and larger zero-based endpoint labels.
The width is twice the ceiling binary logarithm of the number of vertices. -/
def edgeName {n : ℕ} : Sym2 (Fin n) → BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  Sym2.lift ⟨fun u v =>
    (BitVec.ofNat (Nat.clog 2 n) (min u v).val).append
      (BitVec.ofNat (Nat.clog 2 n) (max u v).val), by
    intro u v
    simp only [min_comm, max_comm]⟩

/-- Bitwise XOR of a finite family, with the all-zero bit vector as its empty value. -/
def xorSum {α : Type*} {w : ℕ} (s : Finset α) (f : α → BitVec w) : BitVec w :=
  s.fold (· ^^^ ·) 0 f

/-- Keep the edges of `E` with exactly one distinct endpoint vertex in `S`. When `E` is loopless,
these are precisely the edges crossing the cut. -/
def cutEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  E.filter fun e => (e.toFinset ∩ S).card = 1

/-- The XOR of the names of edges incident to a vertex. -/
def vertexSketch {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  xorSum (E.filter fun e => v ∈ e) edgeName

/-- The XOR of vertex sketches over a vertex set. -/
def aggregate {n : ℕ} (E : Finset (Sym2 (Fin n))) (S : Finset (Fin n)) :
    BitVec (Nat.clog 2 n + Nat.clog 2 n) :=
  xorSum S (vertexSketch E)

/-- The edge set retained by a sampling outcome. -/
noncomputable def sampledEdges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (kept : Set (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) := by
  classical
  exact E.filter fun e => e ∈ kept

/-- The retention probability at level `j` is `2⁻ʲ`. -/
noncomputable def levelProbability (j : ℕ) : unitInterval :=
  ⟨((2 : ℝ)⁻¹) ^ j, by
    constructor
    · positivity
    · exact pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- Private synonym for `BitVec w` whose addition is bitwise XOR, so that `Finset.sum`
over it computes XOR-folds and the `Finset.sum` API applies. -/
private structure XorBV (w : ℕ) where
  val : BitVec w

private instance XorBV.zeroInst (w : ℕ) : Zero (XorBV w) := ⟨⟨0⟩⟩

private instance XorBV.addInst (w : ℕ) : Add (XorBV w) :=
  ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩

private instance XorBV.addCommMonoidInst (w : ℕ) : AddCommMonoid (XorBV w) where
  add_assoc a b c := congrArg XorBV.mk (BitVec.xor_assoc a.val b.val c.val)
  zero_add a := congrArg XorBV.mk (BitVec.zero_xor (x := a.val))
  add_zero a := congrArg XorBV.mk (BitVec.xor_zero (x := a.val))
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := congrArg XorBV.mk (BitVec.xor_comm a.val b.val)

/-- Every element added to itself is zero, since `x ^^^ x = 0`. -/
private theorem XorBV.add_self_eq_zero (w : ℕ) (a : XorBV w) : a + a = 0 := by
  change XorBV.mk _ = XorBV.mk _
  exact congrArg XorBV.mk (BitVec.xor_self (x := a.val))

/-- `xorSum` agrees with the `Finset.sum` over `XorBV`. -/
private theorem xorSum_eq_sum_val {α : Type*} {w : ℕ}
    (s : Finset α) (f : α → BitVec w) :
    xorSum s f = (s.sum fun x => XorBV.mk (f x)).val := by
  classical
  unfold xorSum
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha, ih]
    rfl

/-- `BitVec.ofNat w` is injective on values below `2 ^ w`. -/
private theorem ofNat_inj_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h2
  exact h2

/-- Equal concatenations have equal first components. -/
private theorem append_inj_left {w : ℕ} {a₁ a₂ b₁ b₂ : BitVec w}
    (h : a₁.append b₁ = a₂.append b₂) : a₁ = a₂ := by
  have h2 := congrArg (BitVec.extractLsb' w w) h
  simpa [BitVec.extractLsb'_append_eq_left] using h2

/-- Equal concatenations have equal second components. -/
private theorem append_inj_right {w : ℕ} {a₁ a₂ b₁ b₂ : BitVec w}
    (h : a₁.append b₁ = a₂.append b₂) : b₁ = b₂ := by
  have h2 := congrArg (BitVec.extractLsb' 0 w) h
  simpa [BitVec.extractLsb'_append_eq_right] using h2

/-- An unordered pair is determined by its minimum and maximum. -/
private theorem mk_eq_mk_min_max {n : ℕ} (u v : Fin n) :
    s(u, v) = s(min u v, max u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact Sym2.eq_swap

/-- Edge names are distinct on the edges of a simple graph: the two endpoint encodings can
be read back from the concatenation, and they determine the unordered pair. -/
private theorem edgeName_injOn {n : ℕ} (G : SimpleGraph (Fin n)) :
    Set.InjOn (edgeName (n := n)) G.edgeSet := by
  intro e₁ he₁ e₂ he₂ h
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rw [SimpleGraph.mem_edgeSet] at he₁ he₂
      have hne : u₁.val ≠ v₁.val := fun heq => G.ne_of_adj he₁ (Fin.ext heq)
      have hn : 2 ≤ n := by
        have h1 := u₁.isLt
        have h2 := v₁.isLt
        omega
      have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      simp only [edgeName, Sym2.lift_mk] at h
      have hmin : (min u₁ v₁).val = (min u₂ v₂).val :=
        ofNat_inj_of_lt (lt_of_lt_of_le (Fin.isLt _) hpow) (lt_of_lt_of_le (Fin.isLt _) hpow)
          (append_inj_left h)
      have hmax : (max u₁ v₁).val = (max u₂ v₂).val :=
        ofNat_inj_of_lt (lt_of_lt_of_le (Fin.isLt _) hpow) (lt_of_lt_of_le (Fin.isLt _) hpow)
          (append_inj_right h)
      have hmin' : min u₁ v₁ = min u₂ v₂ := Fin.ext hmin
      have hmax' : max u₁ v₁ = max u₂ v₂ := Fin.ext hmax
      rw [mk_eq_mk_min_max u₁ v₁, mk_eq_mk_min_max u₂ v₂, hmin', hmax']

/-- Rebuilding an `XorBV` element from its value is the identity. -/
private theorem XorBV.mk_val (w : ℕ) (a : XorBV w) : XorBV.mk a.val = a := by
  cases a
  rfl

/-- Filtering a vertex set by membership in an edge gives the intersection with its
endpoint set. -/
private theorem filter_mem_eq_inter_toFinset {n : ℕ} (e : Sym2 (Fin n))
    (S : Finset (Fin n)) : S.filter (· ∈ e) = e.toFinset ∩ S := by
  ext v
  rw [Finset.mem_filter, Finset.mem_inter, Sym2.mem_toFinset]
  exact and_comm

/-- An edge meets a vertex set in at most two vertices. -/
private theorem card_inter_toFinset_le_two {n : ℕ} (e : Sym2 (Fin n))
    (S : Finset (Fin n)) : (e.toFinset ∩ S).card ≤ 2 := by
  refine le_trans (Finset.card_le_card Finset.inter_subset_left) ?_
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- A vertex sketch counts each incident edge once. -/
private theorem mk_vertexSketch_eq {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) :
    XorBV.mk (vertexSketch E v)
      = ∑ e ∈ E, (if v ∈ e then XorBV.mk (edgeName e) else 0) := by
  classical
  simp only [vertexSketch, xorSum_eq_sum_val, XorBV.mk_val, Finset.sum_filter]

/-- Summing vertex sketches over `S` and swapping the sums counts each edge once per
endpoint in `S`. -/
private theorem sum_vertexSketch_eq {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) :
    XorBV.mk (aggregate E S)
      = ∑ e ∈ E, (e.toFinset ∩ S).card • XorBV.mk (edgeName e) := by
  classical
  have hagg : XorBV.mk (aggregate E S) = ∑ v ∈ S, ∑ e ∈ E,
      (if v ∈ e then XorBV.mk (edgeName e) else 0) := by
    simp only [aggregate, xorSum_eq_sum_val, XorBV.mk_val]
    exact Finset.sum_congr rfl (fun v _ => mk_vertexSketch_eq E v)
  have hswap : (∑ v ∈ S, ∑ e ∈ E,
      (if v ∈ e then XorBV.mk (edgeName e) else 0))
      = ∑ e ∈ E, (e.toFinset ∩ S).card • XorBV.mk (edgeName e) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_filter, filter_mem_eq_inter_toFinset, Finset.sum_const]
  rw [hagg, hswap]

/-- Edges outside the cut contribute nothing: they meet `S` in zero or two vertices, and
a double contribution cancels. -/
private theorem sum_off_cut_eq_zero {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) :
    ∑ e ∈ E \ cutEdges E S, (e.toFinset ∩ S).card • XorBV.mk (edgeName e) = 0 := by
  classical
  refine Finset.sum_eq_zero (fun e he => ?_)
  rw [Finset.mem_sdiff] at he
  have hne : (e.toFinset ∩ S).card ≠ 1 := by
    intro hcon
    apply he.2
    rw [cutEdges, Finset.mem_filter]
    exact ⟨he.1, hcon⟩
  have hcard : (e.toFinset ∩ S).card = 0 ∨ (e.toFinset ∩ S).card = 2 := by
    have hle := card_inter_toFinset_le_two e S
    omega
  rcases hcard with h0 | h2
  · rw [h0, zero_nsmul]
  · rw [h2, two_nsmul]
    exact XorBV.add_self_eq_zero _ _

/-- Edges in the cut contribute their name once. -/
private theorem card_smul_eq_of_mem_cut {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {S : Finset (Fin n)} {e : Sym2 (Fin n)} (he : e ∈ cutEdges E S) :
    (e.toFinset ∩ S).card • XorBV.mk (edgeName e) = XorBV.mk (edgeName e) := by
  rw [cutEdges, Finset.mem_filter] at he
  rw [he.2, one_nsmul]

/-- The aggregate over a vertex set equals the XOR of the cut-edge names: internal edges
cancel. -/
private theorem aggregate_eq_xorSum_cutEdges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) : aggregate E S = xorSum (cutEdges E S) edgeName := by
  classical
  have hsub : cutEdges E S ⊆ E := Finset.filter_subset _ E
  have hsplit : (∑ e ∈ E, (e.toFinset ∩ S).card • XorBV.mk (edgeName e))
      = ∑ e ∈ cutEdges E S, XorBV.mk (edgeName e) := by
    rw [← Finset.sum_sdiff hsub, sum_off_cut_eq_zero E S, zero_add]
    exact Finset.sum_congr rfl (fun e he => card_smul_eq_of_mem_cut he)
  have hfinal : XorBV.mk (aggregate E S)
      = ∑ e ∈ cutEdges E S, XorBV.mk (edgeName e) := by
    rw [sum_vertexSketch_eq E S, hsplit]
  have hcut := xorSum_eq_sum_val (cutEdges E S) edgeName
  rw [hcut, ← hfinal]

/-- A singleton cut reveals its unique edge's name. -/
private theorem aggregate_eq_of_singleton {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) (e : Sym2 (Fin n)) (hsingle : cutEdges E S = {e}) :
    aggregate E S = edgeName e := by
  classical
  rw [aggregate_eq_xorSum_cutEdges E S, hsingle]
  unfold xorSum
  rw [Finset.fold_singleton]
  simp

/-- For `k ≥ 1`, `(k / (k + 1)) ^ k ≥ (exp 1)⁻¹`, since `((k + 1) / k) ^ k ≤ exp 1`. -/
private theorem pow_div_succ_ge (k : ℕ) (hk : 1 ≤ k) :
    (Real.exp 1)⁻¹ ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbase : ((k : ℝ) + 1) / (k : ℝ) = 1 + (k : ℝ)⁻¹ := by
    field_simp
  have hle : (((k : ℝ) + 1) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    rw [hbase]
    exact Real.one_add_inv_pow_le_exp
  have hpos : (0 : ℝ) < (((k : ℝ) + 1) / (k : ℝ)) ^ k := by positivity
  have h1 : ((k : ℝ) / ((k : ℝ) + 1)) ^ k = ((((k : ℝ) + 1) / (k : ℝ)) ^ k)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [h1]
  exact inv_anti₀ hpos hle

/-- At level `Nat.clog 2 c`, the single-survivor probability for `c ≥ 1` edges kept
independently with probability `2⁻ʲ` is at least `1 / 8`. For `c = 1` the level is `0`
and the probability is `1`; for `c ≥ 2` the tuned level gives `c * 2⁻ʲ > 1 / 2` and
`(1 - 2⁻ʲ) ^ (c - 1) ≥ (exp 1)⁻¹ > 1 / 4`. -/
private theorem isolation_bound (c : ℕ) (hc : 1 ≤ c) :
    (1 : ℝ) / 8 ≤ (c : ℝ) * (((2 : ℝ)⁻¹) ^ Nat.clog 2 c)
      * (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) := by
  rcases lt_or_ge c 2 with hc2 | hc2
  · have hc1 : c = 1 := by omega
    subst hc1
    simp [Nat.clog_one_right]
    norm_num
  · have hj0 : 1 ≤ Nat.clog 2 c := Nat.clog_pos (by norm_num) hc2
    have hpow1 : (2 : ℕ) ^ (Nat.clog 2 c).pred < c := Nat.pow_pred_clog_lt_self 2 hc2
    have hpow2 : c ≤ 2 ^ Nat.clog 2 c := Nat.le_pow_clog (by norm_num) c
    have hj0eq : (Nat.clog 2 c).pred + 1 = Nat.clog 2 c := Nat.succ_pred_eq_of_pos hj0
    have hM0 : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 c := pow_pos (by norm_num) _
    have hMlt : (2 : ℝ) ^ Nat.clog 2 c < 2 * c := by
      have h1 : (2 : ℕ) ^ Nat.clog 2 c < 2 * c := by
        have h3 : (2 : ℕ) ^ Nat.clog 2 c = 2 ^ (Nat.clog 2 c).pred * 2 := by
          conv_lhs => rw [← hj0eq, pow_succ]
        omega
      exact_mod_cast h1
    have hMc : (c : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 c := by exact_mod_cast hpow2
    have hpinv : ((2 : ℝ)⁻¹) ^ Nat.clog 2 c = (((2 : ℝ) ^ Nat.clog 2 c))⁻¹ := inv_pow _ _
    have hcp : (1 : ℝ) / 2 < (c : ℝ) * (((2 : ℝ)⁻¹) ^ Nat.clog 2 c) := by
      rw [hpinv, ← div_eq_mul_inv, lt_div_iff₀ hM0]
      linarith
    have hp1 : ((2 : ℝ)⁻¹) ^ Nat.clog 2 c ≤ 1 := by
      calc ((2 : ℝ)⁻¹) ^ Nat.clog 2 c ≤ ((2 : ℝ)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj0
        _ = 1 / 2 := by norm_num
        _ ≤ 1 := by norm_num
    have hp0 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ Nat.clog 2 c := pow_nonneg (by norm_num) _
    set m : ℕ := 2 ^ Nat.clog 2 c with hm
    have hm2 : 2 ≤ m := by
      have h : (2 : ℕ) ^ 1 ≤ 2 ^ Nat.clog 2 c := Nat.pow_le_pow_right (by norm_num) hj0
      simpa [hm] using h
    have hcm : c ≤ m := hpow2
    have hq0 : (0 : ℝ) ≤ 1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c := by linarith
    have hq1 : 1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c ≤ 1 := by linarith
    have hqm : (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (m - 1)
        ≤ (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) :=
      pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le_sub_right hcm 1)
    have hk : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hbase_eq : 1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c
        = ((m - 1 : ℕ) : ℝ) / (((m - 1 : ℕ) : ℝ) + 1) := by
      have hmR : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have h := congrArg (Nat.cast (R := ℝ)) hk
        simpa using h.symm
      have hM : (2 : ℝ) ^ Nat.clog 2 c = (m : ℝ) := by simp [hm]
      rw [hpinv, hM, hmR]
      field_simp
      ring
    have hexp_ge : (Real.exp 1)⁻¹ ≤ (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) := by
      have h1 : (Real.exp 1)⁻¹ ≤ ((((m - 1 : ℕ) : ℝ)) / (((m - 1 : ℕ) : ℝ) + 1)) ^ (m - 1) :=
        pow_div_succ_ge (m - 1) (by omega)
      have h2 : ((((m - 1 : ℕ) : ℝ)) / (((m - 1 : ℕ) : ℝ) + 1)) ^ (m - 1)
          = (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (m - 1) := by
        rw [hbase_eq]
      rw [h2] at h1
      exact le_trans h1 hqm
    have hexp4 : (1 : ℝ) / 4 ≤ (Real.exp 1)⁻¹ := by
      have h9 := Real.exp_one_lt_d9
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have h4 : Real.exp 1 ≤ 4 := by linarith
      have h2 := inv_anti₀ hpos h4
      simpa using h2
    have hq4 : (1 : ℝ) / 4 ≤ (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) :=
      le_trans hexp4 hexp_ge
    have hqnonneg : (0 : ℝ) ≤ (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) :=
      pow_nonneg hq0 _
    have hcp0 : (0 : ℝ) ≤ (c : ℝ) * (((2 : ℝ)⁻¹) ^ Nat.clog 2 c) := by positivity
    calc (1 : ℝ) / 8 = (1 / 2) * (1 / 4) := by norm_num
      _ ≤ ((c : ℝ) * (((2 : ℝ)⁻¹) ^ Nat.clog 2 c))
          * ((1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1)) :=
        mul_le_mul (le_of_lt hcp) hq4 (by norm_num) hcp0
      _ = (c : ℝ) * (((2 : ℝ)⁻¹) ^ Nat.clog 2 c)
          * (1 - ((2 : ℝ)⁻¹) ^ Nat.clog 2 c) ^ (c - 1) := by ring

/-- The coercion of `levelProbability j` to `ℝ` is `(2⁻¹) ^ j`. -/
private theorem levelProbability_val (j : ℕ) :
    (levelProbability j : ℝ) = ((2 : ℝ)⁻¹) ^ j := rfl

/-- The sets meeting `C` exactly in `e`: `e` is present and no other element of `C` is. -/
private def ptSet {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι) : Set (Set ι) :=
  {K | e ∈ K ∧ ∀ i ∈ C.erase e, i ∉ K}

/-- The cylinder condition selecting the sets meeting `C` exactly in `e`. -/
private def cylSet {ι : Type*} [DecidableEq ι] (e : ι) (i : ι) : Set Prop :=
  if i = e then {True} else {False}

/-- The exact-meet sets are measurable. -/
private theorem ptSet_meas {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι) :
    MeasurableSet (ptSet C e) := by
  have h1 : ptSet C e = {K : Set ι | e ∈ K} ∩ ⋂ i ∈ C.erase e, {K : Set ι | i ∉ K} := by
    ext K
    simp [ptSet, Set.mem_iInter]
  rw [h1]
  exact (measurableSet_mem e).inter
    (MeasurableSet.biInter (Finset.finite_toSet _).countable
      (fun i _ => measurableSet_notMem i))

/-- Under the predicate-set equivalence, the exact-meet set is the cylinder over `C`. -/
private theorem pre_eq_pi {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι) (he : e ∈ C) :
    (fun q : ι → Prop => {i | q i}) ⁻¹' ptSet C e = Set.pi ↑C (cylSet e) := by
  ext q
  simp only [Set.mem_preimage, ptSet, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
    Finset.mem_erase]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hie : i = e
    · simp only [cylSet, ite_eq_left hie, Set.mem_singleton_iff]
      rw [hie]
      exact eq_true h1
    · simp only [cylSet, ite_eq_right hie, Set.mem_singleton_iff]
      exact eq_false (h2 i ⟨hie, hi⟩)
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have heq := h e he
      simp only [cylSet] at heq
      exact of_eq_true heq
    · have heq := h i hi.2
      simp only [cylSet, ite_eq_right hi.1, Set.mem_singleton_iff] at heq
      exact of_eq_false heq

/-- Each Bernoulli factor of the cylinder is `toNNReal p` at `e` and
`toNNReal (σ p)` elsewhere in `C`. -/
private theorem factor_eq {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι) (u : Set ι)
    (hCu : ↑C ⊆ u) (p : unitInterval) (i : ι) (hi : i ∈ C) :
    bernoulliMeasure (i ∈ u) False p (cylSet e i)
      = (if i = e then (unitInterval.toNNReal p : ENNReal)
        else (unitInterval.toNNReal (unitInterval.symm p) : ENNReal)) := by
  classical
  have hiu : i ∈ u := hCu (Finset.mem_coe.mpr hi)
  have hx : (i ∈ u) = True := eq_true hiu
  by_cases hie : i = e
  · simp only [cylSet, ite_eq_left hie]
    rw [bernoulliMeasure_apply p (measurableSet_singleton True)]
    simp [hx]
  · simp only [cylSet, ite_eq_right hie]
    rw [bernoulliMeasure_apply p (measurableSet_singleton False)]
    simp [hx]

/-- The product Bernoulli measure of the exact-meet set is
`toNNReal p * toNNReal (σ p) ^ (C.card - 1)`. -/
private theorem setBer_ptSet {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι) (he : e ∈ C)
    (u : Set ι) (hCu : ↑C ⊆ u) (p : unitInterval) :
    setBer(u, p) (ptSet C e)
      = (unitInterval.toNNReal p : ENNReal)
        * (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) ^ (C.card - 1) := by
  classical
  rw [setBernoulli_apply', pre_eq_pi C e he,
    MeasureTheory.Measure.infinitePi_pi _ (fun i _ => by by_cases hi : i = e <;> simp [cylSet, hi])]
  rw [Finset.prod_congr rfl (fun i hi => factor_eq C e u hCu p i hi)]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem he _]
  simp only [ite_true]
  have hcard : (C \ {e}).card = C.card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem he]
  have hfactor : ∀ i ∈ C \ {e},
      (if i = e then (unitInterval.toNNReal p : ENNReal)
        else (unitInterval.toNNReal (unitInterval.symm p) : ENNReal))
      = (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    simp [hi.2]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_const, hcard]

/-- The real-valued version of `setBer_ptSet`. -/
private theorem setBer_ptSet_real {ι : Type*} [DecidableEq ι] (C : Finset ι) (e : ι)
    (he : e ∈ C) (u : Set ι) (hCu : ↑C ⊆ u) (p : unitInterval) :
    setBer(u, p).real (ptSet C e) = (p : ℝ) * (1 - (p : ℝ)) ^ (C.card - 1) := by
  rw [measureReal_def, setBer_ptSet C e he u hCu p, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp [unitInterval.coe_symm_eq]

/-- Membership in the retained edge set. -/
private theorem mem_sampledEdges {n : ℕ} {E : Finset (Sym2 (Fin n))}
    {K : Set (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    e ∈ sampledEdges E K ↔ e ∈ E ∧ e ∈ K := by
  simp only [sampledEdges, Finset.mem_filter]

/-- The retained edges are a subset of the original edges. -/
private theorem sampledEdges_subset {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (K : Set (Sym2 (Fin n))) : sampledEdges E K ⊆ E := by
  intro e he
  rw [mem_sampledEdges] at he
  exact he.1

open scoped Classical in
/-- The cut of the retained subgraph is the retained part of the cut. -/
private theorem cutEdges_sampledEdges {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (S : Finset (Fin n)) (K : Set (Sym2 (Fin n))) :
    cutEdges (sampledEdges E K) S = (cutEdges E S).filter (· ∈ K) := by
  ext e
  simp only [cutEdges, Finset.mem_filter, mem_sampledEdges]
  tauto

open scoped Classical in
/-- Having exactly one element of `C` in the outcome is the union over the choice of
that element. -/
private theorem card_eq_one_union {n : ℕ} {Ω : Type*} (C : Finset (Sym2 (Fin n)))
    (X : Ω → Set (Sym2 (Fin n))) :
    {ω | (C.filter (· ∈ X ω)).card = 1}
      = ⋃ e ∈ C, {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
    have hmem : e ∈ C ∧ e ∈ X ω := by
      have h0 : e ∈ C.filter (· ∈ X ω) := by
        rw [he]
        exact Finset.mem_singleton_self e
      rwa [Finset.mem_filter] at h0
    refine ⟨e, hmem.1, hmem.2, fun i hi hcon => ?_⟩
    rw [Finset.mem_erase] at hi
    have h1 : i ∈ C.filter (· ∈ X ω) := Finset.mem_filter.mpr ⟨hi.2, hcon⟩
    rw [he, Finset.mem_singleton] at h1
    exact hi.1 h1
  · rintro ⟨e, heC, he1, he2⟩
    have hfil : C.filter (· ∈ X ω) = {e} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hiC, hiX⟩
        by_cases hie : i = e
        · exact hie
        · exfalso
          exact he2 i (Finset.mem_erase.mpr ⟨hie, hiC⟩) hiX
      · rintro rfl
        exact ⟨heC, he1⟩
    rw [hfil, Finset.card_singleton]

open scoped Classical in
/-- The per-edge isolation events are pairwise disjoint. -/
private theorem pairwiseDisjoint_isolation {n : ℕ} {Ω : Type*} (X : Ω → Set (Sym2 (Fin n)))
    (C : Finset (Sym2 (Fin n))) :
    Set.PairwiseDisjoint (↑C) (fun e => {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω}) := by
  classical
  intro e₁ he₁ e₂ he₂ hne
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro ω ⟨hkept1, -⟩ h2
  obtain ⟨-, hnot2⟩ := h2
  exact hnot2 e₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp he₁⟩) hkept1

open scoped Classical in
/-- At any fixed level, the real measure of isolating exactly one of the edges of `C`
equals the single-survivor probability. -/
private theorem real_isolation_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Set (Sym2 (Fin n))) (u : Set (Sym2 (Fin n)))
    (p : unitInterval) (hX : IsSetBernoulli X u p μ) (C : Finset (Sym2 (Fin n)))
    (hCu : ↑C ⊆ u) :
    μ.real {ω | (C.filter (· ∈ X ω)).card = 1}
      = (C.card : ℝ) * ((p : ℝ) * (1 - (p : ℝ)) ^ (C.card - 1)) := by
  classical
  have hper : ∀ e ∈ C, μ.real {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω}
      = (p : ℝ) * (1 - (p : ℝ)) ^ (C.card - 1) := by
    intro e he
    have h := hX.measureReal_eq (ptSet_meas C e)
    have h2 := setBer_ptSet_real C e he u hCu p
    exact h.trans h2
  have hdisj : Set.PairwiseDisjoint (↑C)
      (fun e => {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω}) :=
    pairwiseDisjoint_isolation X C
  have hnull : ∀ e ∈ C,
      NullMeasurableSet {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω} μ := by
    intro e he
    have hpre : {ω | e ∈ X ω ∧ ∀ i ∈ C.erase e, i ∉ X ω} = X ⁻¹' ptSet C e := rfl
    rw [hpre]
    exact hX.aemeasurable.nullMeasurableSet_preimage (ptSet_meas C e)
  rw [card_eq_one_union C X, measureReal_biUnion_finset₀ hdisj.aedisjoint hnull,
    Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]

/-- The cut has at most `n * n` edges. -/
private theorem cut_card_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : (cutEdges G.edgeFinset S).card ≤ n * n := by
  classical
  refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  refine le_trans SimpleGraph.card_edgeFinset_le_card_choose_two ?_
  rw [Fintype.card_fin, Nat.choose_two_right]
  have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul le_rfl (Nat.sub_le n 1)
  omega

-- The statement keeps its pinned binder names; `hE` is unneeded since the aggregate
-- identity holds for every edge set, while the other hypotheses are used in the proof.
set_option linter.unusedVariables false in
/-- **XOR sketches recover a single edge of a vertex cut.** For a finite simple loopless
undirected graph, edge names are distinct concatenations of the two ordered endpoint encodings.
`Fin n` represents the labels `1, …, n` by their zero-based values, so each endpoint uses
`Nat.clog 2 n` bits, including when `n` is a power of two.

For every vertex set, XORing its vertex sketches cancels internal edges and leaves exactly the
XOR of the cut-edge names. A singleton cut therefore yields its unique edge's name. These
identities also apply to every retained subgraph.

There is a positive absolute constant, uniform in the graph, vertex set and probability space,
such that any fixed nonempty cut has a level with exactly one retained cut edge, whose name is
recovered by that level's aggregate, with at least that probability. Levels range from zero
through `Nat.clog 2 (n * n)`. `IsSetBernoulli` supplies almost-everywhere measurability and the
product Bernoulli law: edges are retained independently within each level with probability
`2⁻ʲ`. Independence between levels is unnecessary for this guarantee. The probability space is
assumed to have total mass one.

Source: Bruce M. Kapron, Valerie King and Ben Mountjoy,
*Dynamic graph connectivity in polylogarithmic worst case time*, SODA 2013. -/
public theorem xor_sketch_recovers_cut :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Set.InjOn (edgeName (n := n)) G.edgeSet ∧
        (∀ (E : Finset (Sym2 (Fin n))) (hE : E ⊆ G.edgeFinset)
          (S : Finset (Fin n)),
            aggregate E S = xorSum (cutEdges E S) edgeName ∧
            (∀ (e : Sym2 (Fin n)) (hsingle : cutEdges E S = {e}),
              aggregate E S = edgeName e)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (kept : Fin (Nat.clog 2 (n * n) + 1) → Ω → Set (Sym2 (Fin n)))
          (hkept : ∀ j, IsSetBernoulli (kept j) G.edgeSet (levelProbability j.val) μ)
          (S : Finset (Fin n)) (hcut : (cutEdges G.edgeFinset S).Nonempty),
          δ ≤ μ.real {ω | ∃ (j : Fin (Nat.clog 2 (n * n) + 1)) (e : Sym2 (Fin n)),
            cutEdges (sampledEdges G.edgeFinset (kept j ω)) S = {e} ∧
            aggregate (sampledEdges G.edgeFinset (kept j ω)) S = edgeName e}
    := by
  refine ⟨1 / 8, by norm_num, fun n G _ => ⟨edgeName_injOn G, ?_, ?_⟩⟩
  · intro E hE S
    exact ⟨aggregate_eq_xorSum_cutEdges E S,
      fun e hsingle => aggregate_eq_of_singleton E S e hsingle⟩
  · intro Ω _ μ _ kept hkept S hcut
    classical
    have hc1 : 1 ≤ (cutEdges G.edgeFinset S).card := Finset.card_pos.mpr hcut
    have hle : Nat.clog 2 (cutEdges G.edgeFinset S).card ≤ Nat.clog 2 (n * n) :=
      Nat.clog_mono_right 2 (cut_card_le G S)
    set j : Fin (Nat.clog 2 (n * n) + 1) :=
      ⟨Nat.clog 2 (cutEdges G.edgeFinset S).card, Nat.lt_add_one_of_le hle⟩ with hj
    have hCu : ↑(cutEdges G.edgeFinset S) ⊆ G.edgeSet := by
      intro e he
      rw [Finset.mem_coe, cutEdges, Finset.mem_filter] at he
      exact SimpleGraph.mem_edgeFinset.mp he.1
    have hval : μ.real {ω | ((cutEdges G.edgeFinset S).filter (· ∈ kept j ω)).card = 1}
        = ((cutEdges G.edgeFinset S).card : ℝ)
          * (((((2 : ℝ)⁻¹) ^ j.val)) * (1 - (((2 : ℝ)⁻¹) ^ j.val))
            ^ ((cutEdges G.edgeFinset S).card - 1)) := by
      have h := real_isolation_eq μ (kept j) G.edgeSet (levelProbability j.val) (hkept j)
        (cutEdges G.edgeFinset S) hCu
      rw [levelProbability_val] at h
      exact h
    have hbound := isolation_bound _ hc1
    have h8 : (1 : ℝ) / 8
        ≤ μ.real {ω | ((cutEdges G.edgeFinset S).filter (· ∈ kept j ω)).card = 1} := by
      rw [hval, ← mul_assoc]
      exact hbound
    refine le_trans h8 (measureReal_mono ?_)
    intro ω hω
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hω
    have hsing : cutEdges (sampledEdges G.edgeFinset (kept j ω)) S = {e} := by
      rw [cutEdges_sampledEdges]
      exact he
    exact ⟨j, e, hsing, aggregate_eq_of_singleton _ _ _ hsing⟩

end Cslib.Algorithms.Lean.XorSketch
