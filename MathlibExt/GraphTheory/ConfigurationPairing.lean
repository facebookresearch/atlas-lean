/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConfigurationModel.Matching
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform pairings and the support of the configuration model

A matrix entry counts stubs rather than unoriented loops: every loop contributes two on
its diagonal. Uniformity is on pairings of labelled stubs. The induced distribution on
matrices need not be uniform.
-/

public section

open scoped ENNReal

namespace MathlibExt.GraphTheory.UndirectedConfigurationModelWanted

/-- The half-edges (stubs) of the degree sequence `d`: vertex `i` carries `d i` labeled
half-edges. A stub label is a pair $(i,r)$ with $0\le r<d_i$. -/
abbrev HalfEdge {n : ℕ} (d : Fin n → ℕ) : Type :=
  WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.HalfEdge d

/-- A perfect matching of the half-edges: a fixed-point-free involution. The two configuration
model constructions use the same pairing: each labelled stub is paired with exactly one other
stub, and applying the pairing twice returns the original stub. -/
abbrev Matching {n : ℕ} (d : Fin n → ℕ) : Type :=
  WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.Matching d

/-- The entry `mult σ i j` counts the labeled half-edges at vertex `i` whose partner under `σ` is
at vertex `j`. A loop at $i$ contributes two to the diagonal entry, one for each of its ends. -/
@[expose] def mult {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (i j : Fin n) : ℕ :=
  WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.mult σ i j

private abbrev Pairs (A : Type*) := {σ : Equiv.Perm A // ∀ x, σ x ≠ x ∧ σ (σ x) = x}

private def transfer {A B : Type*} (e : A ≃ B) (σ : Pairs B) : Pairs A := by
  let f := fun x ↦ e.symm (σ.val (e x))
  have inv : Function.Involutive f := fun x ↦ by simp [f, (σ.property _).2]
  refine ⟨inv.toPerm f, fun x ↦ ⟨?_, inv x⟩⟩
  intro fixed; change e.symm (σ.val (e x)) = x at fixed
  exact (σ.property _).1 ((e.symm_apply_eq.mp fixed))

private noncomputable def makePairs (A : Type*) [Fintype A] (m : ℕ)
    (size : Fintype.card A = 2 * m) : Pairs A := by
  let e : A ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by simp [size, two_mul])
  apply transfer e
  refine ⟨Equiv.sumComm _ _, ?_⟩
  rintro (x|x) <;> exact ⟨by simp, rfl⟩

private theorem havePairing {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (hs : ∑ i, d i = 2 * m) :
    Nonempty (Matching d) := ⟨makePairs _ m (by simp [
      WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.HalfEdge, Fintype.card_sigma, hs])⟩

/-- **Undirected configuration model.** Given `n ≥ 1` vertices and a degree sequence
`d : Fin n → ℕ` with even total degree `∑ i, d i = 2 * m`, the undirected configuration
model `CMₙ(d)` is the random multigraph obtained by attaching `d i` labeled half-edges to
vertex `i` and choosing a uniformly random perfect matching of all `2 * m` half-edges.
It is the law on multiplicity matrices (`mult`) that is the pushforward of the uniform
law `U` on perfect matchings (`Matching`): every matching has mass
`1 / Fintype.card (Matching d)`. Loops and multiple edges are allowed.

Sources:
- B. Bollobás, "A probabilistic proof of an asymptotic formula for the number of labelled
  regular graphs", European Journal of Combinatorics 1 (1980), no. 4, 311–316,
  doi:10.1016/S0195-6698(80)80030-8.
- R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University
  Press, 2017, §7.2.
- M. E. J. Newman, Networks, 2nd ed., Oxford University Press, 2018, Section 12.2,
  doi:10.1093/oso/9780198805090.001.0001.
- S. Janson, *The probability that a random multigraph is simple*,
  [§§1–2, pp. 1 and 5](https://arxiv.org/pdf/math/0609802v1#page=5), for the uniform partition
  of labelled half-edges into pairs and the multigraph it defines, with a loop when both
  half-edges lie at one vertex. Vertices of degree zero, which §2 there sets aside, are allowed
  here. -/
@[nolint unusedArguments]
noncomputable def undirectedConfigurationModel {n : ℕ} [NeZero n] (d : Fin n → ℕ) (m : ℕ)
    (h_sum : ∑ i, d i = 2 * m) :
    { P : PMF (Fin n → Fin n → ℕ) //
      ∃ U : PMF (Matching d), (∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) ∧
        P = U.map mult } := by
  let _ := havePairing d m h_sum
  let U := PMF.uniformFintype (Matching d)
  exact ⟨U.map mult, U, fun x ↦ PMF.uniformFintype_apply x, rfl⟩

open Finset

private abbrev cell {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (i j : Fin n) :=
  univ.filter (fun x : HalfEdge d ↦ x.1 = i ∧ (σ.val x).1 = j)

private theorem fiber_card {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    (univ.filter (fun x : HalfEdge d ↦ x.1 = i)).card = d i := by
  rw [card_filter, Fintype.sum_sigma]; simp [apply_ite Finset.card]

private theorem necessary {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) :
    (∀ i j, mult σ i j = mult σ j i) ∧ (∀ i, ∑ j, mult σ i j = d i) ∧
      ∀ i, Even (mult σ i i) := by
  have hit {i j} {x : HalfEdge d} (h : x ∈ cell σ i j) : σ.val x ∈ cell σ j i := by
    obtain ⟨hi, hj⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, hj, (congrArg Sigma.fst (σ.prop x).2).trans hi⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change (cell σ i j).card = (cell σ j i).card
    exact card_bij (fun x _ ↦ σ.val x) (fun _ ↦ hit) (fun _ _ _ _ eq ↦ σ.val.injective eq)
      (fun y h ↦ ⟨σ.val y, hit h, (σ.prop y).2⟩)
  · let s := univ.filter (fun x : HalfEdge d ↦ x.1 = i)
    have eq (j) : cell σ i j = s.filter (fun x ↦ (σ.val x).1 = j) := by ext; simp [s]
    change ∑ j, (cell σ i j).card = _
    simp_rw [eq]; rw [← card_eq_sum_card_fiberwise (fun x _ ↦ mem_univ ((σ.val x).1))]
    exact fiber_card d i
  · exact even_card_of_involution (fun _ ↦ hit) (fun x _ ↦ (σ.prop x).2) (fun x _ ↦ (σ.prop x).1)

private abbrev Bins {n : ℕ} (A : Fin n → Fin n → ℕ) := Σ i : Fin n, Σ j : Fin n, Fin (A i j)

private theorem realize {n : ℕ} (d : Fin n → ℕ) (A : Fin n → Fin n → ℕ)
    (sym : ∀ i j, A i j = A j i) (row : ∀ i, ∑ j, A i j = d i) (diag : ∀ i, Even (A i i)) :
    ∃ σ : Matching d, mult σ = A := by
  classical
  have pair (i : Fin n) : Nonempty (Pairs (Fin (A i i))) := by
    obtain ⟨m, hm⟩ := diag i; exact ⟨makePairs _ m (by rw [Fintype.card_fin, hm, two_mul])⟩
  let D (i : Fin n) := (pair i).some
  let step (i j : Fin n) : Fin (A i j) → Fin (A j i) :=
    if eq : i = j then eq ▸ (D i).val else Fin.cast (sym i j)
  have rev (i j : Fin n) (t : Fin (A i j)) : step j i (step i j t) = t := by
    by_cases eq : i = j
    · subst j; simpa [step] using ((D i).prop t).2
    · simp [step, eq, Ne.symm eq]
  let mate : Bins A → Bins A := fun ⟨i, j, t⟩ ↦ ⟨j, i, step i j t⟩
  have inv : Function.Involutive mate := by rintro ⟨i, j, t⟩; simp [mate, rev]
  have ne (x : Bins A) : mate x ≠ x := by
    obtain ⟨i, j, t⟩ := x; intro eq; have same : j = i := congrArg Sigma.fst eq; subst j
    change (⟨i, ⟨i, step i i t⟩⟩ : Bins A) = ⟨i, ⟨i, t⟩⟩ at eq
    have e : step i i t = t := by simpa using eq
    exact ((D i).prop t).1 (by simpa [step] using e)
  let e (i : Fin n) : Fin (d i) ≃ (Σ j : Fin n, Fin (A i j)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, row])
  let lift : HalfEdge d ≃ Bins A := Equiv.sigmaCongrRight e
  let σ := transfer lift (⟨inv.toPerm mate, fun x ↦ ⟨ne x, inv x⟩⟩ : Pairs (Bins A))
  refine ⟨σ, ?_⟩; funext i j
  change (univ.filter (fun x : HalfEdge d ↦ x.1 = i ∧ (σ.val x).1 = j)).card = A i j
  rw [card_filter]
  calc
    _ = ∑ y : Bins A, if y.1 = i ∧ y.2.1 = j then 1 else 0 :=
      Fintype.sum_equiv lift _ _ (fun ⟨a, t⟩ ↦ rfl)
    _ = A i j := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · rw [Fintype.sum_sigma, Finset.sum_eq_single j]
        · simp
        · intro b _ ne; simp [ne]
        · simp
      · intro a _ ne; simp [ne]
      · simp

private theorem uniformLaw {n : ℕ} [NeZero n] (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) :
    let _ := havePairing d m size
    (undirectedConfigurationModel d m size).val = (PMF.uniformFintype (Matching d)).map mult := by
  let _ := havePairing d m size
  obtain ⟨U, hu, eq⟩ := (undirectedConfigurationModel d m size).property
  have h : U = PMF.uniformFintype _ :=
    PMF.ext fun x ↦ (hu x).trans (PMF.uniformFintype_apply x).symm
  rw [eq, h]

/-- **Exact support of the undirected configuration model.** For a finite degree sequence of
sum $2m$ on a nonempty vertex set, a natural-valued matrix occurs with positive probability
exactly when it is symmetric, has the prescribed row sums and has even diagonal. Entries
count stubs: a loop contributes twice to a diagonal entry. The probability of a matrix is
the fraction of all labelled pairings giving that matrix, not a uniform mass on matrices.

Source: S. Janson, *The probability that a random multigraph is simple*,
[§§1–2, pp. 1 and 5](https://arxiv.org/pdf/math/0609802v1#page=5), for the uniform partition
of labelled stubs into pairs and its multigraph. The matrix support equivalence, including
zero total degree, is not stated there and is proved here. -/
public theorem configurationModel_support {n : ℕ} [NeZero n] (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) (A : Fin n → Fin n → ℕ) :
    let P := (undirectedConfigurationModel d m size).val
    (P A ≠ 0 ↔ (∀ i j, A i j = A j i) ∧ (∀ i, ∑ j, A i j = d i) ∧ ∀ i, Even (A i i)) ∧
      P A = ((univ.filter (fun σ : Matching d ↦ mult σ = A)).card : ℝ≥0∞) /
        Fintype.card (Matching d) := by
  classical
  let _ := havePairing d m size
  intro P
  have eq : P = (PMF.uniformFintype (Matching d)).map mult := uniformLaw d m size
  rw [eq]; constructor
  · rw [← PMF.mem_support_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨σ, _, rfl⟩; exact necessary σ
    · rintro ⟨s, r, e⟩; obtain ⟨σ, hσ⟩ := realize d A s r e
      exact ⟨σ, by simp [PMF.mem_support_iff], hσ⟩
  · rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply, eq_comm (a := A), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]

-- Pairings on an exposed set of stubs and its complement glue uniquely. This works on
-- actual labels, without choosing an order or identifying parallel edges.
private noncomputable def completions {H : Type*} (S : Set H) (π : Pairs S) :
    {σ : Pairs H // ∀ x : S, σ.val x.val = (π.val x).val} ≃ Pairs {x : H // x ∉ S} := by
  classical
  let T := {x : H // x ∉ S}
  let Ext := {σ : Pairs H // ∀ x : S, σ.val x.val = (π.val x).val}
  have closed (σ : Ext) (x : T) : σ.val.val x.val ∉ S := by
    intro hit
    let z : S := ⟨σ.val.val x.val, hit⟩
    have hx : x.val = (π.val z).val := ((σ.val.prop x.val).2).symm.trans (σ.prop z)
    exact x.prop (hx.symm ▸ (π.val z).prop)
  let restrict (σ : Ext) := fun x : T ↦ (⟨σ.val.val x.val, closed σ x⟩ : T)
  have ri (σ : Ext) : Function.Involutive (restrict σ) := fun x ↦ Subtype.ext ((σ.val.prop x.val).2)
  let down (σ : Ext) : Pairs T := ⟨(ri σ).toPerm _, fun x ↦
    ⟨fun eq ↦ (σ.val.prop x.val).1 (congrArg Subtype.val eq), ri σ x⟩⟩
  let join (τ : Pairs T) := fun x : H ↦ if h : x ∈ S then (π.val ⟨x, h⟩).val else (τ.val ⟨x, h⟩).val
  have yes (τ : Pairs T) (x : S) : join τ x.val = (π.val x).val := by simp [join, x.prop]
  have no (τ : Pairs T) (x : T) : join τ x.val = (τ.val x).val := by simp [join, x.prop]
  have ji (τ : Pairs T) : Function.Involutive (join τ) := by
    intro x; by_cases h : x ∈ S
    · let z : S := ⟨x, h⟩; rw [show join τ x = _ from yes τ z, yes, (π.prop z).2]
    · let z : T := ⟨x, h⟩; rw [show join τ x = _ from no τ z, no, (τ.prop z).2]
  have jn (τ : Pairs T) (x : H) : join τ x ≠ x := by
    by_cases h : x ∈ S
    · let z : S := ⟨x, h⟩; exact fun eq ↦ (π.prop z).1 (Subtype.ext ((yes τ z).symm.trans eq))
    · let z : T := ⟨x, h⟩; exact fun eq ↦ (τ.prop z).1 (Subtype.ext ((no τ z).symm.trans eq))
  let up (τ : Pairs T) : Ext := ⟨⟨(ji τ).toPerm _, fun x ↦ ⟨jn τ x, ji τ x⟩⟩, yes τ⟩
  refine ⟨down, up, fun σ ↦ Subtype.ext (Subtype.ext (Equiv.Perm.ext (fun x ↦ ?_))),
    fun τ ↦ Subtype.ext (Equiv.Perm.ext (fun x ↦ Subtype.ext (no τ x)))⟩
  change join (down σ) x = σ.val.val x
  by_cases h : x ∈ S
  · exact (yes _ ⟨x, h⟩).trans (σ.prop ⟨x, h⟩).symm
  · exact no _ ⟨x, h⟩

private abbrev count (m : ℕ) := ∏ j ∈ range m, (2 * j + 1)

private theorem pair_count (m : ℕ) {H : Type*} [Fintype H] (size : Fintype.card H = 2 * m) :
    Nat.card (Pairs H) = count m := by
  classical
  induction m generalizing H with
  | zero =>
    have empty : IsEmpty H := Fintype.card_eq_zero_iff.mp (by simpa using size)
    let _ := empty
    have unique : Unique (Pairs H) := ⟨⟨makePairs H 0 size⟩, fun σ ↦
      Subtype.ext (Equiv.Perm.ext (fun x ↦ isEmptyElim x))⟩
    let _ := unique; simp [count]
  | succ m ih =>
    have pos : 0 < Fintype.card H := by omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
    let Y := {y : H // y ≠ x}
    let partner (σ : Pairs H) : Y := ⟨σ.val x, (σ.prop x).1⟩
    have fiber (y : Y) : Nat.card {σ : Pairs H // partner σ = y} = count m := by
      let S : Set H := {x, y.val}
      let T := {a : H // a ∉ S}
      have small : Fintype.card S = 2 := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq];
                                               exact Set.ncard_pair y.prop.symm
      let π := makePairs S 1 (by omega)
      let xx : S := ⟨x, Or.inl rfl⟩
      let yy : S := ⟨y.val, Or.inr rfl⟩
      have xy : π.val xx = yy := by
        rcases (π.val xx).prop with hx | hy
        · exact ((π.prop xx).1 (Subtype.ext hx)).elim
        · exact Subtype.ext hy
      have pred (σ : Pairs H) : partner σ = y ↔ ∀ a : S, σ.val a.val = (π.val a).val := by
        constructor
        · intro h a; have hxy : σ.val x = y.val := congrArg Subtype.val h
          rcases a.prop with hx | hy
          · obtain rfl : a = xx := Subtype.ext hx; exact hxy.trans (congrArg Subtype.val xy).symm
          · obtain rfl : a = yy := Subtype.ext hy
            have yx := (π.prop xx).2; rw [xy] at yx
            exact (hxy ▸ (σ.prop x).2).trans (congrArg Subtype.val yx).symm
        · intro h; exact Subtype.ext ((h xx).trans (congrArg Subtype.val xy))
      have eqv := (Equiv.subtypeEquiv (Equiv.refl _) pred).trans (completions S π)
      have rest : Fintype.card T = 2 * m := by
        rw [show Fintype.card T = _ from Fintype.card_subtype_compl (· ∈ S), small]; omega
      exact (Nat.card_congr eqv).trans (ih rest)
    have sz : Fintype.card Y = 2 * m + 1 := by
      rw [show Fintype.card Y = _ from Fintype.card_subtype_compl (· = x)]
      simp; omega
    calc
      Nat.card (Pairs H) = Nat.card (Σ y, {σ : Pairs H // partner σ = y}) :=
        (Nat.card_congr (Equiv.sigmaFiberEquiv partner)).symm
      _ = ∑ y : Y, Nat.card {σ : Pairs H // partner σ = y} := Nat.card_sigma
      _ = count (m + 1) := by
        simp only [fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sz]
        simp only [count, prod_range_succ, Nat.cast_id]; ac_rfl

open scoped Classical in
/-- **Probability of exposing prescribed disjoint pairs of labelled stubs.** In a uniform
configuration of $2m$ stubs, prescribing a pairing on a specified set of $2r$ stubs leaves
exactly $D(m-r)$ possible completions out of $D(m)$ pairings, where
$D(j)=\prod_{i=0}^{j-1}(2i+1)$ and $D(0)=1$. The event has probability $D(m-r)/D(m)$.
It does not matter whether the prescribed pairs give loops or parallel graph edges.

Source: S. Janson, *The probability that a random multigraph is simple*,
[§4, paragraph preceding Eq. (4.1), p. 8](https://arxiv.org/pdf/math/0609802v1#page=8),
for the reciprocal product for prescribed distinct pairs in the parallel-edge count. The
arbitrary prescribed set and the empty and complete exposures are proved here. -/
public theorem configurationModel_prescribed_pairs {n : ℕ} (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) (S : Finset (HalfEdge d)) (r : ℕ) (hs : S.card = 2 * r)
    (π : Equiv.Perm S) (hp : ∀ x, π x ≠ x ∧ π (π x) = x)
    (U : PMF (Matching d)) (uniform : ∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) :
    let D := fun j : ℕ ↦ ∏ a ∈ range j, (2 * a + 1)
    let event := fun σ : Matching d ↦ decide (∀ x : S, σ.val x.val = (π x).val)
    Fintype.card (Matching d) = D m ∧
      (univ.filter (fun σ : Matching d ↦ event σ = true)).card = D (m - r) ∧
      (U.map event) true = (D (m - r) : ℝ≥0∞) / D m := by
  classical
  intro D event
  have full : Fintype.card (HalfEdge d) = 2 * m := by
    change Fintype.card (Σ i, Fin (d i)) = _
    simp [Fintype.card_sigma, size]
  have den : Fintype.card (Matching d) = D m :=
    Nat.card_eq_fintype_card.symm.trans (pair_count m full)
  have rem : Fintype.card {x : HalfEdge d // x ∉ S} = 2 * (m - r) := by
    rw [Fintype.card_subtype_compl (· ∈ S), full]; simp [hs]; omega
  have card : (univ.filter (fun σ : Matching d ↦ event σ = true)).card = D (m - r) := by
    simp only [event, decide_eq_true_eq]; rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (completions (S : Set (HalfEdge d)) ⟨π, hp⟩)).trans
      (pair_count (H := {x : HalfEdge d // x ∉ S}) (m - r) rem)
  refine ⟨den, card, ?_⟩; rw [PMF.map_apply, tsum_fintype]
  simp only [uniform, eq_comm (a := true), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card, den, div_eq_mul_inv]

/-- **Uniform partner of a labelled stub.** In a uniform configuration of $2m$ stubs (every
perfect matching of the stubs has the same probability), the partner of a prescribed stub is
uniform on the other $2m-1$ labels. The stub itself has mass zero;
another stub at the same vertex is eligible and creates a loop.

Source: S. Janson, *The probability that a random multigraph is simple*,
[§2, p. 5 and §4, p. 8 before Eq. (4.1)](https://arxiv.org/pdf/math/0609802v1#page=8), for
uniform pairing and the probability of one prescribed pair of stubs at two distinct vertices.
Pairs of two stubs at the same vertex, and the zero mass of the stub itself, are derived here. -/
public theorem configurationModel_partner {n : ℕ} (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) (U : PMF (Matching d))
    (uniform : ∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) (x y : HalfEdge d) :
    ((U.map (fun σ ↦ σ.val x)) y).toReal = if x = y then 0 else 1 / ((2 * m - 1 : ℕ) : ℝ) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  by_cases eq : x = y
  · subst y; simp [(fun σ : Matching d ↦ Ne.symm (σ.prop x).1)]
  rw [ite_eq_right eq]
  let S : Finset (HalfEdge d) := {x, y}
  have small : S.card = 2 := card_pair eq
  let π := makePairs S 1 (by simpa using small)
  let a : S := ⟨x, mem_insert_self ..⟩
  let b : S := ⟨y, mem_insert_of_mem (mem_singleton_self _)⟩
  have xy : π.val a = b := by
    have mem := (π.val a).prop; change (π.val a).val ∈ ({x, y} : Finset _) at mem
    simp only [mem_insert, mem_singleton] at mem
    exact mem.elim (fun h ↦ ((π.prop a).1 (Subtype.ext h)).elim) (fun h ↦ Subtype.ext h)
  have agree (σ : Matching d) : y = σ.val x ↔ ∀ u : S, σ.val u.val = (π.val u).val := by
    constructor
    · intro h u; have hu := u.prop; change u.val ∈ ({x, y} : Finset _) at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with left | right
      · obtain rfl : u = a := Subtype.ext left; exact h.symm.trans (congrArg Subtype.val xy).symm
      · obtain rfl : u = b := Subtype.ext right
        have yx := (π.prop a).2; rw [xy] at yx
        exact ((congrArg σ.val h).trans (σ.prop x).2).trans (congrArg Subtype.val yx).symm
    · intro h; exact ((h a).trans (congrArg Subtype.val xy)).symm
  obtain ⟨den, num, _⟩ :=
    configurationModel_prescribed_pairs d m size S 1 small π.val π.prop U uniform
  simp only [decide_eq_true_eq] at num
  simp_rw [agree, uniform]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, num, den]
  have hs : Fintype.card (HalfEdge d) = 2 * m := by
    simp [HalfEdge, WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.HalfEdge,
      Fintype.card_sigma, size]
  have pos : 0 < Fintype.card (HalfEdge d) := Fintype.card_pos_iff.mpr ⟨x⟩
  cases m with
  | zero => omega
  | succ l =>
    dsimp only
    rw [Nat.succ_sub_one, prod_range_succ, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have v : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
    rw [v]; simp only [ENNReal.toReal_natCast]
    rw [Nat.cast_mul]
    have hp : 0 < ∏ j ∈ range l, (2 * j + 1) := prod_pos (fun j _ ↦ by omega)
    have realpos : (0 : ℝ) < ↑(∏ j ∈ range l, (2 * j + 1)) := by exact_mod_cast hp
    rw [mul_inv_rev]; rw [mul_left_comm, mul_inv_cancel₀ realpos.ne', mul_one, one_div]

/-- **Expected multiplicity in the undirected configuration model.** For a degree sequence
with $2m$ labelled stubs, the expected entry between distinct vertices $i,j$ is
$d_i d_j/(2m-1)$. Its diagonal entry has expectation $d_i(d_i-1)/(2m-1)$, counting each
loop twice. For $m=0$ both expectations are zero (zero denominator interpreted by total
division). These are expectations of multiplicities, not probabilities of adjacency.

Source: S. Janson, *The probability that a random multigraph is simple*,
[§4, Eq. (4.1), p. 8](https://arxiv.org/pdf/math/0609802v1#page=8), for the off-diagonal
first factorial moment in the paper's degree setting. The doubled diagonal and the extension
to all admissible degrees are not stated in that equation and are proved here. -/
public theorem configurationModel_expected_entry {n : ℕ} (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) (U : PMF (Matching d))
    (uniform : ∀ σ, U σ = (Fintype.card (Matching d) : ℝ≥0∞)⁻¹) (i j : Fin n) :
    (∑ σ : Matching d, (U σ).toReal * mult σ i j) =
      (d i : ℝ) * ((d j : ℝ) - if i = j then 1 else 0) / ((2 * m - 1 : ℕ) : ℝ) := by
  classical
  let K : ℝ := 1 / ((2 * m - 1 : ℕ) : ℝ)
  have joint (x y : HalfEdge d) :
      (∑ σ : Matching d, if σ.val x = y then (U σ).toReal else 0) = if x = y then 0 else K := by
    have law := configurationModel_partner d m size U uniform x y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum] at law
    · simpa only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, eq_comm (a := y)] using law
    · intro σ _; split <;> simp [PMF.apply_ne_top]
  let F := fun v ↦ univ.filter (fun x : HalfEdge d ↦ x.1 = v)
  have tally (σ : Matching d) : (mult σ i j : ℝ) =
      ∑ x ∈ F i, ∑ y ∈ F j, if σ.val x = y then (1 : ℝ) else 0 := by
    simp only [Finset.sum_ite_eq, F, mem_filter, mem_univ, true_and, Finset.sum_boole,
      Finset.filter_filter]; rfl
  simp_rw [tally, Finset.mul_sum]; rw [Finset.sum_comm]
  have rearrange (x : HalfEdge d) :
      (∑ σ : Matching d, ∑ y ∈ F j, (U σ).toReal * (if σ.val x = y then 1 else 0)) =
      ∑ y ∈ F j, (if x = y then 0 else K) := by
    rw [Finset.sum_comm]; apply sum_congr rfl; intro y _
    simpa only [mul_ite, mul_one, mul_zero] using joint x y
  simp_rw [rearrange]
  have inner (x : HalfEdge d) (hx : x ∈ F i) :
      (∑ y ∈ F j, if x = y then 0 else K) = ((d j : ℝ) - if i = j then 1 else 0) * K := by
    have key : ∀ y : HalfEdge d, (if x = y then 0 else K) = K - (if x = y then K else 0) := by
      intro y; split <;> simp_all
    simp_rw [key]; rw [sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul, fiber_card]
    have iff : x ∈ F j ↔ i = j := by simp [F, (mem_filter.mp hx).2]
    by_cases eq : i = j <;> simp [iff, eq]; ring
  rw [sum_congr rfl inner, sum_const, nsmul_eq_mul, fiber_card]; dsimp [K]; ring

-- At a simple matrix the partner vertex determines which neighbor slot a stub occupies.
-- A choice of independent bijections from local stubs to those neighbors is reversible.
private theorem simple_fiber {n : ℕ} (d : Fin n → ℕ) (A : Fin n → Fin n → ℕ)
    (sym : ∀ i j, A i j = A j i) (row : ∀ i, ∑ j, A i j = d i)
    (diag : ∀ i, A i i = 0) (simple : ∀ i j, A i j ≤ 1) :
    (univ.filter (fun σ : Matching d ↦ mult σ = A)).card = ∏ i, (d i).factorial := by
  classical
  let N (i : Fin n) := {j : Fin n // A i j = 1}
  let L := (i : Fin n) → Fin (d i) ≃ N i
  let C := {σ : Matching d // mult σ = A}
  have size (i : Fin n) : Fintype.card (N i) = d i := by
    rw [Fintype.card_subtype, card_filter, ← row]; apply sum_congr rfl; intro j _
    have le := simple i j; split <;> omega
  have atCell (σ : C) (i j) : (cell σ.val i j).card = A i j := congrFun (congrFun σ.prop i) j
  have unique (σ : C) (i j) {x y : HalfEdge d} (hx : x ∈ cell σ.val i j)
      (hy : y ∈ cell σ.val i j) : x = y :=
    card_le_one_iff.mp ((atCell σ i j).le.trans (simple i j)) hx hy
  let toNbr (σ : C) (x : HalfEdge d) : N x.1 := ⟨(σ.val.val x).1, by
    have pos : (cell σ.val x.1 (σ.val.val x).1).Nonempty := ⟨x, by simp⟩
    have h := card_pos.mpr pos; rw [atCell] at h; have le := simple x.1 (σ.val.val x).1; omega⟩
  let label (σ : C) (i : Fin n) : Fin (d i) ≃ N i :=
    Equiv.ofBijective (fun t ↦ toNbr σ ⟨i, t⟩) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b eq
      have h : (σ.val.val ⟨i, a⟩).1 = (σ.val.val ⟨i, b⟩).1 := congrArg Subtype.val eq
      have same : (⟨i, a⟩ : HalfEdge d) = ⟨i, b⟩ :=
        unique σ i (σ.val.val ⟨i, b⟩).1 (by simp [h]) (by simp)
      simpa using same, by rw [Fintype.card_fin, size]⟩)
  have back {i : Fin n} (j : N i) : A j.val i = 1 := (sym j.val i).trans j.prop
  let B := Σ i : Fin n, N i
  let flip : B → B := fun ⟨i, j⟩ ↦ ⟨j.val, ⟨i, back j⟩⟩
  have inv : Function.Involutive flip := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  have fix (x : B) : flip x ≠ x := by
    rintro eq; have same : x.2.val = x.1 := congrArg Sigma.fst eq
    have h := x.2.prop; rw [same, diag] at h; contradiction
  let lift (l : L) : HalfEdge d ≃ B := Equiv.sigmaCongrRight l
  let pair (l : L) : Matching d := transfer (lift l) ⟨inv.toPerm _, fun x ↦ ⟨fix x, inv x⟩⟩
  have tally (l : L) (i j : Fin n) : mult (pair l) i j = A i j := by
    change (univ.filter (fun x : HalfEdge d ↦ x.1 = i ∧ (l x.1 x.2).val = j)).card = _
    rw [card_filter, Fintype.sum_sigma, sum_eq_single i]
    · simp only [true_and]
      rw [Fintype.sum_equiv (l i) _ (fun v : N i ↦ if v.val = j then 1 else 0) (fun _ ↦ rfl)]
      by_cases h : A i j = 1
      · let z : N i := ⟨j, h⟩
        rw [sum_eq_single z]
        · simp [z, h]
        · intro y _ ne; exact ite_eq_right (fun eq ↦ ne (Subtype.ext eq))
        · simp
      · have zero : A i j = 0 := by have := simple i j; omega
        rw [zero]; apply sum_eq_zero; intro y _
        have ne : y.val ≠ j := fun eq ↦ h (eq ▸ y.prop)
        simp [ne]
    · intro a _ ne; simp [ne]
    · simp
  let realize (l : L) : C := ⟨pair l, funext fun i ↦ funext (tally l i)⟩
  have left (σ : C) : realize (label σ) = σ := by
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
    change (lift (label σ)).symm (flip (lift (label σ) x)) = σ.val.val x
    apply (lift (label σ)).symm_apply_eq.mpr
    have fst : (flip (lift (label σ) x)).1 = (lift (label σ) (σ.val.val x)).1 := rfl
    apply Sigma.ext fst
    apply heq_of_eq; apply Subtype.ext
    change x.1 = (σ.val.val (σ.val.val x)).1
    rw [(σ.val.prop x).2]
  have right (l : L) : label (realize l) = l := by
    funext i; apply Equiv.ext; intro t; exact Subtype.ext rfl
  let eqv : C ≃ L := ⟨label, realize, left, right⟩
  rw [← Fintype.card_subtype]; change Fintype.card C = _
  rw [Fintype.card_congr eqv, Fintype.card_pi]; apply prod_congr rfl; intro i _
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])), Fintype.card_fin]

/-- **Every labelled simple realization has the same configuration-model mass.** For a
nonempty finite vertex set with degrees summing to $2m$, each symmetric zero-diagonal
$0$–$1$ matrix of the given row sums is represented by exactly $\prod_i d_i!$ stub pairings.
Its probability is that product divided by $(2m-1)!!$, with the empty product equal to one.
This equality of masses need not hold for matrices with loops or parallel edges.

Source: B. Fosdick, D. Larremore, J. Nishimura and J. Ugander, *Configuring Random Graph
Models with Fixed Degree Sequences*, [§1, Fig. 1 and discussion, pp. 4–5](https://arxiv.org/pdf/1608.00607v3#page=5),
for the product of degree factorials counting stub labellings of each simple realization. -/
public theorem configurationModel_simple_mass {n : ℕ} [NeZero n] (d : Fin n → ℕ) (m : ℕ)
    (size : ∑ i, d i = 2 * m) (A : Fin n → Fin n → ℕ) (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, A i j = d i) (diag : ∀ i, A i i = 0) (simple : ∀ i j, A i j ≤ 1) :
    (univ.filter (fun σ : Matching d ↦ mult σ = A)).card = ∏ i, (d i).factorial ∧
    (undirectedConfigurationModel d m size).val A =
      ((∏ i, (d i).factorial : ℕ) : ℝ≥0∞) / ((∏ j ∈ range m, (2 * j + 1) : ℕ) : ℝ≥0∞) := by
  have num := simple_fiber d A sym row diag simple
  refine ⟨num, ?_⟩
  rw [(configurationModel_support d m size A).2, num]
  have den : Fintype.card (Matching d) = count m := Nat.card_eq_fintype_card.symm.trans
    (pair_count m (H := HalfEdge d) (by
      change Fintype.card (Σ i, Fin (d i)) = _; simp [Fintype.card_sigma, size]))
  rw [den]

end MathlibExt.GraphTheory.UndirectedConfigurationModelWanted
