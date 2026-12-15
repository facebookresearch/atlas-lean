/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Moments

/-!
# Ancestral reconstruction: the Evans–Kenyon–Peres–Schulman bound

For a rooted tree with nonnegative branch lengths and distinct labels, and a flow `Ψ ≥ 0` on its
leaves, the linear statistic `S = ∑ₓ Ψ(x) e^{d(x)} σₓ` (`d(x)` the distance of the leaf `x` to the
root) has mean `spin(c) ∑ Ψ` under root state `c` and second moment `Q(t, Ψ)`, given by a
recursion over the tree. By Cauchy–Schwarz, the total variation distance between the leaf laws
under the two root states is at least `(∑ Ψ)² / Q(t, Ψ)` (Roch–Sly, Lemma 2, which they cite from
Evans, Kenyon, Peres and Schulman).
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/-! ### Linearity of expectations -/

section Linearity

variable {α : Type*} [Fintype α]

theorem pmfExp_add (p : PMF α) (f g : α → ℝ) :
    pmfExp p (fun a => f a + g a) = pmfExp p f + pmfExp p g := by
  simp only [pmfExp, mul_add, Finset.sum_add_distrib]

theorem pmfExp_const_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExp p (fun a => c * f a) = c * pmfExp p f := by
  simp only [pmfExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem pmfExp_list_sum {β : Type*} (p : PMF α) (L : List β) (F : β → α → ℝ) :
    pmfExp p (fun a => (L.map fun q => F q a).sum) = (L.map fun q => pmfExp p (F q)).sum := by
  induction L with
  | nil => simp [pmfExp]
  | cons q L ih => simp only [List.map_cons, List.sum_cons, pmfExp_add, ih]

end Linearity

/-! ### Product structure at a node -/

/- Under the leaf law at a node, the expectation of a product of a function of the left
labels and a function of the right labels factors through the two child laws. -/
theorem pmfExp_node_mul [Fintype X] {a b : ℝ} {l r : RTree X}
    (hnd : (rlabels (.node a l b r)).Nodup)
    (c : Bool) {U V : (X → Bool) → ℝ}
    (hU : ∀ σ σ' : X → Bool, (∀ x ∈ rlabels l, σ x = σ' x) → U σ = U σ')
    (hV : ∀ σ σ' : X → Bool, (∀ x ∈ rlabels r, σ x = σ' x) → V σ = V σ') :
    pmfExp (rtreeLeafLaw (.node a l b r) c) (fun σ => U σ * V σ) =
      (∑ bl, (edgeStep a c bl).toReal * pmfExp (rtreeLeafLaw l bl) U) *
        (∑ br, (edgeStep b c br).toReal * pmfExp (rtreeLeafLaw r br) V) := by
  have hnd' := hnd
  rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
  obtain ⟨-, -, hdisj⟩ := hnd'
  have hcU : ∀ fl fr : X → Bool,
      U (fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x) = U fl :=
    fun fl fr => hU _ _ fun x hx => by simp [show x ∈ l.leaves.map Prod.fst from hx]
  have hcV : ∀ fl fr : X → Bool,
      V (fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x) = V fr :=
    fun fl fr => hV _ _ fun x hx => by
      have : x ∉ l.leaves.map Prod.fst := fun h => hdisj _ h _ hx rfl
      simp [this]
  simp only [rtreeLeafLaw, pmfExp_bind, pmfExp_pure, hcU, hcV]
  simp only [pmfExp]
  have inner : ∀ bl br : Bool,
      ∑ fl, ((rtreeLeafLaw l bl) fl).toReal *
          ∑ fr, ((rtreeLeafLaw r br) fr).toReal * (U fl * V fr) =
        (∑ fl, ((rtreeLeafLaw l bl) fl).toReal * U fl) *
          (∑ fr, ((rtreeLeafLaw r br) fr).toReal * V fr) := by
    intro bl br
    simp only [sum_toReal_mul_left', sum_toReal_mul_right']
  simp only [sum_toReal_mul_left', sum_toReal_mul_right']

theorem pmfExp_node_left [Fintype X] {a b : ℝ} {l r : RTree X}
    (hnd : (rlabels (.node a l b r)).Nodup) (c : Bool) {U : (X → Bool) → ℝ}
    (hU : ∀ σ σ' : X → Bool, (∀ x ∈ rlabels l, σ x = σ' x) → U σ = U σ') :
    pmfExp (rtreeLeafLaw (.node a l b r) c) U =
      ∑ bl, (edgeStep a c bl).toReal * pmfExp (rtreeLeafLaw l bl) U := by
  have h := pmfExp_node_mul hnd c (U := U) (V := fun _ => 1) hU (fun _ _ _ => rfl)
  simp only [mul_one, pmfExp_const, sum_toReal_pmf] at h
  exact h

theorem pmfExp_node_right [Fintype X] {a b : ℝ} {l r : RTree X}
    (hnd : (rlabels (.node a l b r)).Nodup) (c : Bool) {V : (X → Bool) → ℝ}
    (hV : ∀ σ σ' : X → Bool, (∀ x ∈ rlabels r, σ x = σ' x) → V σ = V σ') :
    pmfExp (rtreeLeafLaw (.node a l b r) c) V =
      ∑ br, (edgeStep b c br).toReal * pmfExp (rtreeLeafLaw r br) V := by
  have h := pmfExp_node_mul hnd c (U := fun _ => 1) (V := V) (fun _ _ _ => rfl) hV
  simp only [one_mul, pmfExp_const, mul_one, sum_toReal_pmf] at h
  exact h

/-! ### The linear statistic -/

/- The flow `∑ₓ Ψ(x)` into the leaves. -/
def flowSum (t : RTree X) (Ψ : X → ℝ) : ℝ := (t.leaves.map fun p => Ψ p.1).sum

/- The linear statistic `S(σ) = ∑ₓ Ψ(x) e^{d(x)} σₓ`. -/
noncomputable def linS (t : RTree X) (Ψ : X → ℝ) (σ : X → Bool) : ℝ :=
  (t.leaves.map fun p => Ψ p.1 * Real.exp p.2.1 * spin (σ p.1)).sum

/- The second moment of the linear statistic, by recursion over the tree. -/
noncomputable def Qrec (Ψ : X → ℝ) : RTree X → ℝ
  | .leaf x => Ψ x ^ 2
  | .node a l b r =>
      Real.exp (2 * a) * Qrec Ψ l + Real.exp (2 * b) * Qrec Ψ r + 2 * flowSum l Ψ * flowSum r Ψ

omit [DecidableEq X] in
theorem flowSum_node (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) (Ψ : X → ℝ) :
    flowSum (.node a l b r) Ψ = flowSum l Ψ + flowSum r Ψ := by
  simp [flowSum, RTree.leaves, Function.comp_def]

omit [DecidableEq X] in
theorem linS_node (a : ℝ) (l : RTree X) (b : ℝ) (r : RTree X) (Ψ : X → ℝ) (σ : X → Bool) :
    linS (.node a l b r) Ψ σ = Real.exp a * linS l Ψ σ + Real.exp b * linS r Ψ σ := by
  simp only [linS, RTree.leaves, List.map_append, List.map_map, List.sum_append,
    Function.comp_def, Real.exp_add]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  · congr 1; exact List.map_congr_left fun p _ => by ring
  · congr 1; exact List.map_congr_left fun p _ => by ring

omit [DecidableEq X] in
theorem linS_congr {t : RTree X} (Ψ : X → ℝ) {σ σ' : X → Bool}
    (h : ∀ x ∈ rlabels t, σ x = σ' x) : linS t Ψ σ = linS t Ψ σ' := by
  unfold linS
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)]

/- The mean of the linear statistic under root state `c` is `spin(c) ∑ Ψ`. -/
theorem pmfExp_linS [Fintype X] (t : RTree X) (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w)
    (hnd : (rlabels t).Nodup) (Ψ : X → ℝ) (c : Bool) :
    pmfExp (rtreeLeafLaw t c) (linS t Ψ) = spin c * flowSum t Ψ := by
  unfold linS
  rw [pmfExp_list_sum]
  unfold flowSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨x, d, k⟩ := p
  rw [pmfExp_const_mul, pmfExp_rtreeLeafLaw_spin t ht hnd hp c]
  simp only
  rw [mul_comm (spin c), mul_assoc, ← mul_assoc (Real.exp d), ← Real.exp_add]
  simp only [add_neg_cancel, Real.exp_zero, one_mul]
  ring

omit [DecidableEq X] in
theorem linS_sq_leaf (x : X) (Ψ : X → ℝ) (σ : X → Bool) :
    linS (.leaf x) Ψ σ ^ 2 = Ψ x ^ 2 := by
  simp only [linS, RTree.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Real.exp_zero, mul_one]
  rw [mul_pow, sq (spin (σ x)), spin_mul_self, mul_one]

/- **The second moment** of the linear statistic is `Q(t, Ψ)`, under either root state. -/
theorem pmfExp_linS_sq [Fintype X] (t : RTree X) (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w)
    (hnd : (rlabels t).Nodup) (Ψ : X → ℝ) (c : Bool) :
    pmfExp (rtreeLeafLaw t c) (fun σ => linS t Ψ σ ^ 2) = Qrec Ψ t := by
  induction t generalizing c with
  | leaf x =>
    simp only [linS_sq_leaf, Qrec]
    exact pmfExp_const _ _
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ rtreeEdgeLengths l, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ rtreeEdgeLengths r, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, -⟩ := hnd'
    have hexp : ∀ σ : X → Bool, linS (.node a l b r) Ψ σ ^ 2 =
        Real.exp (2 * a) * linS l Ψ σ ^ 2 + Real.exp (2 * b) * linS r Ψ σ ^ 2 +
          (2 * Real.exp (a + b)) * (linS l Ψ σ * linS r Ψ σ) := by
      intro σ
      rw [linS_node, show (2 : ℝ) * a = a + a by ring, show (2 : ℝ) * b = b + b by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    have hUl : ∀ (F : ℝ → ℝ) (σ σ' : X → Bool), (∀ x ∈ rlabels l, σ x = σ' x) →
        F (linS l Ψ σ) = F (linS l Ψ σ') := fun F σ σ' h => by rw [linS_congr Ψ h]
    have hUr : ∀ (F : ℝ → ℝ) (σ σ' : X → Bool), (∀ x ∈ rlabels r, σ x = σ' x) →
        F (linS r Ψ σ) = F (linS r Ψ σ') := fun F σ σ' h => by rw [linS_congr Ψ h]
    simp only [hexp, pmfExp_add, pmfExp_const_mul]
    rw [pmfExp_node_left hnd c (U := fun σ => linS l Ψ σ ^ 2) (hUl (· ^ 2)),
      pmfExp_node_right hnd c (V := fun σ => linS r Ψ σ ^ 2) (hUr (· ^ 2)),
      pmfExp_node_mul hnd c (U := linS l Ψ) (V := linS r Ψ) (hUl id) (hUr id)]
    simp only [ihl htl hndl, ihr htr hndr, pmfExp_linS l htl hndl, pmfExp_linS r htr hndr,
      sum_toReal_mul_const']
    have hel := pmfExp_edgeStep_spin ha c
    have her := pmfExp_edgeStep_spin hb c
    simp only [pmfExp] at hel her
    simp only [sum_toReal_mul_right', hel, her]
    have hspin : spin c * spin c = 1 := spin_mul_self c
    have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    simp only [Qrec, Real.exp_add]
    have key : 2 * (Real.exp a * Real.exp b) *
        (spin c * Real.exp (-a) * flowSum l Ψ * (spin c * Real.exp (-b) * flowSum r Ψ)) =
          2 * flowSum l Ψ * flowSum r Ψ := by
      calc _ = 2 * flowSum l Ψ * flowSum r Ψ * (spin c * spin c) *
            (Real.exp a * Real.exp (-a)) * (Real.exp b * Real.exp (-b)) := by ring
        _ = _ := by rw [hspin, h1, h2]; ring
    rw [← key]

/-! ### The bound -/

/- The total variation distance between the leaf laws under the two root states. -/
noncomputable def tvRoot [Fintype X] (t : RTree X) : ℝ :=
  (1 / 2) * ∑ σ, |(rtreeLeafLaw t true σ).toReal - (rtreeLeafLaw t false σ).toReal|

theorem weighted_cauchy_schwarz {α : Type*} [Fintype α] (w a : α → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * a i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have e1 : ∀ i, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = w i * a i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have e2 : ∀ i, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw i)
  have e3 : ∀ i, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [e1, e2, e3] at h
  exact h

/- **The Evans–Kenyon–Peres–Schulman bound.** For a rooted tree with nonnegative branch lengths
and distinct labels, and any `Ψ`, `(∑ Ψ)² ≤ TV · Q(t, Ψ)`, where `TV` is the total variation
distance between the leaf laws under the two root states. With `∑ Ψ = 1` (a unit flow), the
maximum-likelihood estimate of the root state is correct with probability `(1 + TV)/2 ≥
(1 + 1/Q)/2`. -/
theorem ekps [Fintype X] (t : RTree X) (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w)
    (hnd : (rlabels t).Nodup) (Ψ : X → ℝ) :
    flowSum t Ψ ^ 2 ≤ tvRoot t * Qrec Ψ t := by
  set p : (X → Bool) → ℝ := fun σ => (rtreeLeafLaw t true σ).toReal
  set q : (X → Bool) → ℝ := fun σ => (rtreeLeafLaw t false σ).toReal
  set S := linS t Ψ
  have h1 : ∑ σ, (p σ - q σ) * S σ = 2 * flowSum t Ψ := by
    have hp := pmfExp_linS t ht hnd Ψ true
    have hq := pmfExp_linS t ht hnd Ψ false
    simp only [pmfExp] at hp hq
    simp only [sub_mul, Finset.sum_sub_distrib, p, q, S, hp, hq, spin]
    simp; ring
  have h2 : ∑ σ, (p σ + q σ) * S σ ^ 2 = 2 * Qrec Ψ t := by
    have hp := pmfExp_linS_sq t ht hnd Ψ true
    have hq := pmfExp_linS_sq t ht hnd Ψ false
    simp only [pmfExp] at hp hq
    simp only [add_mul, Finset.sum_add_distrib, p, q, S, hp, hq]
    ring
  have hpq : ∀ σ, |p σ - q σ| ≤ p σ + q σ := fun σ => by
    have : 0 ≤ p σ := ENNReal.toReal_nonneg
    have : 0 ≤ q σ := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hcs := weighted_cauchy_schwarz (fun σ => |p σ - q σ|) (fun σ => |S σ|)
    (fun σ => abs_nonneg _)
  have habs : |2 * flowSum t Ψ| ≤ ∑ σ, |p σ - q σ| * |S σ| := by
    rw [← h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun σ _ => abs_mul _ _
  have hsq : ∑ σ, |p σ - q σ| * |S σ| ^ 2 ≤ 2 * Qrec Ψ t := by
    rw [← h2]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (hpq σ) (sq_nonneg _)
  have htv : ∑ σ, |p σ - q σ| = 2 * tvRoot t := by
    simp only [tvRoot, p, q]; ring
  have hsum0 : 0 ≤ ∑ σ, |p σ - q σ| := Finset.sum_nonneg fun σ _ => abs_nonneg _
  have key : (2 * flowSum t Ψ) ^ 2 ≤ (2 * tvRoot t) * (2 * Qrec Ψ t) := by
    calc (2 * flowSum t Ψ) ^ 2 = |2 * flowSum t Ψ| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ σ, |p σ - q σ| * |S σ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ σ, |p σ - q σ|) * ∑ σ, |p σ - q σ| * |S σ| ^ 2 := hcs
      _ ≤ (2 * tvRoot t) * (2 * Qrec Ψ t) := by
          rw [htv] at hsum0 ⊢
          exact mul_le_mul_of_nonneg_left hsq hsum0
  nlinarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
