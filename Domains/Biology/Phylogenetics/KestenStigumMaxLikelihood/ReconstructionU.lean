/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Reconstruction

/-!
# Rooted trees with unary vertices, and ancestral reconstruction on them

A restricted subtree of a phylogeny, rooted at one of its vertices, may have unary vertices
where branches were pruned. `RTreeU` allows them. The Cavender–Farris–Neyman leaf law, the
linear statistic and its second moment extend directly (a unary vertex multiplies the second
moment by `e^{2w}`), and so does the Evans–Kenyon–Peres–Schulman bound
`(∑ Ψ)² ≤ TV · Q(t, Ψ)`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/- A rooted tree whose vertices have one or two children, with leaf labels in `X`. -/
inductive RTreeU (X : Type*) where
  /- A leaf with label `x`. -/
  | leaf : X → RTreeU X
  /- A unary vertex with one child on an edge of length `w`. -/
  | unary : ℝ → RTreeU X → RTreeU X
  /- A binary vertex with children on edges of lengths `a` and `b`. -/
  | node : ℝ → RTreeU X → ℝ → RTreeU X → RTreeU X

namespace RTreeU

variable {X : Type*}

/- The leaves, each with its label, its distance to the root and its number of edges to the
root. -/
def leaves : RTreeU X → List (X × ℝ × ℕ)
  | leaf x => [(x, 0, 0)]
  | unary w t => (leaves t).map (fun p => (p.1, p.2.1 + w, p.2.2 + 1))
  | node a l b r =>
    (leaves l).map (fun p => (p.1, p.2.1 + a, p.2.2 + 1)) ++
      (leaves r).map (fun p => (p.1, p.2.1 + b, p.2.2 + 1))

/- The leaf labels. -/
def labels (t : RTreeU X) : List X := t.leaves.map Prod.fst

/- The edge lengths. -/
def lengths : RTreeU X → List ℝ
  | leaf _ => []
  | unary w t => w :: lengths t
  | node a l b r => a :: b :: (lengths l ++ lengths r)

theorem labels_unary (w : ℝ) (t : RTreeU X) : (unary w t).labels = t.labels := by
  simp [labels, leaves, Function.comp_def]

theorem labels_node (a : ℝ) (l : RTreeU X) (b : ℝ) (r : RTreeU X) :
    (node a l b r).labels = l.labels ++ r.labels := by
  simp [labels, leaves, Function.comp_def]

variable [DecidableEq X]

/- The Cavender–Farris–Neyman leaf law given the root state. -/
noncomputable def law (t : RTreeU X) (c : Bool) : PMF (X → Bool) :=
  match t with
  | leaf _ => PMF.pure fun _ => c
  | unary w s => (edgeStep w c).bind fun b => law s b
  | node a l b' r =>
    (edgeStep a c).bind fun bl =>
    (edgeStep b' c).bind fun br =>
    (law l bl).bind fun fl =>
    (law r br).bind fun fr =>
    PMF.pure fun x => if x ∈ l.labels then fl x else fr x

end RTreeU

open RTreeU

variable {X : Type*} [DecidableEq X]

/- The flow `∑ₓ Ψ(x)` into the leaves. -/
def flowSumU (t : RTreeU X) (Ψ : X → ℝ) : ℝ := (t.leaves.map fun p => Ψ p.1).sum

/- The linear statistic `S(σ) = ∑ₓ Ψ(x) e^{d(x)} σₓ`. -/
noncomputable def linSU (t : RTreeU X) (Ψ : X → ℝ) (σ : X → Bool) : ℝ :=
  (t.leaves.map fun p => Ψ p.1 * Real.exp p.2.1 * spin (σ p.1)).sum

/- The second moment of the linear statistic, by recursion over the tree. -/
noncomputable def QrecU (Ψ : X → ℝ) : RTreeU X → ℝ
  | .leaf x => Ψ x ^ 2
  | .unary w t => Real.exp (2 * w) * QrecU Ψ t
  | .node a l b r =>
      Real.exp (2 * a) * QrecU Ψ l + Real.exp (2 * b) * QrecU Ψ r +
        2 * flowSumU l Ψ * flowSumU r Ψ

omit [DecidableEq X] in
theorem flowSumU_unary (w : ℝ) (t : RTreeU X) (Ψ : X → ℝ) :
    flowSumU (.unary w t) Ψ = flowSumU t Ψ := by
  simp [flowSumU, RTreeU.leaves, Function.comp_def]

omit [DecidableEq X] in
theorem flowSumU_node (a : ℝ) (l : RTreeU X) (b : ℝ) (r : RTreeU X) (Ψ : X → ℝ) :
    flowSumU (.node a l b r) Ψ = flowSumU l Ψ + flowSumU r Ψ := by
  simp [flowSumU, RTreeU.leaves, Function.comp_def]

omit [DecidableEq X] in
theorem linSU_unary (w : ℝ) (t : RTreeU X) (Ψ : X → ℝ) (σ : X → Bool) :
    linSU (.unary w t) Ψ σ = Real.exp w * linSU t Ψ σ := by
  simp only [linSU, RTreeU.leaves, List.map_map, Function.comp_def, Real.exp_add]
  rw [← List.sum_map_mul_left]
  congr 1; exact List.map_congr_left fun p _ => by ring

omit [DecidableEq X] in
theorem linSU_node (a : ℝ) (l : RTreeU X) (b : ℝ) (r : RTreeU X) (Ψ : X → ℝ) (σ : X → Bool) :
    linSU (.node a l b r) Ψ σ = Real.exp a * linSU l Ψ σ + Real.exp b * linSU r Ψ σ := by
  simp only [linSU, RTreeU.leaves, List.map_append, List.map_map, List.sum_append,
    Function.comp_def, Real.exp_add]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  · congr 1; exact List.map_congr_left fun p _ => by ring
  · congr 1; exact List.map_congr_left fun p _ => by ring

omit [DecidableEq X] in
theorem linSU_congr {t : RTreeU X} (Ψ : X → ℝ) {σ σ' : X → Bool}
    (h : ∀ x ∈ t.labels, σ x = σ' x) : linSU t Ψ σ = linSU t Ψ σ' := by
  unfold linSU
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)]

/- Under the leaf law at a binary vertex, the expectation of a product of a function of the
left labels and a function of the right labels factors through the two child laws. -/
theorem pmfExpU_node_mul [Fintype X] {a b : ℝ} {l r : RTreeU X}
    (hnd : (RTreeU.node a l b r).labels.Nodup) (c : Bool) {U V : (X → Bool) → ℝ}
    (hU : ∀ σ σ' : X → Bool, (∀ x ∈ l.labels, σ x = σ' x) → U σ = U σ')
    (hV : ∀ σ σ' : X → Bool, (∀ x ∈ r.labels, σ x = σ' x) → V σ = V σ') :
    pmfExp ((RTreeU.node a l b r).law c) (fun σ => U σ * V σ) =
      (∑ bl, (edgeStep a c bl).toReal * pmfExp (l.law bl) U) *
        (∑ br, (edgeStep b c br).toReal * pmfExp (r.law br) V) := by
  rw [labels_node, List.nodup_append] at hnd
  obtain ⟨-, -, hdisj⟩ := hnd
  have hcU : ∀ fl fr : X → Bool, U (fun x => if x ∈ l.labels then fl x else fr x) = U fl :=
    fun fl fr => hU _ _ fun x hx => by simp [hx]
  have hcV : ∀ fl fr : X → Bool, V (fun x => if x ∈ l.labels then fl x else fr x) = V fr :=
    fun fl fr => hV _ _ fun x hx => by
      have : x ∉ l.labels := fun h => hdisj _ h _ hx rfl
      simp [this]
  simp only [RTreeU.law, pmfExp_bind, pmfExp_pure, hcU, hcV]
  simp only [pmfExp]
  simp only [sum_toReal_mul_left', sum_toReal_mul_right']

theorem pmfExpU_node_left [Fintype X] {a b : ℝ} {l r : RTreeU X}
    (hnd : (RTreeU.node a l b r).labels.Nodup) (c : Bool) {U : (X → Bool) → ℝ}
    (hU : ∀ σ σ' : X → Bool, (∀ x ∈ l.labels, σ x = σ' x) → U σ = U σ') :
    pmfExp ((RTreeU.node a l b r).law c) U =
      ∑ bl, (edgeStep a c bl).toReal * pmfExp (l.law bl) U := by
  have h := pmfExpU_node_mul hnd c (U := U) (V := fun _ => 1) hU (fun _ _ _ => rfl)
  simp only [mul_one, pmfExp_const, sum_toReal_pmf] at h
  exact h

theorem pmfExpU_node_right [Fintype X] {a b : ℝ} {l r : RTreeU X}
    (hnd : (RTreeU.node a l b r).labels.Nodup) (c : Bool) {V : (X → Bool) → ℝ}
    (hV : ∀ σ σ' : X → Bool, (∀ x ∈ r.labels, σ x = σ' x) → V σ = V σ') :
    pmfExp ((RTreeU.node a l b r).law c) V =
      ∑ br, (edgeStep b c br).toReal * pmfExp (r.law br) V := by
  have h := pmfExpU_node_mul hnd c (U := fun _ => 1) (V := V) (fun _ _ _ => rfl) hV
  simp only [one_mul, pmfExp_const, mul_one, sum_toReal_pmf] at h
  exact h

theorem sum_edgeStep_spin {w : ℝ} (hw : 0 ≤ w) (c : Bool) :
    ∑ b, (edgeStep w c b).toReal * spin b = spin c * Real.exp (-w) := by
  have h := pmfExp_edgeStep_spin hw c
  simpa [pmfExp] using h

/- The mean of the linear statistic under root state `c` is `spin(c) ∑ Ψ`. -/
theorem pmfExp_linSU [Fintype X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w)
    (hnd : t.labels.Nodup) (Ψ : X → ℝ) (c : Bool) :
    pmfExp (t.law c) (linSU t Ψ) = spin c * flowSumU t Ψ := by
  induction t generalizing c with
  | leaf x =>
    simp [RTreeU.law, pmfExp_pure, linSU, flowSumU, RTreeU.leaves, mul_comm]
  | unary w s ih =>
    simp only [RTreeU.lengths, List.mem_cons] at ht
    have hw : 0 ≤ w := ht w (Or.inl rfl)
    have hts : ∀ v ∈ s.lengths, 0 ≤ v := fun v hv => ht v (Or.inr hv)
    rw [labels_unary] at hnd
    have hS : linSU (.unary w s) Ψ = fun σ => Real.exp w * linSU s Ψ σ := by
      funext σ; exact linSU_unary w s Ψ σ
    rw [hS, pmfExp_const_mul]
    simp only [RTreeU.law, pmfExp_bind, ih hts hnd, flowSumU_unary]
    rw [show ∑ b, (edgeStep w c b).toReal * (spin b * flowSumU s Ψ) =
        (∑ b, (edgeStep w c b).toReal * spin b) * flowSumU s Ψ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, sum_edgeStep_spin hw]
    have : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (spin c * flowSumU s Ψ) * this
  | node a l b r ihl ihr =>
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ l.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ r.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [labels_node, List.nodup_append] at hnd'
    have hS : linSU (.node a l b r) Ψ =
        fun σ => Real.exp a * linSU l Ψ σ + Real.exp b * linSU r Ψ σ := by
      funext σ; exact linSU_node a l b r Ψ σ
    rw [hS, pmfExp_add, pmfExp_const_mul, pmfExp_const_mul,
      pmfExpU_node_left hnd c (U := linSU l Ψ) (fun σ σ' h => linSU_congr Ψ h),
      pmfExpU_node_right hnd c (V := linSU r Ψ) (fun σ σ' h => linSU_congr Ψ h)]
    simp only [ihl htl hnd'.1, ihr htr hnd'.2.1, flowSumU_node]
    have e1 : ∑ x, (edgeStep a c x).toReal * (spin x * flowSumU l Ψ) =
        spin c * Real.exp (-a) * flowSumU l Ψ := by
      rw [← sum_edgeStep_spin ha, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x, (edgeStep b c x).toReal * (spin x * flowSumU r Ψ) =
        spin c * Real.exp (-b) * flowSumU r Ψ := by
      rw [← sum_edgeStep_spin hb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (spin c * flowSumU l Ψ) * h1 + (spin c * flowSumU r Ψ) * h2

omit [DecidableEq X] in
theorem linSU_sq_leaf (x : X) (Ψ : X → ℝ) (σ : X → Bool) :
    linSU (.leaf x) Ψ σ ^ 2 = Ψ x ^ 2 := by
  simp only [linSU, RTreeU.leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Real.exp_zero, mul_one]
  rw [mul_pow, sq (spin (σ x)), spin_mul_self, mul_one]

/- **The second moment** of the linear statistic is `Q(t, Ψ)`, under either root state. -/
theorem pmfExp_linSU_sq [Fintype X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w)
    (hnd : t.labels.Nodup) (Ψ : X → ℝ) (c : Bool) :
    pmfExp (t.law c) (fun σ => linSU t Ψ σ ^ 2) = QrecU Ψ t := by
  induction t generalizing c with
  | leaf x =>
    simp only [linSU_sq_leaf, QrecU]
    exact pmfExp_const _ _
  | unary w s ih =>
    simp only [RTreeU.lengths, List.mem_cons] at ht
    have hts : ∀ v ∈ s.lengths, 0 ≤ v := fun v hv => ht v (Or.inr hv)
    rw [labels_unary] at hnd
    have hS : (fun σ => linSU (.unary w s) Ψ σ ^ 2) =
        fun σ => Real.exp (2 * w) * linSU s Ψ σ ^ 2 := by
      funext σ
      rw [linSU_unary, mul_pow, show (2 : ℝ) * w = w + w by ring, Real.exp_add, sq]
    rw [hS, pmfExp_const_mul]
    simp only [RTreeU.law, pmfExp_bind, ih hts hnd, sum_toReal_mul_const', QrecU]
  | node a l b r ihl ihr =>
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ l.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ r.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [labels_node, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, -⟩ := hnd'
    have hexp : ∀ σ : X → Bool, linSU (.node a l b r) Ψ σ ^ 2 =
        Real.exp (2 * a) * linSU l Ψ σ ^ 2 + Real.exp (2 * b) * linSU r Ψ σ ^ 2 +
          (2 * Real.exp (a + b)) * (linSU l Ψ σ * linSU r Ψ σ) := by
      intro σ
      rw [linSU_node, show (2 : ℝ) * a = a + a by ring, show (2 : ℝ) * b = b + b by ring,
        Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    have hUl : ∀ (F : ℝ → ℝ) (σ σ' : X → Bool), (∀ x ∈ l.labels, σ x = σ' x) →
        F (linSU l Ψ σ) = F (linSU l Ψ σ') := fun F σ σ' h => by rw [linSU_congr Ψ h]
    have hUr : ∀ (F : ℝ → ℝ) (σ σ' : X → Bool), (∀ x ∈ r.labels, σ x = σ' x) →
        F (linSU r Ψ σ) = F (linSU r Ψ σ') := fun F σ σ' h => by rw [linSU_congr Ψ h]
    simp only [hexp, pmfExp_add, pmfExp_const_mul]
    rw [pmfExpU_node_left hnd c (U := fun σ => linSU l Ψ σ ^ 2) (hUl (· ^ 2)),
      pmfExpU_node_right hnd c (V := fun σ => linSU r Ψ σ ^ 2) (hUr (· ^ 2)),
      pmfExpU_node_mul hnd c (U := linSU l Ψ) (V := linSU r Ψ) (hUl id) (hUr id)]
    simp only [ihl htl hndl, ihr htr hndr, pmfExp_linSU l htl hndl, pmfExp_linSU r htr hndr,
      sum_toReal_mul_const']
    have e1 : ∑ x, (edgeStep a c x).toReal * (spin x * flowSumU l Ψ) =
        spin c * Real.exp (-a) * flowSumU l Ψ := by
      rw [← sum_edgeStep_spin ha, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ x, (edgeStep b c x).toReal * (spin x * flowSumU r Ψ) =
        spin c * Real.exp (-b) * flowSumU r Ψ := by
      rw [← sum_edgeStep_spin hb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    have hspin : spin c * spin c = 1 := spin_mul_self c
    have h1 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
    simp only [QrecU, Real.exp_add]
    have key : 2 * (Real.exp a * Real.exp b) *
        (spin c * Real.exp (-a) * flowSumU l Ψ * (spin c * Real.exp (-b) * flowSumU r Ψ)) =
          2 * flowSumU l Ψ * flowSumU r Ψ := by
      calc _ = 2 * flowSumU l Ψ * flowSumU r Ψ * (spin c * spin c) *
            (Real.exp a * Real.exp (-a)) * (Real.exp b * Real.exp (-b)) := by ring
        _ = _ := by rw [hspin, h1, h2]; ring
    rw [← key]

/- The total variation distance between the leaf laws under the two root states. -/
noncomputable def tvRootU [Fintype X] (t : RTreeU X) : ℝ :=
  (1 / 2) * ∑ σ, |(t.law true σ).toReal - (t.law false σ).toReal|

/- **The Evans–Kenyon–Peres–Schulman bound** for rooted trees with unary vertices:
`(∑ Ψ)² ≤ TV · Q(t, Ψ)`. -/
theorem ekpsU [Fintype X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w) (hnd : t.labels.Nodup)
    (Ψ : X → ℝ) : flowSumU t Ψ ^ 2 ≤ tvRootU t * QrecU Ψ t := by
  set p : (X → Bool) → ℝ := fun σ => (t.law true σ).toReal
  set q : (X → Bool) → ℝ := fun σ => (t.law false σ).toReal
  set S := linSU t Ψ
  have h1 : ∑ σ, (p σ - q σ) * S σ = 2 * flowSumU t Ψ := by
    have hp := pmfExp_linSU t ht hnd Ψ true
    have hq := pmfExp_linSU t ht hnd Ψ false
    simp only [pmfExp] at hp hq
    simp only [sub_mul, Finset.sum_sub_distrib, p, q, S, hp, hq, spin, ite_true,
      Bool.false_eq_true, ite_false]
    ring
  have h2 : ∑ σ, (p σ + q σ) * S σ ^ 2 = 2 * QrecU Ψ t := by
    have hp := pmfExp_linSU_sq t ht hnd Ψ true
    have hq := pmfExp_linSU_sq t ht hnd Ψ false
    simp only [pmfExp] at hp hq
    simp only [add_mul, Finset.sum_add_distrib, p, q, S, hp, hq]
    ring
  have hpq : ∀ σ, |p σ - q σ| ≤ p σ + q σ := fun σ => by
    have : 0 ≤ p σ := ENNReal.toReal_nonneg
    have : 0 ≤ q σ := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hcs := weighted_cauchy_schwarz (fun σ => |p σ - q σ|) (fun σ => |S σ|)
    (fun σ => abs_nonneg _)
  have habs : |2 * flowSumU t Ψ| ≤ ∑ σ, |p σ - q σ| * |S σ| := by
    rw [← h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun σ _ => abs_mul _ _
  have hsq : ∑ σ, |p σ - q σ| * |S σ| ^ 2 ≤ 2 * QrecU Ψ t := by
    rw [← h2]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (hpq σ) (sq_nonneg _)
  have htv : ∑ σ, |p σ - q σ| = 2 * tvRootU t := by
    simp only [tvRootU, p, q]; ring
  have hsum0 : 0 ≤ ∑ σ, |p σ - q σ| := Finset.sum_nonneg fun σ _ => abs_nonneg _
  have key : (2 * flowSumU t Ψ) ^ 2 ≤ (2 * tvRootU t) * (2 * QrecU Ψ t) := by
    calc (2 * flowSumU t Ψ) ^ 2 = |2 * flowSumU t Ψ| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ σ, |p σ - q σ| * |S σ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ σ, |p σ - q σ|) * ∑ σ, |p σ - q σ| * |S σ| ^ 2 := hcs
      _ ≤ (2 * tvRootU t) * (2 * QrecU Ψ t) := by
          rw [htv] at hsum0 ⊢
          exact mul_le_mul_of_nonneg_left hsq hsum0
  nlinarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
