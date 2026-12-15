/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Independence

/-!
# The ancestral-state estimate and the correlation of two estimates

For a rooted tree `t`, the maximum-likelihood estimate of the root state from the leaf states is
`ŝ(σ) = sign(P_t[σ | root +] - P_t[σ | root -])`, with ties sent to `0` (a symmetric tie rule;
Roch–Sly send ties to `-1`, which breaks the symmetry `E[ŝ | root c] = spin(c) · const` used in
their Claim 3.2). Flipping every state maps the law under root `c` to the law under root `!c`,
so `E[ŝ | root c] = spin(c) · TV(t)`. For two such trees hanging at distances `d₁`, `d₂` from a
uniform root, `E[ŝ_Y ŝ_Z] = TV(Y) TV(Z) e^{-(d₁ + d₂)}`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution RTreeU

variable {X : Type*} [DecidableEq X]

-- Flip every state.
def flipAll (σ : X → Bool) : X → Bool := fun x => !σ x

omit [DecidableEq X] in
theorem flipAll_flipAll (σ : X → Bool) : flipAll (flipAll σ) = σ := by
  funext x; simp [flipAll]

-- The involution `b ↦ !b`.
def notPerm : Equiv.Perm Bool :=
  Function.Involutive.toPerm (fun b : Bool => !b) fun b => Bool.not_not b

-- The involution flipping every state.
def flipAllPerm : Equiv.Perm (X → Bool) :=
  Function.Involutive.toPerm flipAll fun σ => flipAll_flipAll σ

theorem edgeStep_not {w : ℝ} (hw : 0 ≤ w) (b c : Bool) :
    edgeStep w (!b) (!c) = edgeStep w b c := by
  rw [edgeStep_apply hw, edgeStep_apply hw]
  cases b <;> cases c <;> rfl

/- **Flip symmetry of the law.** Under root state `!c`, the probability of an assignment is its
probability under root state `c` after flipping every state. -/
theorem law_not_apply [Finite X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w) (c : Bool)
    (σ : X → Bool) : t.law (!c) σ = t.law c (flipAll σ) := by
  have := Fintype.ofFinite X
  induction t generalizing c σ with
  | leaf x =>
    simp only [RTreeU.law, PMF.pure_apply]
    congr 1
    apply propext
    constructor
    · intro h; funext y; simp [flipAll, h]
    · intro h; funext y; have := congrFun h y; simp [flipAll] at this; simpa using this
  | unary w s ih =>
    simp only [RTreeU.lengths, List.mem_cons] at ht
    have hw : 0 ≤ w := ht w (Or.inl rfl)
    have hts : ∀ v ∈ s.lengths, 0 ≤ v := fun v hv => ht v (Or.inr hv)
    simp only [RTreeU.law, PMF.bind_apply, tsum_fintype]
    refine Fintype.sum_equiv notPerm _ _ (fun b => ?_)
    dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [← edgeStep_not hw c (!b), Bool.not_not, ← ih hts, Bool.not_not]
  | node a l b r ihl ihr =>
    simp only [RTreeU.lengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ l.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ r.lengths, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    simp only [RTreeU.law, PMF.bind_apply, tsum_fintype, PMF.pure_apply]
    refine Fintype.sum_equiv notPerm _ _ (fun bl => ?_)
    dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [← edgeStep_not ha c (!bl), Bool.not_not]
    congr 1
    refine Fintype.sum_equiv notPerm _ _ (fun br => ?_)
    dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [← edgeStep_not hb c (!br), Bool.not_not]
    congr 1
    refine Fintype.sum_equiv flipAllPerm _ _ (fun fl => ?_)
    dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [ihl htl bl, flipAll_flipAll]
    congr 1
    refine Fintype.sum_equiv flipAllPerm _ _ (fun fr => ?_)
    dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
    rw [ihr htr br, flipAll_flipAll]
    congr 1
    congr 1
    apply propext
    constructor
    · intro h; funext x; have := congrFun h x
      by_cases hx : x ∈ l.labels <;> simp [flipAll, hx] at this ⊢ <;> simp [this]
    · intro h; funext x; have := congrFun h x
      by_cases hx : x ∈ l.labels <;> simp [flipAll, hx] at this ⊢ <;> simpa using this

/-! ### Total variation and the EKPS bound for the leaf marginals -/

theorem pmfExp_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α) (π : α → β) (f : β → ℝ) :
    pmfExp (p.map π) f = pmfExp p (f ∘ π) := by
  classical
  rw [PMF.map, pmfExp_bind]
  simp only [Function.comp_apply, pmfExp_pure]
  rfl

-- The total variation distance between two laws on a finite set.
noncomputable def tvPair {α : Type*} [Fintype α] (μ ν : PMF α) : ℝ :=
  (1 / 2) * ∑ a, |(μ a).toReal - (ν a).toReal|

theorem tvPair_nonneg {α : Type*} [Fintype α] (μ ν : PMF α) : 0 ≤ tvPair μ ν :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/- **The EKPS inequality** for two laws: if a statistic `S` has means differing by `2F` and
second moments summing to `2Q`, then `F² ≤ TV · Q`. -/
theorem sq_le_tvPair_mul {α : Type*} [Fintype α] (μ ν : PMF α) (S : α → ℝ) (F Q : ℝ)
    (h1 : pmfExp μ S - pmfExp ν S = 2 * F)
    (h2 : pmfExp μ (fun a => S a ^ 2) + pmfExp ν (fun a => S a ^ 2) = 2 * Q) :
    F ^ 2 ≤ tvPair μ ν * Q := by
  set p : α → ℝ := fun a => (μ a).toReal
  set q : α → ℝ := fun a => (ν a).toReal
  have h1' : ∑ a, (p a - q a) * S a = 2 * F := by
    simp only [pmfExp] at h1
    simp only [sub_mul, Finset.sum_sub_distrib, p, q, h1]
  have h2' : ∑ a, (p a + q a) * S a ^ 2 = 2 * Q := by
    simp only [pmfExp] at h2
    simp only [add_mul, Finset.sum_add_distrib, p, q, h2]
  have hpq : ∀ a, |p a - q a| ≤ p a + q a := fun a => by
    have : 0 ≤ p a := ENNReal.toReal_nonneg
    have : 0 ≤ q a := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hcs := weighted_cauchy_schwarz (fun a => |p a - q a|) (fun a => |S a|)
    (fun a => abs_nonneg _)
  have habs : |2 * F| ≤ ∑ a, |p a - q a| * |S a| := by
    rw [← h1']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun a _ => abs_mul _ _
  have hsq : ∑ a, |p a - q a| * |S a| ^ 2 ≤ 2 * Q := by
    rw [← h2']
    refine Finset.sum_le_sum fun a _ => ?_
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (hpq a) (sq_nonneg _)
  have htv : ∑ a, |p a - q a| = 2 * tvPair μ ν := by simp only [tvPair, p, q]; ring
  have hsum0 : 0 ≤ ∑ a, |p a - q a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have key : (2 * F) ^ 2 ≤ (2 * tvPair μ ν) * (2 * Q) := by
    calc (2 * F) ^ 2 = |2 * F| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ a, |p a - q a| * |S a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ (∑ a, |p a - q a|) * ∑ a, |p a - q a| * |S a| ^ 2 := hcs
      _ ≤ (2 * tvPair μ ν) * (2 * Q) := by
          rw [htv] at hsum0 ⊢
          exact mul_le_mul_of_nonneg_left hsq hsum0
  nlinarith

variable [Fintype X]

-- The law of the leaf states of `t` alone (the other coordinates set to `false`).
noncomputable def margU (t : RTreeU X) (c : Bool) : PMF (X → Bool) :=
  (t.law c).map (projS t.labels.toFinset)

-- The total variation distance between the leaf-state laws under the two root states.
noncomputable def tvMargU (t : RTreeU X) : ℝ := tvPair (margU t true) (margU t false)

omit [Fintype X] in
theorem projS_projS (S : Finset X) (σ : X → Bool) : projS S (projS S σ) = projS S σ := by
  funext x; by_cases hx : x ∈ S <;> simp [projS, hx]

omit [Fintype X] in
theorem projS_eq_of_agree {S : Finset X} {σ σ' : X → Bool} (h : ∀ x ∈ S, σ x = σ' x) :
    projS S σ = projS S σ' := by
  funext x; by_cases hx : x ∈ S <;> simp [projS, hx, h x]

theorem pmfExp_margU (t : RTreeU X) (c : Bool) {f : (X → Bool) → ℝ}
    (hf : ∀ σ σ' : X → Bool, (∀ x ∈ t.labels, σ x = σ' x) → f σ = f σ') :
    pmfExp (margU t c) f = pmfExp (t.law c) f := by
  rw [margU, pmfExp_map]
  congr 1
  funext σ
  exact hf _ _ fun x hx => by simp [projS, List.mem_toFinset.mpr hx]

/- **EKPS for the leaf-state laws.** -/
theorem ekpsMargU (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w) (hnd : t.labels.Nodup)
    (Ψ : X → ℝ) : flowSumU t Ψ ^ 2 ≤ tvMargU t * QrecU Ψ t := by
  have hdep : ∀ σ σ' : X → Bool, (∀ x ∈ t.labels, σ x = σ' x) → linSU t Ψ σ = linSU t Ψ σ' :=
    fun σ σ' h => linSU_congr Ψ h
  have hdep2 : ∀ σ σ' : X → Bool, (∀ x ∈ t.labels, σ x = σ' x) →
      linSU t Ψ σ ^ 2 = linSU t Ψ σ' ^ 2 := fun σ σ' h => by rw [linSU_congr Ψ h]
  refine sq_le_tvPair_mul _ _ (linSU t Ψ) _ _ ?_ ?_
  · rw [pmfExp_margU t true hdep, pmfExp_margU t false hdep, pmfExp_linSU t ht hnd,
      pmfExp_linSU t ht hnd]
    simp [spin]; ring
  · rw [pmfExp_margU t true hdep2, pmfExp_margU t false hdep2, pmfExp_linSU_sq t ht hnd,
      pmfExp_linSU_sq t ht hnd]
    ring

/-! ### The ancestral-state estimate -/

omit [Fintype X] in
theorem flipS_projS (S : Finset X) (τ : X → Bool) :
    flipS S (projS S τ) = projS S (flipAll τ) := by
  funext x; by_cases hx : x ∈ S <;> simp [flipS, projS, flipAll, hx]

omit [Fintype X] in
theorem projS_flipS (S : Finset X) (τ : X → Bool) :
    projS S (flipS S τ) = flipS S (projS S τ) := by
  funext x; by_cases hx : x ∈ S <;> simp [flipS, projS, hx]

omit [Fintype X] in
theorem margU_not_apply [Finite X] (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w) (c : Bool)
    (σ : X → Bool) : margU t (!c) σ = margU t c (flipS t.labels.toFinset σ) := by
  have := Fintype.ofFinite X
  simp only [margU, PMF.map_apply, tsum_fintype]
  refine Fintype.sum_equiv flipAllPerm _ _ (fun τ => ?_)
  dsimp only [notPerm, flipAllPerm, Function.Involutive.toPerm, Equiv.coe_fn_mk]
  rw [law_not_apply t ht]
  congr 1
  apply propext
  constructor
  · intro h; rw [h, flipS_projS]
  · intro h
    rw [← flipS_projS] at h
    have := congrArg (flipS t.labels.toFinset) h
    rwa [flipS_flipS, flipS_flipS] at this

omit [Fintype X] in
theorem margU_eq_zero_of_ne [Finite X] (t : RTreeU X) (c : Bool) {σ : X → Bool}
    (h : projS t.labels.toFinset σ ≠ σ) : margU t c σ = 0 := by
  have := Fintype.ofFinite X
  simp only [margU, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [ite_eq_right]
  intro hστ
  exact absurd (by rw [hστ, projS_projS]) h

-- The sign of a real number, `0` at `0`.
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, h.not_gt, neg_pos.mpr h]
  · simp [h]
  · simp [h, neg_neg_iff_pos.mpr h, not_lt.mpr (neg_nonpos.mpr h.le)]

theorem mul_sgn_eq_abs (x : ℝ) : x * sgn x = |x| := by
  unfold sgn
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, h.not_gt, abs_of_neg h]
  · simp [h]
  · simp [h, abs_of_pos h]

/- The maximum-likelihood estimate of the root state from the leaf states, `±1`, with ties
sent to `0`. -/
noncomputable def sHat (t : RTreeU X) (σ : X → Bool) : ℝ :=
  sgn ((margU t true (projS t.labels.toFinset σ)).toReal -
    (margU t false (projS t.labels.toFinset σ)).toReal)

omit [Fintype X] in
theorem sHat_congr (t : RTreeU X) {σ σ' : X → Bool} (h : ∀ x ∈ t.labels, σ x = σ' x) :
    sHat t σ = sHat t σ' := by
  unfold sHat
  rw [projS_eq_of_agree (fun x hx => h x (List.mem_toFinset.mp hx))]

/- **The estimate is unbiased up to its accuracy:** `E[ŝ | root c] = spin(c) · TV`. -/
theorem pmfExp_sHat (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w) (c : Bool) :
    pmfExp (t.law c) (sHat t) = spin c * tvMargU t := by
  set L := t.labels.toFinset
  set P : (X → Bool) → ℝ := fun σ => (margU t true σ).toReal
  set M : (X → Bool) → ℝ := fun σ => (margU t false σ).toReal
  have hdep : ∀ σ σ' : X → Bool, (∀ x ∈ t.labels, σ x = σ' x) → sHat t σ = sHat t σ' :=
    fun σ σ' h => sHat_congr t h
  have hPflip : ∀ σ, P (flipS L σ) = M σ := fun σ => by
    simp only [P, M]; rw [← margU_not_apply t ht true]; rfl
  have hMflip : ∀ σ, M (flipS L σ) = P σ := fun σ => by
    simp only [P, M]; rw [← margU_not_apply t ht false]; rfl
  have hg : ∀ σ, sHat t (flipS L σ) = -sHat t σ := fun σ => by
    simp only [sHat]
    rw [projS_flipS]
    change sgn (P (flipS L (projS L σ)) - M (flipS L (projS L σ))) =
      -sgn (P (projS L σ) - M (projS L σ))
    rw [hPflip, hMflip, ← sgn_neg, neg_sub]
  have hsum : pmfExp (margU t true) (sHat t) + pmfExp (margU t false) (sHat t) = 0 := by
    have e : ∑ σ, (P σ + M σ) * sHat t σ = -∑ σ, (P σ + M σ) * sHat t σ := by
      calc ∑ σ, (P σ + M σ) * sHat t σ
          = ∑ σ, (P (flipS L σ) + M (flipS L σ)) * sHat t (flipS L σ) :=
            (Fintype.sum_equiv (Function.Involutive.toPerm (flipS L)
              fun σ => flipS_flipS L σ) _ _ (fun σ => by
                simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk])).symm
        _ = -∑ σ, (P σ + M σ) * sHat t σ := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun σ _ => by rw [hPflip, hMflip, hg]; ring
    simp only [pmfExp, ← Finset.sum_add_distrib, ← add_mul]
    linarith
  have hdiff : pmfExp (margU t true) (sHat t) - pmfExp (margU t false) (sHat t) =
      2 * tvMargU t := by
    simp only [pmfExp, ← Finset.sum_sub_distrib, ← sub_mul, tvMargU, tvPair]
    rw [show (2 : ℝ) * (1 / 2 * ∑ σ, |(margU t true σ).toReal - (margU t false σ).toReal|) =
      ∑ σ, |(margU t true σ).toReal - (margU t false σ).toReal| by ring]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : projS L σ = σ
    · simp only [sHat]; rw [hσ]; exact mul_sgn_eq_abs _
    · rw [margU_eq_zero_of_ne t true hσ, margU_eq_zero_of_ne t false hσ]; simp
  rw [← pmfExp_margU t c hdep]
  cases c <;> simp only [spin, Bool.false_eq_true, ite_false, ite_true] <;> linarith

/- **Correlation of two estimates.** For trees `Y`, `Z` hanging at distances `d₁`, `d₂` below a
uniform root, `E[ŝ_Y ŝ_Z] = TV(Y) TV(Z) e^{-(d₁ + d₂)}`. -/
theorem pmfExp_sHat_mul (Y Z : RTreeU X) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hY : ∀ w ∈ Y.lengths, 0 ≤ w) (hZ : ∀ w ∈ Z.lengths, 0 ≤ w)
    (hnd : (RTreeU.node d₁ Y d₂ Z).labels.Nodup) :
    pmfExp ((boolPMF (1 / 2)).bind (RTreeU.node d₁ Y d₂ Z).law)
        (fun σ => sHat Y σ * sHat Z σ) =
      tvMargU Y * tvMargU Z * Real.exp (-(d₁ + d₂)) := by
  rw [pmfExp_bind]
  simp only [pmfExpU_node_mul hnd _ (fun σ σ' h => sHat_congr Y h)
    (fun σ σ' h => sHat_congr Z h), pmfExp_sHat Y hY, pmfExp_sHat Z hZ, boolPMF_half_toReal]
  have e1 : ∀ c, ∑ bl, (edgeStep d₁ c bl).toReal * (spin bl * tvMargU Y) =
      spin c * Real.exp (-d₁) * tvMargU Y := fun c => by
    rw [← sum_edgeStep_spin hd₁, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∀ c, ∑ br, (edgeStep d₂ c br).toReal * (spin br * tvMargU Z) =
      spin c * Real.exp (-d₂) * tvMargU Z := fun c => by
    rw [← sum_edgeStep_spin hd₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1, e2]
  rw [Fintype.sum_bool]
  simp only [spin, ite_true, Bool.false_eq_true, ite_false, neg_add, Real.exp_add]
  ring

/- **Ancestral reconstruction on locally dense trees below the Kesten–Stigum threshold**
(Roch–Sly, Claim 3.1, with local density; the constant is derived here). Under the hypotheses of
`exists_unitFlow_QrecU_le`, the total variation distance between the leaf-state laws under the
two root states is at least `1 / (1 + ρ q / (1 - q))`. -/
theorem one_le_tvMargU_mul {ℓ ℘ : ℕ} (hℓ : 1 ≤ ℓ) (h℘ : ℘ < 2 ^ ℓ) {g s : ℝ}
    (hs : 1 ≤ s) (hgs : Real.exp (2 * g) < s) (hsρ : s ^ ℓ ≤ ((2 ^ ℓ - ℘ : ℕ) : ℝ))
    (t : RTreeU X) (ht : ∀ w ∈ t.lengths, 0 ≤ w ∧ w ≤ g) (hnd : t.labels.Nodup)
    (hD : LocDense ℓ ℘ t) :
    1 ≤ tvMargU t * (1 + ((2 ^ ℓ - ℘ : ℕ) : ℝ) * (Real.exp (2 * g) / s) /
      (1 - Real.exp (2 * g) / s)) := by
  obtain ⟨Ψ, hF, hQ⟩ := exists_unitFlow_QrecU_le hℓ h℘ hs hgs hsρ t ht hnd hD
  have hekps := ekpsMargU t (fun w hw => (ht w hw).1) hnd Ψ
  rw [hF] at hekps
  calc (1 : ℝ) = 1 ^ 2 := by norm_num
    _ ≤ tvMargU t * QrecU Ψ t := hekps
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (tvPair_nonneg _ _)

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
