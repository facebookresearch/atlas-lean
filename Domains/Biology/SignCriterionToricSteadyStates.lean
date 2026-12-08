/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ToricSteadyStates
public import Domains.Biology.ElementaryModes
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Sign criterion for multistationarity of networks with toric steady states

For a finite mass-action network whose complexes have a partition satisfying
Condition 3.1 for every positive rate vector, with toric exponent matrix `A` and
compatibility matrix `Z`, `exists_multistationarity_iff_sign_witness` shows that
multistationarity with respect to `ker Zᵀ` for some rates holds exactly when
`im Aᵀ` and `ker Zᵀ` contain nonzero vectors with identical coordinate signs,
and gives the explicit witnesses in both directions.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi,
"Chemical Reaction Systems with Toric Steady States", Bulletin of Mathematical Biology
74 (2012), 1027–1065, doi:10.1007/s11538-011-9685-x; arXiv:1102.1590,
Section 5, Proposition 5.2 and Theorem 5.5, equations (5.8)–(5.11).
-/

@[expose] public section

namespace WantedExt.Biology.SignCriterionToricSteadyStatesWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

/-- Complex-pair rates obtained by summing the rates of the network's reactions with those
endpoints; absent reactions have rate zero. -/
noncomputable def complexPairRates {s r m : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (k : Fin r → ℝ) : Fin m → Fin m → ℝ := by
  classical
  exact fun c c' => ∑ j, if G.src j = y c ∧ G.prod j = y c' then k j else 0

/-- The stoichiometric matrix, with reaction displacement vectors as columns. -/
def stoichiometricMatrix {s r : ℕ} (G : ReactionNetwork (Fin s) (Fin r)) :
    Matrix (Fin s) (Fin r) ℝ :=
  fun i j => (G.prod j i : ℝ) - G.src j i

/-- Positive rates `k` and two distinct positive steady states `x₁ ≠ x₂` of the mass-action
system with rates `k`, with `x₁ - x₂ ∈ ker Zᵀ`. -/
def IsMultistationarityWitness {s r q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (Z : Matrix (Fin s) (Fin q) ℤ) (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ) : Prop :=
  (∀ j, 0 < k j) ∧ (∀ i, 0 < x₁ i) ∧ (∀ i, 0 < x₂ i) ∧ x₁ ≠ x₂ ∧
    G.massActionField k x₁ = 0 ∧ G.massActionField k x₂ = 0 ∧
    x₁ - x₂ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker

/-- Nonzero vectors in `im Aᵀ` and `ker Zᵀ` with equal coordinate signs, including zeros. -/
def IsSignWitness {s w q : ℕ} (A : Matrix (Fin w) (Fin s) ℤ)
    (Z : Matrix (Fin s) (Fin q) ℤ) (α σ : Fin s → ℝ) : Prop :=
  α ≠ 0 ∧ σ ≠ 0 ∧ α ∈ (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range ∧
    σ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker ∧
    ∀ i, SignType.sign (α i) = SignType.sign (σ i)

/-- The first concentration vector: `x₁ᵢ = σᵢ / (e^{αᵢ} - 1)` where `αᵢ ≠ 0`, and `x₁ᵢ = aᵢ`
where `αᵢ = 0`. -/
noncomputable def firstState {s : ℕ} (α σ a : Fin s → ℝ) : Fin s → ℝ :=
  fun i => if α i = 0 then a i else σ i / (Real.exp (α i) - 1)

/-- `eᵗ - 1` has the sign of `t`. -/
private theorem sign_exp_sub_one (t : ℝ) :
    SignType.sign (Real.exp t - 1) = SignType.sign t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 : Real.exp t < 1 := by
      have h := (Real.exp_lt_exp).mpr ht
      rwa [Real.exp_zero] at h
    rw [sign_neg (sub_neg.mpr h1), sign_neg ht]
  · rw [ht, Real.exp_zero, sub_self]
  · rw [sign_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)), sign_pos ht]

/-- `eᵗ - 1 ≠ 0` for `t ≠ 0`. -/
private theorem exp_sub_one_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.exp t - 1 ≠ 0 := by
  intro h
  exact ht ((Real.exp_eq_one_iff t).mp (sub_eq_zero.mp h))

/-- `e^{log u - log v} = u / v` for positive `u, v`. -/
private theorem exp_log_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.exp (Real.log u - Real.log v) = u / v := by
  rw [Real.exp_sub, Real.exp_log hu, Real.exp_log hv]

/-- The logarithm of a concentration monomial. -/
private theorem log_prod_pow {s : ℕ} {x : Fin s → ℝ} (hx : ∀ i, 0 < x i)
    (p : Fin s → ℕ) :
    Real.log (∏ i, x i ^ p i) = ∑ i, (p i : ℝ) * Real.log (x i) := by
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin s)), x i ^ p i ≠ 0 :=
    fun i _ => (pow_pos (hx i) _).ne'
  rw [Real.log_prod hp]
  simp only [Real.log_pow]

/-- Kernel membership as equal ratios on each Condition 3.1 block. This is the statement of
`WantedExt.Biology.Biophysics.ToricSteadyStatesWanted.mem_ker_iff_ratios`
(`Domains/Biology/Dynamics/ToricSteadyStates.lean`), which is `private` there, specialized to
`Fin` types. -/
private theorem mem_ker_iff_ratios {s r m d : ℕ} {G : ReactionNetwork (Fin s) (Fin r)}
    {y : Fin m → Fin s → ℕ} {k : Fin r → ℝ}
    (b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))))
    {part : Fin m → Fin d}
    (h31 : Condition31 y (complexPairRates G y k) b part) (w : Fin m → ℝ) :
    w ∈ LinearMap.ker (sigmaMap y (complexPairRates G y k)) ↔
      ∀ i c c', part c = i → part c' = i →
        w c / (b i : Fin m → ℝ) c = w c' / (b i : Fin m → ℝ) c' := by
  classical
  have hsurj : Function.Surjective part := by
    intro i
    by_contra hi
    apply b.ne_zero i
    apply Subtype.ext
    funext c
    exact not_ne_iff.mp (fun hc => hi ⟨c, (h31 i c).mp hc⟩)
  have hsum (a : Fin d → ℝ) (c : Fin m) :
      (↑(∑ i, a i • b i) : Fin m → ℝ) c = a (part c) * (b (part c) : Fin m → ℝ) c := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_single (part c)
    · intro i _ hi
      rw [not_ne_iff.mp (fun h => hi ((h31 i c).mp h).symm), mul_zero]
    · simp
  constructor
  · intro hw i c c' hc hc'
    let z : LinearMap.ker (sigmaMap y (complexPairRates G y k)) := ⟨w, hw⟩
    have hw' (d : Fin m) (hd : part d = i) : w d = b.repr z i * (b i : Fin m → ℝ) d := by
      simpa only [b.sum_repr, hd, z] using hsum (b.repr z) d
    rw [hw' c hc, hw' c' hc', mul_div_cancel_right₀ _ ((h31 i c).mpr hc),
      mul_div_cancel_right₀ _ ((h31 i c').mpr hc')]
  · intro hrat
    let r := Function.surjInv hsurj
    have hr (i : Fin d) : part (r i) = i := Function.rightInverse_surjInv hsurj i
    let a : Fin d → ℝ := fun i => w (r i) / (b i : Fin m → ℝ) (r i)
    have heq : (↑(∑ i, a i • b i) : Fin m → ℝ) = w := by
      funext c
      rw [hsum]
      dsimp only [a]
      rw [← hrat (part c) c (r (part c)) rfl (hr (part c))]
      exact div_mul_cancel₀ _ ((h31 (part c) c).mpr rfl)
    rw [← heq]
    exact (∑ i, a i • b i).property

/-- The reaction-based mass-action field equals the complex-based one with complex-pair rates. -/
private theorem massAction_transfer {s r m : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (k : Fin r → ℝ) (x : Fin s → ℝ) :
    G.massActionField k x = massActionField y (complexPairRates G y k) x := by
  funext t
  have hκ : ∀ c c', complexPairRates G y k c c' =
      ∑ j, (if G.src j = y c ∧ G.prod j = y c' then k j else 0) := fun c c' => rfl
  have hper : ∀ j : Fin r, k j * (∏ s', x s' ^ G.src j s') * ((G.prod j t : ℝ) - G.src j t) =
      ∑ c, ∑ c', ((if G.src j = y c ∧ G.prod j = y c' then k j else 0) *
        (∏ s', x s' ^ y c s')) * ((y c' t : ℝ) - y c t) := by
    intro j
    obtain ⟨c₁, hc₁⟩ : ∃ c, y c = G.src j := by
      have hmem : G.src j ∈ G.complexes := Or.inl (Set.mem_range_self j)
      rw [← hcomplexes] at hmem
      exact hmem
    obtain ⟨c₂, hc₂⟩ : ∃ c, y c = G.prod j := by
      have hmem : G.prod j ∈ G.complexes := Or.inr (Set.mem_range_self j)
      rw [← hcomplexes] at hmem
      exact hmem
    have huniq₁ : ∀ c : Fin m, y c = G.src j → c = c₁ :=
      fun c h => hy (h.trans hc₁.symm)
    have huniq₂ : ∀ c' : Fin m, y c' = G.prod j → c' = c₂ :=
      fun c' h => hy (h.trans hc₂.symm)
    rw [Finset.sum_eq_single c₁]
    · rw [Finset.sum_eq_single c₂]
      · rw [ite_eq_left ⟨hc₁.symm, hc₂.symm⟩, hc₁, hc₂]
      · intro c' _ hne
        have hnP : ¬ (G.src j = y c₁ ∧ G.prod j = y c') :=
          fun hcon => hne (huniq₂ c' hcon.2.symm)
        rw [ite_eq_right hnP]
        simp
      · simp
    · intro c _ hne
      refine Finset.sum_eq_zero fun c' _ => ?_
      have hnP : ¬ (G.src j = y c ∧ G.prod j = y c') :=
        fun hcon => hne (huniq₁ c hcon.1.symm)
      rw [ite_eq_right hnP]
      simp
    · simp
  have hswap : ∀ F : Fin r → Fin m → Fin m → ℝ,
      (∑ j, ∑ c, ∑ c', F j c c') = ∑ c, ∑ c', ∑ j, F j c c' := by
    intro F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    exact Finset.sum_comm
  simp only [ReactionNetwork.massActionField, massActionField, hκ, Finset.sum_mul, hper]
  exact hswap _

/-- A vector orthogonal to `ker A` lies in the row space `im Aᵀ`. -/
private theorem mem_im_transpose {s w : ℕ} (A : Matrix (Fin w) (Fin s) ℤ)
    (α : Fin s → ℝ)
    (horth : ∀ v : Fin s → ℝ, (Matrix.mulVecLin (fun j i => (A j i : ℝ))) v = 0 →
      ∑ i, α i * v i = 0) :
    α ∈ (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range := by
  classical
  let M : Matrix (Fin w) (Fin s) ℝ := fun j i => (A j i : ℝ)
  let φ := M.mulVecLin
  have hann : (dotProductBilin ℝ ℝ α) ∈ φ.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    change ∑ i, α i * v i = 0
    exact horth v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
  obtain ⟨g, hg⟩ := hann
  let u : Fin w → ℝ := fun w => g (Pi.single w 1)
  refine LinearMap.mem_range.mpr ⟨u, ?_⟩
  funext i
  have hgs := LinearMap.congr_fun hg (Pi.single i 1)
  change g (Matrix.mulVec M (Pi.single i 1)) = dotProduct α (Pi.single i 1) at hgs
  rw [Matrix.mulVec_single_one, dotProduct_single_one] at hgs
  have hsum : (∑ w, Pi.single w (M.col i w)) = M.col i := Finset.univ_sum_single (M.col i)
  have hgu : g (M.col i) = ∑ w, (A w i : ℝ) * u w := by
    rw [← hsum, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    have hw : Pi.single w (M.col i w) = M.col i w • Pi.single w (1 : ℝ) := by
      ext k
      by_cases hk : k = w <;> simp [hk]
    rw [hw, map_smul, smul_eq_mul]
    have hcol : M.col i w = (A w i : ℝ) := rfl
    have hu : u w = g (Pi.single w 1) := rfl
    rw [hcol, hu]
  have hLHS : (Matrix.mulVecLin (fun i j => (A j i : ℝ)) u) i = ∑ w, (A w i : ℝ) * u w := rfl
  rw [hLHS, ← hgu]
  exact hgs

/-- Explicit multistationarity witnesses from a sign witness and a positive flux vector. -/
private theorem mult_of_sign {s r m d w q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (part : Fin m → Fin d)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (A : Matrix (Fin w) (Fin s) ℤ)
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i})
    (Z : Matrix (Fin s) (Fin q) ℤ)
    {α σ : Fin s → ℝ} (hsign : IsSignWitness A Z α σ)
    {a : Fin s → ℝ} (ha : ∀ i, α i = 0 → 0 < a i)
    {v : Fin r → ℝ}
    (hv_mem : v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ)
    (hv_pos : ∀ j, 0 < v j) :
    let x₁ := firstState α σ a
    let x₂ := fun i => x₁ i * Real.exp (α i)
    let k := fun j => v j / (∏ i, x₁ i ^ G.src j i)
    IsMultistationarityWitness G Z k x₁ x₂ ∧ x₂ - x₁ = σ ∧
      ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i := by
  intro x₁ x₂ k
  have hx₁_if : ∀ i, x₁ i = (if α i = 0 then a i else σ i / (Real.exp (α i) - 1)) :=
    fun i => rfl
  have hx₂_if : ∀ i, x₂ i = x₁ i * Real.exp (α i) := fun i => rfl
  have hk_if : ∀ j, k j = v j / (∏ i, x₁ i ^ G.src j i) := fun j => rfl
  obtain ⟨_, hσ0, hαim, hσker, hsign_eq⟩ := hsign
  have hx₁ : ∀ i, 0 < x₁ i := by
    intro i
    rw [hx₁_if]
    by_cases hαi : α i = 0
    · rw [ite_eq_left hαi]
      exact ha i hαi
    · rw [ite_eq_right hαi]
      rcases lt_trichotomy (α i) 0 with h | h | h
      · have hσi : σ i < 0 := sign_eq_neg_one_iff.mp (by rw [← hsign_eq i, sign_neg h])
        have hei : Real.exp (α i) - 1 < 0 := by
          have h1 : Real.exp (α i) < 1 := by
            have h := (Real.exp_lt_exp).mpr h
            rwa [Real.exp_zero] at h
          exact sub_neg.mpr h1
        exact div_pos_of_neg_of_neg hσi hei
      · exact absurd h hαi
      · have hσi : 0 < σ i := sign_eq_one_iff.mp (by rw [← hsign_eq i, sign_pos h])
        have hei : 0 < Real.exp (α i) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr h)
        exact div_pos hσi hei
  have hφ : ∀ j, 0 < ∏ i, x₁ i ^ G.src j i :=
    fun j => Finset.prod_pos fun i _ => pow_pos (hx₁ i) _
  have hφne : ∀ j, (∏ i, x₁ i ^ G.src j i) ≠ 0 := fun j => (hφ j).ne'
  have hk : ∀ j, 0 < k j := fun j => by rw [hk_if]; exact div_pos (hv_pos j) (hφ j)
  have hx₂ : ∀ i, 0 < x₂ i := fun i => by rw [hx₂_if]; exact mul_pos (hx₁ i) (Real.exp_pos _)
  have hdiff : x₂ - x₁ = σ := by
    funext i
    have hσi0 : α i = 0 → σ i = 0 := by
      intro h0
      have hsq := hsign_eq i
      rw [h0, sign_zero] at hsq
      exact sign_eq_zero_iff.mp hsq.symm
    by_cases hαi : α i = 0
    · have hx₁i : x₁ i = a i := by rw [hx₁_if, ite_eq_left hαi]
      have hx₂i : x₂ i = a i := by rw [hx₂_if, hx₁i, hαi, Real.exp_zero, mul_one]
      rw [Pi.sub_apply, hx₂i, hx₁i, sub_self]
      exact (hσi0 hαi).symm
    · rw [Pi.sub_apply, hx₂_if, hx₁_if, ite_eq_right hαi]
      have hne : Real.exp (α i) - 1 ≠ 0 := exp_sub_one_ne_zero hαi
      have hfac : σ i / (Real.exp (α i) - 1) * Real.exp (α i) - σ i / (Real.exp (α i) - 1) =
          σ i / (Real.exp (α i) - 1) * (Real.exp (α i) - 1) := by ring
      rw [hfac, div_mul_cancel₀ _ hne]
  have hne : x₁ ≠ x₂ := by
    intro h
    apply hσ0
    have h0 : x₂ - x₁ = 0 := by rw [h, sub_self]
    rw [← hdiff]
    exact h0
  have hN : Matrix.mulVec (stoichiometricMatrix G) v = 0 := hv_mem.1
  have hss₁ : G.massActionField k x₁ = 0 := by
    funext t
    have hterm : ∀ j : Fin r, k j * (∏ i, x₁ i ^ G.src j i) *
        ((G.prod j t : ℝ) - G.src j t) = v j * ((G.prod j t : ℝ) - G.src j t) := by
      intro j
      rw [hk_if, div_mul_cancel₀ _ (hφne j)]
    have hfield : G.massActionField k x₁ t = Matrix.mulVec (stoichiometricMatrix G) v t := by
      have hNt : Matrix.mulVec (stoichiometricMatrix G) v t =
          ∑ j, ((G.prod j t : ℝ) - G.src j t) * v j := rfl
      simp only [ReactionNetwork.massActionField, hterm]
      rw [hNt]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    rw [hfield]
    exact congrFun hN t
  obtain ⟨b, hb31⟩ := h31 k hk
  have hker₁ : (fun c => ∏ i, x₁ i ^ y c i) ∈
      LinearMap.ker (sigmaMap y (complexPairRates G y k)) := by
    have hTSS : massActionField y (complexPairRates G y k) x₁ = 0 := by
      rw [← massAction_transfer G y hy hcomplexes k x₁]
      exact hss₁
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hTSS
    exact hTSS
  have hrat₁ := (mem_ker_iff_ratios b hb31 _).mp hker₁
  obtain ⟨u, hu⟩ := hαim
  have horth_diff : ∀ c c' : Fin m, part c = part c' →
      ∑ i, α i * ((y c i : ℝ) - y c' i) = 0 := by
    intro c c' hcc'
    have hdmem : (fun i => (y c i : ℝ) - y c' i) ∈
        Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
          u = fun i => (y c' i : ℝ) - y c i} :=
      Submodule.subset_span ⟨c', c, hcc'.symm, rfl⟩
    have hdker : ∀ j, ∑ i, (A j i : ℝ) * ((y c i : ℝ) - y c' i) = 0 :=
      (hker _).mpr hdmem
    have hα_eq : ∀ i, α i = ∑ w, (A w i : ℝ) * u w := by
      intro i
      have hcon := congrFun hu i
      have hLHS : (Matrix.mulVecLin (fun i j => (A j i : ℝ)) u) i =
          ∑ w, (A w i : ℝ) * u w := rfl
      rw [hLHS] at hcon
      exact hcon.symm
    calc ∑ i, α i * ((y c i : ℝ) - y c' i)
        = ∑ i, ∑ w, u w * ((A w i : ℝ) * ((y c i : ℝ) - y c' i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hα_eq i, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro w _
          ring
      _ = ∑ w, u w * (∑ i, (A w i : ℝ) * ((y c i : ℝ) - y c' i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
      _ = 0 := by simp only [hdker, mul_zero, Finset.sum_const_zero]
  have hΨ₂ : ∀ c : Fin m, (∏ i, x₂ i ^ y c i) =
      (∏ i, x₁ i ^ y c i) * Real.exp (∑ i, α i * (y c i : ℝ)) := by
    intro c
    have hexp : ∀ i : Fin s, (Real.exp (α i)) ^ y c i =
        Real.exp ((y c i : ℝ) * α i) := fun i => (Real.exp_nat_mul _ _).symm
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        x₂ i ^ y c i = (x₁ i ^ y c i) * Real.exp ((y c i : ℝ) * α i) := by
      intro i _
      rw [hx₂_if i, mul_pow, hexp i]
    have hsum : (∑ i, (y c i : ℝ) * α i) = ∑ i, α i * (y c i : ℝ) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Real.exp_sum, hsum]
  have hEblock : ∀ i c c', part c = i → part c' = i →
      Real.exp (∑ i, α i * (y c i : ℝ)) = Real.exp (∑ i, α i * (y c' i : ℝ)) := by
    intro i c c' hc hc'
    congr 1
    have h0 := horth_diff c c' (hc.trans hc'.symm)
    have hsub : (∑ i, α i * ((y c i : ℝ) - y c' i)) =
        (∑ i, α i * (y c i : ℝ)) - ∑ i, α i * (y c' i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsub] at h0
    exact sub_eq_zero.mp h0
  have hrat₂ : ∀ i c c', part c = i → part c' = i →
      (∏ i, x₂ i ^ y c i) / (b i : Fin m → ℝ) c =
        (∏ i, x₂ i ^ y c' i) / (b i : Fin m → ℝ) c' := by
    intro i c c' hc hc'
    have hdiv : ∀ p E B : ℝ, (p * E) / B = (p / B) * E := fun p E B => by ring
    rw [hΨ₂ c, hΨ₂ c', hEblock i c c' hc hc', hdiv, hdiv, hrat₁ i c c' hc hc']
  have hker₂ : (fun c => ∏ i, x₂ i ^ y c i) ∈
      LinearMap.ker (sigmaMap y (complexPairRates G y k)) :=
    (mem_ker_iff_ratios b hb31 (fun c => ∏ i, x₂ i ^ y c i)).mpr hrat₂
  have hss₂ : G.massActionField k x₂ = 0 := by
    have hTSS : massActionField y (complexPairRates G y k) x₂ = 0 := by
      rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker]
      exact hker₂
    have htransfer := massAction_transfer G y hy hcomplexes k x₂
    rw [htransfer]
    exact hTSS
  have hkerZ : x₁ - x₂ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker := by
    have hneg : x₁ - x₂ = -σ := by rw [← neg_sub, hdiff]
    rw [hneg]
    exact Submodule.neg_mem _ hσker
  have hzero : ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i := by
    intro i h0
    have hx₁i : x₁ i = a i := by rw [hx₁_if, ite_eq_left h0]
    refine ⟨hx₁i, ?_⟩
    rw [hx₂_if, hx₁i, h0, Real.exp_zero, mul_one]
  refine ⟨⟨hk, hx₁, hx₂, hne, hss₁, hss₂, hkerZ⟩, hdiff, hzero⟩

/-- A multistationarity witness determines a sign witness. -/
private theorem signWitness_of_mult {s r m d w q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (part : Fin m → Fin d)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (A : Matrix (Fin w) (Fin s) ℤ)
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i})
    (Z : Matrix (Fin s) (Fin q) ℤ)
    {k : Fin r → ℝ} {x₁ x₂ : Fin s → ℝ} (hwit : IsMultistationarityWitness G Z k x₁ x₂) :
    IsSignWitness A Z (fun i => Real.log (x₂ i) - Real.log (x₁ i)) (x₂ - x₁) := by
  obtain ⟨hk, hx₁, hx₂, hne, hss₁, hss₂, hkerZ⟩ := hwit
  have hσ0 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (fun h => hne h.symm)
  have hα0 : (fun i => Real.log (x₂ i) - Real.log (x₁ i)) ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hci := congrFun h0 i
    rw [Pi.zero_apply] at hci
    exact Real.log_injOn_pos (hx₁ i) (hx₂ i) (sub_eq_zero.mp hci).symm
  have hσker' : x₂ - x₁ ∈ (Matrix.mulVecLin (fun j i => (Z i j : ℝ))).ker := by
    have hneg : x₂ - x₁ = -(x₁ - x₂) := (neg_sub _ _).symm
    rw [hneg]
    exact Submodule.neg_mem _ hkerZ
  obtain ⟨b, hb31⟩ := h31 k hk
  have hker_of_ss : ∀ x : Fin s → ℝ, G.massActionField k x = 0 →
      (fun c => ∏ i, x i ^ y c i) ∈ LinearMap.ker (sigmaMap y (complexPairRates G y k)) := by
    intro x hx
    have hTSS : massActionField y (complexPairRates G y k) x = 0 := by
      rw [← massAction_transfer G y hy hcomplexes k x]
      exact hx
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hTSS
    exact hTSS
  have hker₁ := hker_of_ss x₁ hss₁
  have hker₂ := hker_of_ss x₂ hss₂
  have hrat₁ := (mem_ker_iff_ratios b hb31 _).mp hker₁
  have hrat₂ := (mem_ker_iff_ratios b hb31 _).mp hker₂
  have hΨpos : ∀ x : Fin s → ℝ, (∀ i, 0 < x i) → ∀ c : Fin m, 0 < ∏ i, x i ^ y c i :=
    fun x hx c => Finset.prod_pos fun i _ => pow_pos (hx i) _
  have hbratio : ∀ (w : Fin m → ℝ) (i : Fin d) (c c' : Fin m),
      part c = i → part c' = i → 0 < w c → 0 < w c' →
      w c / (b i : Fin m → ℝ) c = w c' / (b i : Fin m → ℝ) c' →
      w c' / w c = (b i : Fin m → ℝ) c' / (b i : Fin m → ℝ) c := by
    intro w i c c' hc hc' hwc hwc' h
    have hbc : (b i : Fin m → ℝ) c ≠ 0 := (hb31 i c).mpr hc
    have hbc' : (b i : Fin m → ℝ) c' ≠ 0 := (hb31 i c').mpr hc'
    have hwcne : w c ≠ 0 := hwc.ne'
    rw [div_eq_div_iff hwcne hbc]
    rw [div_eq_div_iff hbc hbc'] at h
    calc w c' * (b i : Fin m → ℝ) c = w c * (b i : Fin m → ℝ) c' := h.symm
      _ = (b i : Fin m → ℝ) c' * w c := mul_comm _ _
  have hlogΨ : ∀ (x : Fin s → ℝ) (hx : ∀ i, 0 < x i) (i : Fin d) (c c' : Fin m),
      part c = i → part c' = i →
      (∀ i c c', part c = i → part c' = i →
        (∏ i, x i ^ y c i) / (b i : Fin m → ℝ) c =
          (∏ i, x i ^ y c' i) / (b i : Fin m → ℝ) c') →
      Real.log (∏ i, x i ^ y c' i) - Real.log (∏ i, x i ^ y c i) =
        Real.log ((b i : Fin m → ℝ) c' / (b i : Fin m → ℝ) c) := by
    intro x hx i c c' hc hc' hrat
    have hrr := hbratio (fun c => ∏ i, x i ^ y c i) i c c' hc hc'
      (hΨpos x hx c) (hΨpos x hx c') (hrat i c c' hc hc')
    have hne1 : (∏ i, x i ^ y c' i) ≠ 0 := (hΨpos x hx c').ne'
    have hne2 : (∏ i, x i ^ y c i) ≠ 0 := (hΨpos x hx c).ne'
    have hlog := congrArg Real.log hrr
    rw [Real.log_div hne1 hne2] at hlog
    exact hlog
  have hmem_of_ker : ∀ v : Fin s → ℝ, (Matrix.mulVecLin (fun j i => (A j i : ℝ))) v = 0 →
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i} := by
    intro v hv
    rw [← hker v]
    intro j
    have hcj := congrFun hv j
    have hLHS : (Matrix.mulVecLin (fun j i => (A j i : ℝ)) v) j =
        ∑ i, (A j i : ℝ) * v i := rfl
    rw [hLHS, Pi.zero_apply] at hcj
    exact hcj
  have horth : ∀ v : Fin s → ℝ, (Matrix.mulVecLin (fun j i => (A j i : ℝ))) v = 0 →
      ∑ i, (Real.log (x₂ i) - Real.log (x₁ i)) * v i = 0 := by
    intro v hv
    have hspan := hmem_of_ker v hv
    refine Submodule.span_induction
      (p := fun z _ => ∑ i, (Real.log (x₂ i) - Real.log (x₁ i)) * z i = 0) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨c, c', hcc', rfl⟩
      have hlog_id : ∀ x : Fin s → ℝ, ∀ hx : ∀ i, 0 < x i,
          (∑ i, Real.log (x i) * ((y c' i : ℝ) - y c i)) =
            Real.log (∏ i, x i ^ y c' i) - Real.log (∏ i, x i ^ y c i) := by
        intro x hx
        have e1 := log_prod_pow hx (y c')
        have e2 := log_prod_pow hx (y c)
        rw [e1, e2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hexpand : (∑ i, (Real.log (x₂ i) - Real.log (x₁ i)) * ((y c' i : ℝ) - y c i)) =
          (∑ i, Real.log (x₂ i) * ((y c' i : ℝ) - y c i)) -
            ∑ i, Real.log (x₁ i) * ((y c' i : ℝ) - y c i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      dsimp only
      rw [hexpand, hlog_id x₂ hx₂, hlog_id x₁ hx₁, hlogΨ x₂ hx₂ _ c c' hcc' rfl hrat₂,
        hlogΨ x₁ hx₁ _ c c' hcc' rfl hrat₁, sub_self]
    · simp
    · intro z1 z2 _ _ ih1 ih2
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
    · intro r z _ ih
      simp only [Pi.smul_apply, smul_eq_mul]
      have hfactor : ∀ i, (Real.log (x₂ i) - Real.log (x₁ i)) * (r * z i) =
          r * ((Real.log (x₂ i) - Real.log (x₁ i)) * z i) := fun i => by ring
      simp only [hfactor, ← Finset.mul_sum, ih, mul_zero]
  have hαim' : (fun i => Real.log (x₂ i) - Real.log (x₁ i)) ∈
      (Matrix.mulVecLin (fun i j => (A j i : ℝ))).range :=
    mem_im_transpose A _ horth
  have hsign : ∀ i, SignType.sign (Real.log (x₂ i) - Real.log (x₁ i)) =
      SignType.sign ((x₂ - x₁) i) := by
    intro i
    have hexp : Real.exp (Real.log (x₂ i) - Real.log (x₁ i)) = x₂ i / x₁ i :=
      exp_log_sub (hx₂ i) (hx₁ i)
    have hσi : (x₂ - x₁) i =
        x₁ i * (Real.exp (Real.log (x₂ i) - Real.log (x₁ i)) - 1) := by
      have hx₁ne : x₁ i ≠ 0 := (hx₁ i).ne'
      rw [Pi.sub_apply, hexp]
      field_simp
    rw [hσi, sign_mul, sign_pos (hx₁ i), sign_exp_sub_one, one_mul]
  exact ⟨hα0, hσ0, hαim', hσker', hsign⟩

/-- The flux cone contains a strictly positive vector when it meets every coordinate. -/
private theorem pos_flux {s r : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (hflux : ∀ j : Fin r, ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ,
      v j ≠ 0) :
    ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ, ∀ j, 0 < v j := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp hflux
  refine ⟨∑ j, f j, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have h0 : ∀ j : Fin r, Matrix.mulVecLin (stoichiometricMatrix G) (f j) = 0 :=
        fun j => (hf j).1.1
      have hsum : Matrix.mulVecLin (stoichiometricMatrix G) (∑ j, f j) = 0 := by
        rw [map_sum]
        simp only [h0, Finset.sum_const_zero]
      exact hsum
    · intro i _
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun j _ => (hf j).1.2 i (Set.mem_univ i)
  · intro j
    have hpos : ∀ i : Fin r, 0 ≤ (f i) j := fun i => (hf i).1.2 j (Set.mem_univ j)
    have hlt : 0 < (f j) j := lt_of_le_of_ne (hpos j) (Ne.symm (hf j).2)
    rw [Finset.sum_apply]
    have hle : (f j) j ≤ ∑ i, (f i) j :=
      Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)
    exact lt_of_lt_of_le hlt hle

/-- A cone generator has nonnegative coefficients giving a strictly positive combination. -/
private theorem lam_exists {s r : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (hflux : ∀ j : Fin r, ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ,
      v j ≠ 0)
    {ℓ : ℕ} {M : Matrix (Fin r) (Fin ℓ) ℝ}
    (hM : ∀ v : Fin r → ℝ, v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ ↔
      ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ M.mulVec lam = v) :
    ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j) := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp hflux
  have hlam : ∀ j : Fin r, ∃ lam : Fin ℓ → ℝ, (∀ k, 0 ≤ lam k) ∧ M.mulVec lam = f j := by
    intro j
    exact (hM (f j)).mp (hf j).1
  obtain ⟨g, hg⟩ := Classical.skolem.mp hlam
  refine ⟨∑ j, g j, ?_, ?_⟩
  · intro k
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => (hg j).1 k
  · intro j
    have hMsum : M.mulVec (∑ j, g j) = ∑ j, f j := by
      have hmap : Matrix.mulVecLin M (∑ j, g j) = ∑ j, Matrix.mulVecLin M (g j) := by
        simp only [map_sum]
      have e1 : M.mulVec (∑ j, g j) = Matrix.mulVecLin M (∑ j, g j) := rfl
      have e2 : ∀ j : Fin r, Matrix.mulVecLin M (g j) = f j := fun j => (hg j).2
      rw [e1, hmap]
      simp only [e2]
    have hpos : ∀ i : Fin r, 0 ≤ (f i) j := fun i => (hf i).1.2 j (Set.mem_univ j)
    have hlt : 0 < (f j) j := lt_of_le_of_ne (hpos j) (Ne.symm (hf j).2)
    have hcongr := congrFun hMsum j
    rw [hcongr, Finset.sum_apply]
    have hle : (f j) j ≤ ∑ i, (f i) j :=
      Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)
    exact lt_of_lt_of_le hlt hle

/-- Every multistationarity witness has the explicit first-state representation. -/
private theorem repr_of_witness {s : ℕ} {x₁ x₂ : Fin s → ℝ}
    (hx₁ : ∀ i, 0 < x₁ i) (hx₂ : ∀ i, 0 < x₂ i) :
    let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
    let σ := x₂ - x₁
    x₁ = firstState α σ x₁ ∧
      x₂ = (fun i => x₁ i * Real.exp (α i)) := by
  intro α σ
  have hα_if : ∀ i, α i = Real.log (x₂ i) - Real.log (x₁ i) := fun i => rfl
  have hσ_if : ∀ i, σ i = x₂ i - x₁ i := fun i => rfl
  constructor
  · funext i
    have hx₁i : (firstState α σ x₁) i =
        (if α i = 0 then x₁ i else σ i / (Real.exp (α i) - 1)) := rfl
    rw [hx₁i]
    by_cases hαi : α i = 0
    · rw [ite_eq_left hαi]
    · rw [ite_eq_right hαi]
      have hexp : Real.exp (α i) = x₂ i / x₁ i := by
        rw [hα_if]
        exact exp_log_sub (hx₂ i) (hx₁ i)
      have hx₁ne : x₁ i ≠ 0 := (hx₁ i).ne'
      have hσe : σ i = x₁ i * (Real.exp (α i) - 1) := by
        rw [hσ_if, hexp, mul_sub, mul_one, mul_comm (x₁ i), div_mul_cancel₀ _ hx₁ne]
      rw [hσe, mul_div_cancel_right₀ _ (exp_sub_one_ne_zero hαi)]
  · funext i
    have hexp : Real.exp (α i) = x₂ i / x₁ i := by
      rw [hα_if]
      exact exp_log_sub (hx₂ i) (hx₁ i)
    have hx₁ne : x₁ i ≠ 0 := (hx₁ i).ne'
    rw [hexp, mul_comm (x₁ i), div_mul_cancel₀ _ hx₁ne]

/-- A multistationarity witness determines nonnegative flux coefficients. -/
private theorem lam_of_witness {s r q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (Z : Matrix (Fin s) (Fin q) ℤ)
    {k : Fin r → ℝ} {x₁ x₂ : Fin s → ℝ} (hwit : IsMultistationarityWitness G Z k x₁ x₂)
    {ℓ : ℕ} {M : Matrix (Fin r) (Fin ℓ) ℝ}
    (hM : ∀ v : Fin r → ℝ, v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ ↔
      ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ M.mulVec lam = v) :
    ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j) ∧
      k = (fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)) := by
  obtain ⟨hk, hx₁, _, _, hss₁, _, _⟩ := hwit
  have hφ : ∀ j, 0 < ∏ i, x₁ i ^ G.src j i :=
    fun j => Finset.prod_pos fun i _ => pow_pos (hx₁ i) _
  have hφne : ∀ j, (∏ i, x₁ i ^ G.src j i) ≠ 0 := fun j => (hφ j).ne'
  have hmem : (fun j => k j * (∏ i, x₁ i ^ G.src j i)) ∈
      ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ := by
    refine ⟨?_, ?_⟩
    · have hNt : ∀ t, Matrix.mulVec (stoichiometricMatrix G)
          (fun j => k j * (∏ i, x₁ i ^ G.src j i)) t = G.massActionField k x₁ t := by
        intro t
        have hrfl : Matrix.mulVec (stoichiometricMatrix G)
            (fun j => k j * (∏ i, x₁ i ^ G.src j i)) t =
            ∑ j, ((G.prod j t : ℝ) - G.src j t) * (k j * (∏ i, x₁ i ^ G.src j i)) := rfl
        rw [hrfl]
        simp only [ReactionNetwork.massActionField]
        apply Finset.sum_congr rfl
        intro j _
        ring
      funext t
      rw [hNt t]
      exact congrFun hss₁ t
    · intro j _
      exact mul_nonneg (hk j).le (hφ j).le
  obtain ⟨lam, hlam_nonneg, hlam_eq⟩ := (hM _).mp hmem
  refine ⟨lam, hlam_nonneg, ?_, ?_⟩
  · intro j
    have hcongr := congrFun hlam_eq j
    rw [hcongr]
    exact mul_pos (hk j) (hφ j)
  · funext j
    have hcongr := congrFun hlam_eq j
    rw [hcongr]
    change k j = (k j * (∏ i, x₁ i ^ G.src j i)) / (∏ i, x₁ i ^ G.src j i)
    rw [mul_div_cancel_right₀ _ (hφne j)]

/-- **Sign criterion for multistationarity with toric steady states.** For a finite mass-action
network, a single partition of its complexes satisfies Condition 3.1 for every positive rate
vector. The integer matrix `A` has independent rows and kernel spanned by the within-block
complex differences, as in the monomial parametrization theorem. Let `Z` be any integer matrix
with a positive number of columns, as required in the source. If the nonnegative flux cone is
not contained in any coordinate hyperplane, some positive rates have two distinct positive
steady states compatible with `ker Zᵀ` exactly when `im Aᵀ` and `ker Zᵀ` contain nonzero vectors
with identical coordinate signs. Zero coordinates are allowed.

For every matrix `M` generating the flux cone by nonnegative combinations, a nonnegative `λ`
with strictly positive `Mλ` exists. Every sign witness and every such `λ` give the explicit
states `x₁ = firstState α σ a`, `x₂ᵢ = x₁ᵢ exp αᵢ`, and rates
`kⱼ = (Mλ)ⱼ / ∏ᵢ x₁ᵢ ^ (G.src j i)`. Values of `a` at zero coordinates of `α` are arbitrary
positive numbers; there `x₁ᵢ = x₂ᵢ = aᵢ`. These formulas give `x₂ - x₁ = σ`. Conversely,
every multistationarity witness has this representation with `α = log x₂ - log x₁`,
`σ = x₂ - x₁`, and suitable nonnegative flux coefficients.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi,
"Chemical Reaction Systems with Toric Steady States", Bulletin of Mathematical Biology
74 (2012), 1027–1065, doi:10.1007/s11538-011-9685-x; arXiv:1102.1590,
Section 5, Proposition 5.2 and Theorem 5.5, equations (5.8)–(5.11). -/
public theorem exists_multistationarity_iff_sign_witness
    {s r m d w q : ℕ} (G : ReactionNetwork (Fin s) (Fin r))
    (y : Fin m → Fin s → ℕ) (hy : Function.Injective y)
    (hcomplexes : Set.range y = G.complexes) (part : Fin m → Fin d)
    (h31 : ∀ k : Fin r → ℝ, (∀ j, 0 < k j) →
      ∃ b : Module.Basis (Fin d) ℝ (LinearMap.ker (sigmaMap y (complexPairRates G y k))),
        Condition31 y (complexPairRates G y k) b part)
    (A : Matrix (Fin w) (Fin s) ℤ)
    (hA : LinearIndependent ℝ fun j i => (A j i : ℝ))
    (hker : ∀ v : Fin s → ℝ, (∀ j, ∑ i, (A j i : ℝ) * v i = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧
        u = fun i => (y c' i : ℝ) - y c i})
    (Z : Matrix (Fin s) (Fin q) ℤ) (hq : 0 < q)
    (hflux : ∀ j : Fin r, ∃ v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ,
      v j ≠ 0) :
    ((∃ k x₁ x₂, IsMultistationarityWitness G Z k x₁ x₂) ↔
      ∃ α σ, IsSignWitness A Z α σ) ∧
    ∀ (ℓ : ℕ) (M : Matrix (Fin r) (Fin ℓ) ℝ),
      (∀ v : Fin r → ℝ, v ∈ ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ ↔
        ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ M.mulVec lam = v) →
      (∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j)) ∧
      (∀ α σ : Fin s → ℝ, IsSignWitness A Z α σ →
        ∀ a : Fin s → ℝ, (∀ i, α i = 0 → 0 < a i) →
        ∀ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) → (∀ j, 0 < M.mulVec lam j) →
          let x₁ := firstState α σ a
          let x₂ := fun i => x₁ i * Real.exp (α i)
          let k := fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)
          IsMultistationarityWitness G Z k x₁ x₂ ∧ x₂ - x₁ = σ ∧
            ∀ i, α i = 0 → x₁ i = a i ∧ x₂ i = a i) ∧
      (∀ (k : Fin r → ℝ) (x₁ x₂ : Fin s → ℝ),
        IsMultistationarityWitness G Z k x₁ x₂ →
          let α := fun i => Real.log (x₂ i) - Real.log (x₁ i)
          let σ := x₂ - x₁
          IsSignWitness A Z α σ ∧
            ∃ lam : Fin ℓ → ℝ, (∀ j, 0 ≤ lam j) ∧ (∀ j, 0 < M.mulVec lam j) ∧
              x₁ = firstState α σ x₁ ∧
              x₂ = (fun i => x₁ i * Real.exp (α i)) ∧
              k = (fun j => M.mulVec lam j / (∏ i, x₁ i ^ G.src j i)))
    := by
  -- Independence of the rows of `A` and positivity of `q` are part of the pinned
  -- statement; the duality and logarithm arguments below do not need them.
  have _ := hA
  have _ := hq
  constructor
  · constructor
    · rintro ⟨k, x₁, x₂, hwit⟩
      exact ⟨_, _, signWitness_of_mult G y hy hcomplexes part h31 A hker Z hwit⟩
    · rintro ⟨α, σ, hsign⟩
      obtain ⟨v, hv_mem, hv_pos⟩ := pos_flux G hflux
      have ha : ∀ i, α i = 0 → 0 < (fun _ : Fin s => (1 : ℝ)) i := fun i _ => one_pos
      have hcon := mult_of_sign G y hy hcomplexes part h31 A hker Z hsign ha hv_mem hv_pos
      exact ⟨_, _, _, hcon.1⟩
  · intro ℓ M hM
    refine ⟨lam_exists G hflux hM, ?_, ?_⟩
    · intro α σ hsign a ha lam hlam_nonneg hlam_pos
      have hv_mem : M.mulVec lam ∈
          ElementaryModesWanted.fluxCone (stoichiometricMatrix G) Set.univ :=
        (hM _).mpr ⟨lam, hlam_nonneg, rfl⟩
      exact mult_of_sign G y hy hcomplexes part h31 A hker Z hsign ha hv_mem hlam_pos
    · intro k x₁ x₂ hwit
      have hsign := signWitness_of_mult G y hy hcomplexes part h31 A hker Z hwit
      obtain ⟨lam, hlam_nonneg, hlam_pos, hkeq⟩ := lam_of_witness G Z hwit hM
      have hrepr := repr_of_witness hwit.2.1 hwit.2.2.1
      exact ⟨hsign, lam, hlam_nonneg, hlam_pos, hrepr.1, hrepr.2, hkeq⟩

end WantedExt.Biology.SignCriterionToricSteadyStatesWanted
