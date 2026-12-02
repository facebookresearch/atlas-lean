/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerTransport
public import MathlibExt.NumberTheory.ModularForms.AvgShiftQCoeff
public import MathlibExt.NumberTheory.ModularForms.CuspFormRescale
public import MathlibExt.LinearAlgebra.CommutingIdempotents
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.ZModLocalSubgroups
public import MathlibExt.RepresentationTheory.InvariantsCommutingSubgroups

/-!
# The Atkin-Lehner main lemma

A cusp form `f` on `Γ₀(N)` whose `q`-coefficients `a_n(f)` vanish for every `n` coprime to `N`
is a sum, over the primes `p ∣ N`, of the rescalings `rescaleLin` (with `d = p`, `R = N / p`) of
cusp forms on `Γ₀(N / p)` (`CuspForm.mem_iSup_range_rescaleLin_of_qCoeff_eq_zero`).

The proof is Carlton's (*On a Result of Atkin and Lehner*, arXiv:math/9903131, Theorem 1): the
form `v = f ∣ diag(N, 1)⁻¹` lies in `S_k(Γ(N))`, it is fixed by the lower-triangular group `B` of
`SL(2, ZMod N)`, and by the coefficient condition it lies in the sum over `p ∣ N` of the vectors
fixed by `u_p = !![1, N / p; 0, 1]`. The fixed-vector lemma for the commuting local subgroups of
`SL(2, ZMod N)` puts `v` in the sum of the vectors fixed by `⟨B, u_p⟩`, which contains the image
of `{b ≡ 0 mod N / p}`; such a vector `w` gives the cusp form `w ∣ diag(N / p, 1)` on
`Γ₀(N / p)`.
-/

@[expose] public section

open Matrix CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace CuspForm

variable {k : ℤ}

private theorem averageMap_eq_sum {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [Fintype G] [Invertible (Fintype.card G : ℂ)] :
    ρ.averageMap = ⅟(Fintype.card G : ℂ) • ∑ g, ρ g := by
  rw [Representation.averageMap.eq_1, GroupAlgebra.average.eq_1, map_smul, map_sum]
  simp only [Representation.asAlgebraHom_of]

private theorem σ_heckeDiagMatrix_inv (N : ℕ) : σ (heckeDiagMatrix N)⁻¹ = .refl ℝ ℂ := by
  have h : 0 < (((heckeDiagMatrix N)⁻¹).det : ℝ) := by
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr (det_heckeDiagMatrix_pos N)
  rw [UpperHalfPlane.σ, ite_eq_left h]

-- The average over `⟨u_p⟩` of `w = W ∣ diag(N, 1)⁻¹` is `avgFun p W ∣ diag(N, 1)⁻¹`.
private theorem coe_averageMap_gammaNRep {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : p ∣ N)
    [Fintype (Subgroup.zpowers (upperUnipotentZMod N p))]
    [Invertible (Fintype.card (Subgroup.zpowers (upperUnipotentZMod N p)) : ℂ)]
    {W : ℍ → ℂ} {w : CuspForm (Gamma N) k} (hw : ⇑w = W ∣[k] (heckeDiagMatrix N)⁻¹) :
    ⇑(Representation.averageMap ((gammaNRep N k).comp
        (Subgroup.zpowers (upperUnipotentZMod N p)).subtype) w) =
      avgFun p W ∣[k] (heckeDiagMatrix N)⁻¹ := by
  generalize hu : upperUnipotentZMod N p = u at *
  have hN : N ≠ 0 := NeZero.ne N
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hord : orderOf u = p := by rw [← hu]; exact orderOf_upperUnipotentZMod hp hpN
  have hcard : Fintype.card (Subgroup.zpowers u) = p := by
    rw [Fintype.card_eq_nat_card, Nat.card_zpowers, hord]
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hsum : ∑ g : Subgroup.zpowers u, ((gammaNRep N k).comp (Subgroup.zpowers u).subtype) g w =
      ∑ b ∈ Finset.range p, gammaNRep N k (u ^ b)⁻¹ w := by
    calc ∑ g : Subgroup.zpowers u, ((gammaNRep N k).comp (Subgroup.zpowers u).subtype) g w
        = ∑ g : Subgroup.zpowers u,
            ((gammaNRep N k).comp (Subgroup.zpowers u).subtype) g⁻¹ w :=
          Fintype.sum_equiv (Equiv.inv _) _ _ fun g => by simp
      _ = ∑ i : Fin (orderOf u),
            ((gammaNRep N k).comp (Subgroup.zpowers u).subtype) (finEquivZPowers hfin i)⁻¹ w :=
          Fintype.sum_equiv (finEquivZPowers hfin).symm _ _ fun g => by simp
      _ = ∑ b ∈ Finset.range (orderOf u), gammaNRep N k (u ^ b)⁻¹ w := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp [finEquivZPowers_apply]
      _ = ∑ b ∈ Finset.range p, gammaNRep N k (u ^ b)⁻¹ w := by rw [hord]
  have hterm : ∀ b ∈ Finset.range p, ⇑(gammaNRep N k (u ^ b)⁻¹ w) =
      (fun τ => W (((b : ℝ) / p) +ᵥ τ)) ∣[k] (heckeDiagMatrix N)⁻¹ := by
    intro b _
    rw [← hu, upperUnipotentZMod_pow, ← map_inv, coe_gammaNRep_map, inv_inv, hw,
      slash_heckeDiagMatrix_inv_slash_T_zpow hN]
    congr 1
    funext τ
    rw [slash_upperRightHom_apply]
    congr 2
    rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_div hpN hp0]
    field_simp
  rw [averageMap_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply, hsum, FunLike.coe_smul,
    FunLike.coe_sum, Finset.sum_congr rfl hterm, ← SlashAction.sum_slash, invOf_eq_inv, hcard,
    show avgFun p W = (p : ℂ)⁻¹ • ∑ b ∈ Finset.range p, fun τ => W (((b : ℝ) / p) +ᵥ τ) by
      funext τ
      simp [avgFun, Finset.sum_apply], smul_slash, σ_heckeDiagMatrix_inv]
  rfl

-- The averaging projection of `S_k(Γ(N))` onto the vectors fixed by `⟨u_p⟩`.
private noncomputable def avgUpper (N p : ℕ) [NeZero N] (k : ℤ) :
    Module.End ℂ (CuspForm (Gamma N) k) :=
  letI : Invertible (Fintype.card (Subgroup.zpowers (upperUnipotentZMod N p)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  Representation.averageMap
    ((gammaNRep N k).comp (Subgroup.zpowers (upperUnipotentZMod N p)).subtype)

private theorem averageMap_isIdempotentElem {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) [Fintype G] [Invertible (Fintype.card G : ℂ)] :
    IsIdempotentElem ρ.averageMap := by
  ext x
  rw [mul_apply_eq_comp]
  exact ρ.averageMap_id _ (ρ.averageMap_invariant x)

private theorem avgUpper_isIdempotentElem (N p : ℕ) [NeZero N] (k : ℤ) :
    IsIdempotentElem (avgUpper N p k) := by
  unfold avgUpper
  exact averageMap_isIdempotentElem _

private theorem range_avgUpper (N p : ℕ) [NeZero N] (k : ℤ) :
    LinearMap.range (avgUpper N p k) = Representation.invariants
      ((gammaNRep N k).comp (Subgroup.zpowers (upperUnipotentZMod N p)).subtype) := by
  unfold avgUpper
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Representation.averageMap_invariant _ x
  · intro x hx
    exact ⟨x, Representation.averageMap_id _ x hx⟩

-- The upper unipotent elements commute, hence so do the averaging projections.
private theorem commute_avgUpper (N p q : ℕ) [NeZero N] (k : ℤ) :
    Commute (avgUpper N p k) (avgUpper N q k) := by
  have hcomm : ∀ a b : ℕ, Commute (upperUnipotentZMod N a) (upperUnipotentZMod N b) := by
    intro a b
    rw [upperUnipotentZMod, upperUnipotentZMod, Commute, SemiconjBy, ← map_mul, ← map_mul,
      ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  unfold avgUpper
  rw [averageMap_eq_sum, averageMap_eq_sum]
  refine ((Commute.sum_left _ _ _ fun g _ => Commute.sum_right _ _ _ fun h _ => ?_).smul_left
    _).smul_right _
  obtain ⟨g, a, rfl⟩ := g
  obtain ⟨h, b, rfl⟩ := h
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Commute, SemiconjBy, ← map_mul]
  rw [((hcomm p q).zpow_zpow a b).eq]

private theorem coe_list_prod_one_sub_avgUpper {N : ℕ} [NeZero N] (l : List ℕ)
    (hl : ∀ p ∈ l, p.Prime ∧ p ∣ N) {W : ℍ → ℂ} {w : CuspForm (Gamma N) k}
    (hw : ⇑w = W ∣[k] (heckeDiagMatrix N)⁻¹) :
    ⇑((l.map fun p => 1 - avgUpper N p k).prod w) =
      (l.foldr (fun p F => F - avgFun p F) W) ∣[k] (heckeDiagMatrix N)⁻¹ := by
  induction l with
  | nil => simpa using hw
  | cons p t ih =>
    have ih' := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hpN⟩ := hl p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, FunLike.coe_sub, avgUpper, coe_averageMap_gammaNRep hp hpN ih', ih',
      List.foldr_cons, SlashAction.sub_slash]

/-- **Atkin-Lehner main lemma** (Carlton, Theorem 1, cusp forms). If `N ≥ 1` and
`f ∈ S_k(Γ₀(N))` has `a_n(f) = 0` for every `n` coprime to `N`, then `f` lies in the span of the
images of `rescaleLin` with `d = p`, `R = N / p` over the primes `p ∣ N`. As `rescaleLin` sends
`g` to `g ∣[k] diag(p, 1)`, that is `τ ↦ p ^ (k - 1) * g (p * τ)`, this says
`f = ∑_{p ∣ N} p ^ (k - 1) * g_p (p * τ)` with `g_p ∈ S_k(Γ₀(N / p))`. For `N = 1` the
supremum is `⊥` and `f = 0`. -/
theorem mem_iSup_range_rescaleLin_of_qCoeff_eq_zero {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm (CongruenceSubgroup.Gamma0 N) k}
    (hf : ∀ n : ℕ, n.Coprime N → ModularFormClass.qCoeff f n = 0) :
    f ∈ ⨆ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N),
      LinearMap.range (CuspForm.rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k) := by
  classical
  set s := N.primeFactors with hs
  set v := toGammaN f with hv
  let L : ℕ → Subgroup SL(2, ZMod N) := fun p => SpecialLinearGroup.localSubgroupZMod N p
  let H : ℕ → Subgroup SL(2, ZMod N) := fun p => L p ⊓ SpecialLinearGroup.lowerTriangularZMod N
  let K : ℕ → Subgroup SL(2, ZMod N) := fun p => L p ⊓ Subgroup.zpowers (upperUnipotentZMod N p)
  have hK : ∀ p ∈ s, K p = Subgroup.zpowers (upperUnipotentZMod N p) := fun p hp =>
    inf_eq_right.mpr (Subgroup.zpowers_le.mpr
      (SpecialLinearGroup.mem_localSubgroupZMod_of_coe_eq hp (coe_upperUnipotentZMod N p)))
  -- `v` is fixed by the lower-triangular group.
  have h1 : v ∈ Representation.invariants ((gammaNRep N k).comp (⨆ p ∈ s, H p).subtype) :=
    toGammaN_mem_invariants f (iSup₂_le fun p _ => inf_le_right)
  -- By the coefficient condition, `v` lies in the sum of the vectors fixed by the `⟨u_p⟩`.
  have h2 : v ∈ ⨆ p ∈ s, Representation.invariants ((gammaNRep N k).comp (K p).subtype) := by
    have hker : v ∈ LinearMap.ker ((s.toList.map fun p => 1 - avgUpper N p k).prod) := by
      rw [LinearMap.mem_ker]
      apply DFunLike.coe_injective
      rw [coe_list_prod_one_sub_avgUpper s.toList
        (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_toList.mp hp)).imp_right And.left)
        (coe_toGammaN f), foldr_sub_avgFun_eq_zero f hf, SlashAction.zero_slash]
      rfl
    rw [LinearMap.ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute _ _
      (fun p _ => avgUpper_isIdempotentElem N p k) (fun p _ q _ => commute_avgUpper N p q k)]
      at hker
    have hsup : (⨆ p ∈ s.toList, LinearMap.range (avgUpper N p k)) =
        ⨆ p ∈ s, Representation.invariants ((gammaNRep N k).comp (K p).subtype) := by
      apply le_antisymm
      · exact iSup₂_le fun p hp => le_iSup₂_of_le p (Finset.mem_toList.mp hp)
          (by rw [range_avgUpper, hK p (Finset.mem_toList.mp hp)])
      · exact iSup₂_le fun p hp => le_iSup₂_of_le p (Finset.mem_toList.mpr hp)
          (by rw [range_avgUpper, hK p hp])
    rwa [hsup] at hker
  -- The fixed-vector lemma for the commuting local subgroups.
  have h3 := Representation.invariants_iSup_inf_iSup_invariants_le (gammaNRep N k) s H K L
    (fun p => inf_le_left) (fun p => inf_le_left)
    (fun i j hij x hx y hy => SpecialLinearGroup.commute_of_mem_localSubgroupZMod hij hx hy)
    ⟨h1, h2⟩
  -- Every vector fixed by `⟨H, K p⟩` comes from level `N / p`.
  let β : CuspForm (Gamma N) k →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun w => ⇑w ∣[k] heckeDiagMatrix N
      map_add' := fun a b => by rw [FunLike.coe_add, SlashAction.add_slash]
      map_smul' := fun c a => by
        rw [FunLike.coe_smul, smul_slash, σ_heckeDiagMatrix]
        rfl }
  let ι : CuspForm (Gamma0 N) k →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun F => ⇑F
      map_add' := fun a b => FunLike.coe_add a b
      map_smul' := fun c a => FunLike.coe_smul c a }
  have h4 : (⨆ p ∈ s, Representation.invariants
      ((gammaNRep N k).comp ((⨆ j ∈ s, H j) ⊔ K p).subtype)) ≤
      Submodule.comap β ((⨆ (p : ℕ) (_ : p.Prime) (hpN : p ∣ N),
        LinearMap.range (rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k)).map ι) := by
    refine iSup₂_le fun p hp => ?_
    intro w hw
    obtain ⟨hpp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
    have hM : N / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hpN) hpp.pos).ne'
    have hg : ∀ γ : SL(2, ℤ), ((N / p : ℕ) : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 →
        ⇑w ∣[k] γ = ⇑w := by
      intro γ hγ
      obtain ⟨c, hc⟩ := hγ
      have hmem : SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ ∈
          (⨆ j ∈ s, H j) ⊔ K p := by
        refine sup_le_sup (SpecialLinearGroup.lowerTriangularZMod_le_iSup_localSubgroupZMod_inf N)
          (hK p hp).ge (SpecialLinearGroup.mem_lowerTriangularZMod_sup_zpowers hpp hpN
            (coe_upperUnipotentZMod N p) ⟨(c : ZMod N), ?_⟩)
        rw [SpecialLinearGroup.map_apply_coe, Matrix.map_apply, hc]
        simp [-Int.natCast_ediv]
      have hcoe := congrArg DFunLike.coe
        ((Representation.mem_invariants _ w).mp hw ⟨_, Subgroup.inv_mem _ hmem⟩)
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hcoe
      rwa [← map_inv, coe_gammaNRep_map, inv_inv] at hcoe
    rw [Submodule.mem_comap, Submodule.mem_map]
    refine ⟨rescaleLin (dvd_of_eq (Nat.mul_div_cancel' hpN)) k (ofGammaNUpper hM w hg),
      Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hpp
        (Submodule.mem_iSup_of_mem hpN (LinearMap.mem_range_self _ _))), ?_⟩
    change ⇑(rescaleLin (M := N) (dvd_of_eq (Nat.mul_div_cancel' hpN)) k
      (ofGammaNUpper hM w hg)) = ⇑w ∣[k] heckeDiagMatrix N
    rw [coe_rescaleLin_apply, coe_ofGammaNUpper, ← SlashAction.slash_mul,
      ← heckeDiagMatrix_mul hM hpp.ne_zero, Nat.div_mul_cancel hpN]
  obtain ⟨F, hF, hFeq⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp (h4 h3))
  have hFf : F = f := by
    apply DFunLike.coe_injective
    have hFeq' : ⇑F = ⇑v ∣[k] heckeDiagMatrix N := hFeq
    rw [hFeq', hv, coe_toGammaN, ← SlashAction.slash_mul, inv_mul_cancel,
      SlashAction.slash_one]
  rwa [hFf] at hF

end CuspForm
