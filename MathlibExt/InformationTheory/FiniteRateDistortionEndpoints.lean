/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteRateDistortion
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open scoped NNReal ENNReal
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private theorem graph_information {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    finiteMutualInformation (p.map fun x => (x, f x)) = shannonEntropy (p.map f) := by
  rw [finiteMutualInformation_eq, PMF.map_comp, PMF.map_comp,
    shannonEntropy_map_of_injective p _ (fun a b h => congrArg Prod.fst h)]
  change shannonEntropy (p.map id) + shannonEntropy (p.map f) - shannonEntropy p = _
  rw [PMF.map_id]; ring

private theorem deterministic_bound {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (d : X → Y → ℝ≥0) (f : X → Y) (D : ℝ) (h : (∑ x, (p x).toReal * d x (f x)) ≤ D) :
    finiteRateDistortion p d D ≤ ENNReal.ofReal (shannonEntropy (p.map f)) := by
  have he : (p.bind fun x => (PMF.pure (f x)).map (Prod.mk x)) = p.map fun x => (x, f x) := by
    simp only [PMF.pure_map]; rfl
  apply iInf_le_of_le (fun x => PMF.pure (f x))
  rw [he]
  refine iInf_le_of_le ?_ (le_of_eq (congrArg ENNReal.ofReal (graph_information p f)))
  simpa only [distortionMean, ← sum_toReal_mul_comp p (fun x => (x, f x))
    (fun z => (d z.1 z.2 : ℝ))] using h

/-- **Lossless and zero-rate endpoints of finite rate–distortion.** Let $p$ be a law on a finite
source alphabet, let the reconstruction alphabet be finite and the distortion nonnegative. The
required rate at budget $D$ is the infimum of the mutual information in bits over channels from
source to reconstruction with mean distortion at most $D$. If the distortion is
$D_0$ on the diagonal and strictly greater elsewhere, then at budget $D_0$ the required
rate equals the source entropy in bits. At the other endpoint, a budget at least the mean
distortion of a fixed reconstruction symbol requires zero rate; for a finite nonempty
reconstruction alphabet this includes the minimum over the constant reconstructions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §24.2, Theorem 24.4(c),(e) and Remark 24.4, p. 486, specialized to finite
alphabets and finite nonnegative distortion. At the attained constant-reconstruction budget
the zero-rate assertion includes equality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finiteRateDistortion_endpoints {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) :
    (∀ (d : X → X → ℝ≥0) (D₀ : ℝ≥0), (∀ x, d x x = D₀) → (∀ x y, x ≠ y → D₀ < d x y) →
      finiteRateDistortion p d D₀ = ENNReal.ofReal (shannonEntropy p)) ∧
    (∀ (d : X → Y → ℝ≥0) (y : Y) (D : ℝ), (∑ x, (p x).toReal * d x y) ≤ D →
      finiteRateDistortion p d D = 0) := by
  classical
  constructor
  · intro d D₀ hd hgt
    apply le_antisymm
    · simpa only [PMF.map_id] using deterministic_bound p d id D₀ (by
        simp only [id_eq, hd, ← Finset.sum_mul, sum_toReal_eq_one, one_mul, le_refl])
    · refine le_iInf fun W => le_iInf fun hw => ?_
      let q := p.bind fun x => (W x).map (Prod.mk x)
      have hX : q.map Prod.fst = p := by
        change (p.bind _).map Prod.fst = p
        rw [PMF.map_bind]
        have hf (x : X) : ((W x).map (Prod.mk x)).map Prod.fst = PMF.pure x := by
          rw [PMF.map_comp]; exact PMF.map_const _ _
        simp only [hf, PMF.bind_pure]
      have hgap (z : X × X) : (0:ℝ) ≤ (d z.1 z.2 : ℝ) - D₀ := by
        by_cases e : z.1 = z.2
        · simp [e, hd]
        · exact sub_nonneg.mpr (by exact_mod_cast (hgt _ _ e).le)
      have hsum : ∑ z, (q z).toReal * ((d z.1 z.2 : ℝ) - D₀) ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal_eq_one, one_mul,
          sub_nonpos]; exact hw
      have off (x y : X) (hxy : x ≠ y) : q (x,y) = 0 := by
        have ht := (Finset.single_le_sum (f := fun z => (q z).toReal * ((d z.1 z.2 : ℝ) - D₀))
          (fun z _ => mul_nonneg ENNReal.toReal_nonneg (hgap z)) (Finset.mem_univ (x,y))).trans hsum
        by_contra hn
        exact (not_lt_of_ge ht) (mul_pos (ENNReal.toReal_pos hn (q.apply_ne_top _))
          (sub_pos.mpr (show (D₀:ℝ) < d x y by exact_mod_cast hgt x y hxy)))
      have hdiag : q = p.map fun x => (x,x) := by
        ext ⟨x,y⟩
        by_cases h : x = y
        · subst y
          have he := congrArg (fun s : PMF X => s x) hX
          simp only [PMF.map_fst_apply] at he
          rw [Finset.sum_eq_single x (fun b _ hb => off x b (Ne.symm hb)) (by simp)] at he
          rw [he]; simp [PMF.map_apply]
        · rw [off _ _ h, PMF.map_apply]
          symm; apply tsum_eq_zero_iff.mpr
          intro z; simp only [Prod.mk.injEq, ite_eq_right_iff]; rintro ⟨rfl,rfl⟩; contradiction
      change ENNReal.ofReal (shannonEntropy p) ≤ ENNReal.ofReal (finiteMutualInformation q)
      rw [hdiag]
      have hg := graph_information p (id : X → X)
      simp only [id_eq, PMF.map_id] at hg
      rw [hg]
  · intro d y D h
    apply le_antisymm _ bot_le
    change finiteRateDistortion p d D ≤ 0
    simpa only [PMF.map_const, shannonEntropy_pure, ENNReal.ofReal_zero] using
      deterministic_bound p d (Function.const X y) D h

end InformationTheory
