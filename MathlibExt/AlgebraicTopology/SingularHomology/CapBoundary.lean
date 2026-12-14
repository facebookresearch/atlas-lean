/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import Mathlib.Algebra.Module.BigOperators
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.FaceComposition
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Crossover

/-!
# Boundary of the singular cap product

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 239–240 (cap product and its boundary); §2.1, p. 108 (singular chains and boundary).
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

universe u

namespace AlgebraicTopology.SingularCap

open AlexanderWhitney

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {p q n : ℕ}

local notation "S" => TopCat.toSSet.obj X
local notation "A" => ModuleCat.of R R
local notation "K" => SSet.chainComplex S A

private abbrev gen (σ : S _⦋n⦌) := ((S).ιChainComplex (R := A) σ).hom 1

-- At a nonnegative split the shared vertex is the last vertex seen by the cochain.
private def capNat (a : (K).X p ⟶ A) (h : p + q = n) : (K).X n ⟶ (K).X q :=
  Sigma.desc fun σ : S _⦋n⦌ => a.hom (gen (frontFace S h σ)) •
    (S).ιChainComplex (R := A) (backFace S h σ)

private lemma cap_gen (a : (K).X p ⟶ A) (h : p + q = n) (σ : S _⦋n⦌) :
    (capNat a h).hom (gen σ) = a.hom (gen (frontFace S h σ)) • gen (backFace S h σ) := by
  change (Sigma.ι (fun _ : S _⦋n⦌ => A) σ ≫ Sigma.desc _).hom 1 = _
  rw [Sigma.ι_comp_desc]
  rfl

private lemma hom_ext {T : ModuleCat R} {f g : (K).X n ⟶ T}
    (h : ∀ σ, f.hom (gen σ) = g.hom (gen σ)) : f = g :=
  SSet.chainComplex_hom_ext fun σ => ModuleCat.hom_ext (LinearMap.ext_ring (h σ))

private lemma d_gen (σ : S _⦋n + 1⦌) : ((K).d (n + 1) n).hom (gen σ) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • gen ((S).δ i σ) := by
  let e : (A ⟶ (K).X n) →+ (K).X n :=
    (LinearMap.ringLmapEquivSelf R R ((K).X n)).toAddEquiv.toAddMonoidHom.comp
      ModuleCat.homAddEquiv.toAddMonoidHom
  change e ((S).ιChainComplex σ ≫ (K).d _ _) = _
  rw [SSet.ιChainComplex_d, map_sum]
  simp only [map_zsmul]
  rfl

private lemma cap_boundary_nat (a : (K).X p ⟶ A) (q : ℕ) :
    capNat a (show p + (q + 1) = p + q + 1 by rfl) ≫ (K).d (q + 1) q =
      ((-1 : ℤ) ^ p) • ((K).d (p + q + 1) (p + q) ≫ capNat a (q := q) rfl -
        capNat ((K).d (p + 1) p ≫ a) (show p + 1 + q = p + q + 1 by omega)) := by
  let h₁ : p + 1 + q = p + q + 1 := by omega
  let h₂ : p + (q + 1) = p + q + 1 := rfl
  apply hom_ext
  intro σ
  let f (i : Fin (p + q + 2)) := a.hom (gen (R := R) (frontFace S (q := q) rfl ((S).δ i σ))) •
    gen (R := R) (backFace S (p := p) rfl ((S).δ i σ))
  let l (i : Fin (p + 2)) := a.hom (gen (R := R) ((S).δ i (frontFace S h₁ σ))) •
    gen (R := R) (backFace S h₁ σ)
  let r (j : Fin (q + 2)) := a.hom (gen (R := R) (frontFace S h₂ σ)) •
    gen (R := R) ((S).δ j (backFace S h₂ σ))
  have hl (i : Fin (p + 1)) : f ⟨i, by omega⟩ = l i.castSucc :=
    congrArg₂ (fun s t => a.hom (gen s) • gen (R := R) t)
      (ConcreteCategory.congr_hom (frontFace_comp_delta S p q i.castSucc) σ).symm
      (ConcreteCategory.congr_hom ((S).δ_δ₀Iter (n := q) p ⟨i.val, by omega⟩) σ)
  have hr (j : Fin (q + 1)) : f ⟨p + 1 + j, by omega⟩ = r j.succ :=
    congrArg₂ (fun s t => a.hom (gen s) • gen (R := R) t)
      (ConcreteCategory.congr_hom (delta_comp_frontFace S p q j) σ)
      (ConcreteCategory.congr_hom ((S).δ_δ₀Iter' (n := q) j.succ p
        ⟨p + 1 + j, by omega⟩ (m := p + q) (by omega) (by simp; omega)) σ)
  have hc : l (Fin.last (p + 1)) = r 0 :=
    congrArg₂ (fun s t => a.hom (gen s) • gen (R := R) t)
      (ConcreteCategory.congr_hom (frontFace_last_crossover S p q) σ)
      (ConcreteCategory.congr_hom ((S).δ₀Iter_succ' (n := q) (m := p + q + 1) p) σ)
  change ((K).d _ _).hom ((capNat a h₂).hom (gen σ)) = (-1 : ℤ) ^ p •
    ((capNat a (q := q) rfl).hom (((K).d _ _).hom (gen σ)) -
      (capNat ((K).d (p + 1) p ≫ a) h₁).hom (gen σ))
  rw [cap_gen, map_smul, d_gen, Finset.smul_sum, d_gen, map_sum, cap_gen]
  change _ = _ • (_ - a.hom (((K).d _ _).hom (gen (R := R) (frontFace S h₁ σ))) •
    gen (R := R) (backFace S h₁ σ))
  rw [d_gen, map_sum, Finset.sum_smul]
  simp_rw [map_zsmul, cap_gen, smul_assoc, smul_comm (a.hom _ : R) (_ : ℤ)]
  change ∑ j, (-1 : ℤ) ^ j.val • r j = (-1 : ℤ) ^ p •
    ((∑ i, (-1 : ℤ) ^ i.val • f i) - ∑ i, (-1 : ℤ) ^ i.val • l i)
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← e.sum_comp (fun i => (-1 : ℤ) ^ i.val • f i), Fin.sum_univ_add (a := p + 1) (b := q + 1),
    Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • l i),
    Fin.sum_univ_succ (fun j => (-1 : ℤ) ^ j.val • r j)]
  change _ = (-1 : ℤ) ^ p • (((∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • f ⟨i, _⟩) +
    (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • f ⟨p + 1 + j, _⟩)) - _)
  simp only [hl, hr, hc, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last, add_sub_add_left_eq_sub, smul_sub, Finset.smul_sum, smul_smul, ← pow_add]
  have hs (j : ℕ) : (-1 : ℤ) ^ (p + (p + j)) = (-1) ^ j := by
    rw [← Nat.add_assoc, ← two_mul, pow_add, pow_mul]; simp
  simp only [show ∀ j : ℕ, p + (p + 1 + j) = p + (p + (j + 1)) by omega, hs, pow_one,
    neg_one_smul, sub_neg_eq_add]
  rw [add_comm]

/-- **Singular chain module in integer degree.** For a space $X$ and a commutative ring $R$
with identity, this is the ordinary singular chain module $C_k(X;R)$ if $k\ge 0$ and the zero
module if $k<0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 108, for integral singular chains, and §3.3, p. 239, for the chain
groups with ring coefficients; zero extension is our
indexing convention. -/
abbrev term (X : TopCat.{u}) (R : Type u) [CommRing R] (k : ℤ) : ModuleCat R :=
  HomologicalComplex.extend.X ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)) k.toNat?

/-- **Singular boundary in integer degree.** For a space $X$ and a commutative ring $R$ with
identity, the map $C_k(X;R)\to C_{k-1}(X;R)$ is the ordinary singular boundary in positive
degrees and zero for $k\le 0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 108, for the singular boundary, and §3.3, p. 240, for its use in the
cap-product formula; negative degrees use the ordinary zero extension. -/
abbrev boundary (k : ℤ) : term X R k ⟶ term X R (k - 1) :=
  HomologicalComplex.extend.d K k.toNat? (k - 1).toNat?

/-- **Cap product on singular chains.** For a space $X$, a commutative ring $R$ with identity
and an $R$-valued singular cochain $a$ of degree $p$, capping sends a $k$-chain to a chain
of degree $j=k-p$. On a singular $k$-simplex with $k\ge p$, the coefficient is the value of
$a$ on the face spanned by the first $p+1$ vertices. It multiplies the face spanned by the
vertices from $p$ to $k$, inclusive. The map is $R$-linear in the chain and has value zero
when $j<0$; the chain groups in negative degrees are zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, cochain evaluation in the definition of cap product, p. 239, for
$k\ge p$; negative degrees use the ordinary zero extension. -/
@[no_expose] def cap (a : (K).X p ⟶ A) (k j : ℤ) (h : (p : ℤ) + j = k) :
    term X R k ⟶ term X R j := by
  cases j with
  | negSucc => exact 0
  | ofNat q =>
    cases k with
    | negSucc => exact 0
    | ofNat n =>
      change (p : ℤ) + (q : ℤ) = (n : ℤ) at h
      exact capNat a (show p + q = n by exact_mod_cast h)

lemma cap_apply_simplex (a : (K).X p ⟶ A) (h : p + q = n) (σ : S _⦋n⦌) :
    let gen := fun {j : ℕ} (s : S _⦋j⦌) => ((S).ιChainComplex (R := A) s).hom 1
    (cap a n q (by omega)).hom (gen σ) = a.hom (gen (frontFace S h σ)) •
      gen (backFace S h σ) := cap_gen a h σ

lemma cap_of_negative_target (a : (K).X p ⟶ A) {k j : ℤ} (h : (p : ℤ) + j = k) (hj : j < 0) :
    cap a k j h = 0 := by
  cases j with
  | ofNat n => exact False.elim ((Int.natCast_nonneg n).not_gt hj)
  | negSucc => cases k <;> rfl

lemma cap_add (a b : (K).X p ⟶ A) (k j : ℤ) (h : (p : ℤ) + j = k) :
    cap (a + b) k j h = cap a k j h + cap b k j h := by
  cases j with
  | negSucc q => exact (extend.isZero_X K (i := (Int.negSucc q).toNat?) rfl).eq_of_tgt ..
  | ofNat q =>
    cases k with
    | negSucc n => exact (extend.isZero_X K (i := (Int.negSucc n).toNat?) rfl).eq_of_src ..
    | ofNat n =>
      change (p : ℤ) + (q : ℤ) = (n : ℤ) at h
      have hn : p + q = n := by exact_mod_cast h
      change capNat (a + b) hn = capNat a hn + capNat b hn
      apply hom_ext
      intro σ
      change (capNat (a + b) hn).hom (gen σ) =
        (capNat a hn).hom (gen σ) + (capNat b hn).hom (gen σ)
      simp only [cap_gen, ModuleCat.hom_add, LinearMap.add_apply, add_smul]

lemma cap_smul (r : R) (a : (K).X p ⟶ A) (k j : ℤ) (h : (p : ℤ) + j = k) :
    cap (r • a) k j h = r • cap a k j h := by
  cases j with
  | negSucc q => exact (extend.isZero_X K (i := (Int.negSucc q).toNat?) rfl).eq_of_tgt ..
  | ofNat q =>
    cases k with
    | negSucc n => exact (extend.isZero_X K (i := (Int.negSucc n).toNat?) rfl).eq_of_src ..
    | ofNat n =>
      change (p : ℤ) + (q : ℤ) = (n : ℤ) at h
      have hn : p + q = n := by exact_mod_cast h
      change capNat (r • a) hn = r • capNat a hn
      apply hom_ext
      intro σ
      change (capNat (r • a) hn).hom (gen σ) = r • (capNat a hn).hom (gen σ)
      simp only [cap_gen, ModuleCat.hom_smul, LinearMap.smul_apply, smul_assoc]

-- Keep the source and target indices independent until the zero-extension terms reduce.
private lemma cap_boundary_at (a : (K).X p ⟶ A) (j₀ k₀ j k : ℤ)
    (h₀ : (p : ℤ) + j₀ = k₀) (hj : j₀ + 1 = j) (hk : k₀ + 1 = k) :
    cap a k j (by omega) ≫ extend.d K j.toNat? j₀.toNat? = (-1 : ℤ) ^ p •
      (extend.d K k.toNat? k₀.toNat? ≫ cap a k₀ j₀ h₀ -
        cap ((K).d (p + 1) p ≫ a) k j₀ (by omega)) := by
  cases h₀
  cases hj
  cases hk
  cases j₀ with
  | ofNat q => exact cap_boundary_nat a q
  | negSucc q => exact (extend.isZero_X K (i := (Int.negSucc q).toNat?) rfl).eq_of_tgt ..

/-- **Boundary of the singular cap product.** Let $R$ be a commutative ring with identity,
$X$ a topological space and $a$ an $R$-valued singular cochain of degree $p\ge 0$. For
$k=p+q$ with $q\ge 0$, the following equality holds as maps from $k$-chains to $(q-1)$-chains:
$\partial(c\frown a)=(-1)^p((\partial c)\frown a-c\frown(\delta a))$.
Here $\delta a$ is precomposition with the singular boundary. Chains in negative degrees
are zero, so the identity includes the bottom case $k=p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, cap product and its boundary formula, pp. 239–240; the negative-degree
cases are the zero extension of the displayed formula. -/
theorem cap_boundary (a : (K).X p ⟶ A) (q : ℕ) :
    let k : ℤ := (p : ℤ) + q
    cap a k q rfl ≫ boundary (q : ℤ) = (-1 : ℤ) ^ p •
      (boundary k ≫ cap a (k - 1) ((q : ℤ) - 1) (by dsimp [k]; omega) -
        cap ((K).d (p + 1) p ≫ a) k ((q : ℤ) - 1) (by dsimp [k]; omega)) := by
  intro k
  exact cap_boundary_at a ((q : ℤ) - 1) (k - 1) q k (by dsimp [k]; omega) (by omega) (by omega)

end AlgebraicTopology.SingularCap
