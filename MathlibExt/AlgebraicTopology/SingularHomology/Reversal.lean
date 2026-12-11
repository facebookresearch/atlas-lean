/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic

/-!
# Signed reversal of singular simplices

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.11, pp. 210–212. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity Opposite
open scoped Simplicial

universe w u v

namespace AlgebraicTopology.SingularReversal

variable {X Y : TopCat.{w}}

/-- **Reversal of the vertices of a singular simplex.**
For a singular simplex $s:\Delta^n\to X$, its reversal is the composite with the affine map
of $\Delta^n$ sending vertex $i$ to vertex $n-i$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, p. 210. -/
@[expose] def simplex {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) : TopCat.toSSet.obj X _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ s).comp ⟨StdSimplex.map Fin.rev, by fun_prop⟩)

@[simp] theorem simplex_apply {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _ (simplex s) t = X.toSSetObjEquiv _ s (t.map Fin.rev) := rfl

@[simp] theorem simplex_simplex {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    simplex (simplex s) = s := by
  apply (X.toSSetObjEquiv _).injective; ext t
  simp only [simplex_apply, StdSimplex.map_map, Fin.rev_rev]
  exact congrArg (X.toSSetObjEquiv _ s) (StdSimplex.map_id t)

/-- **Vertex reversal and restriction of singular simplices.**
Restricting a reversed singular simplex along a monotone vertex map $f:[m]\to[n]$ gives the
reversal of the restriction along $i\mapsto n-f(m-i)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for restriction to faces. Compatibility
with every monotone vertex map, including degeneracies, is derived here. -/
theorem simplex_restrict {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).map f.op (simplex s) =
      simplex ((TopCat.toSSet.obj X).map (SimplexCategory.rev.map f).op s) := by
  apply (X.toSSetObjEquiv _).injective; ext t
  simp only [TopCat.toSSetObjEquiv_naturality_apply, simplex_apply, StdSimplex.map_map]
  congr 2; funext i; exact (congrArg Fin.rev (congrArg f.toOrderHom (Fin.rev_rev i))).symm

@[simp] theorem face_simplex {n : ℕ} (i : Fin (n + 2)) (s : TopCat.toSSet.obj X _⦋n + 1⦌) :
    (TopCat.toSSet.obj X).δ i (simplex s) = simplex ((TopCat.toSSet.obj X).δ i.rev s) := by
  simpa only [SimplicialObject.δ, SimplexCategory.rev_map_δ] using
    simplex_restrict (SimplexCategory.δ i) s

open AlexanderWhitney in
private lemma rev_front (p q : ℕ) :
    SimplexCategory.rev.map (frontInclusion q p (p+q) (Nat.add_comm q p)) =
      backInclusion p q (p+q) rfl := by
  ext i : 3; apply Fin.ext
  change (p+q+1) - (((frontInclusion q p _ _).toOrderHom i.rev).val+1) =
    ((backInclusion p q _ rfl).toOrderHom i).val
  rw [frontInclusion_toOrderHom, backInclusion_toOrderHom, Fin.val_rev]
  have hi : i.val < q+1 := i.isLt
  change _ - (q+1-(i.val+1)+1) = _; omega

open AlexanderWhitney in
private lemma rev_back (p q : ℕ) :
    SimplexCategory.rev.map (backInclusion q p (p+q) (Nat.add_comm q p)) =
      frontInclusion p q (p+q) rfl := by
  ext i : 3; apply Fin.ext
  change (p+q+1) - (((backInclusion q p _ _).toOrderHom i.rev).val+1) =
    ((frontInclusion p q _ rfl).toOrderHom i).val
  rw [frontInclusion_toOrderHom, backInclusion_toOrderHom, Fin.val_rev]
  have hi : i.val < p+1 := i.isLt
  change _ - (p+1-(i.val+1)+q+1) = _; omega

open AlexanderWhitney in
/-- **Signed reversal exchanges the two factors in the front–back evaluation.**
Let $a,b$ take values in a commutative ring on singular simplices of degrees $p,q$,
respectively. Write $F_r,B_r$ for the front and back $r$-faces, $\bar s$ for reversal,
and $\epsilon_r=(-1)^{r(r+1)/2}$. On every singular $(p+q)$-simplex $s$,
$\epsilon_{p+q} b(F_q\bar s)a(B_p\bar s)$ equals
$(-1)^{pq}\bigl(\epsilon_p a(\overline{F_p s})\bigr)\bigl(\epsilon_q b(\overline{B_q s})\bigr)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, p. 211, for the cochain evaluation formula. -/
theorem exchange {A : Type*} [CommRing A] {p q : ℕ} (a : TopCat.toSSet.obj X _⦋p⦌ → A)
    (b : TopCat.toSSet.obj X _⦋q⦌ → A) (s : TopCat.toSSet.obj X _⦋p + q⦌) :
    let S := TopCat.toSSet.obj X
    let ε (r : ℕ) := (-1 : A) ^ ((r+1).choose 2)
    ε (p+q) * (b (frontFace S (Nat.add_comm q p) (simplex s)) *
      a (backFace S (Nat.add_comm q p) (simplex s))) = (-1 : A) ^ (p*q) *
        ((ε p * a (simplex (frontFace S (q := q) rfl s))) *
          (ε q * b (simplex (backFace S (p := p) rfl s)))) := by
  intro S ε
  have hf := simplex_restrict (frontInclusion q p (p+q) (Nat.add_comm q p)) s
  have hg := simplex_restrict (backInclusion q p (p+q) (Nat.add_comm q p)) s
  rw [rev_front] at hf; rw [rev_back] at hg
  change frontFace S (Nat.add_comm q p) (simplex s) = simplex (backFace S (p := p) rfl s) at hf
  change backFace S (Nat.add_comm q p) (simplex s) = simplex (frontFace S (q := q) rfl s) at hg
  have h (r : ℕ) : (p+r+1).choose 2 = p*r + (p+1).choose 2 + (r+1).choose 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show p + (r+1) + 1 = (p+r+1)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
        ih, Nat.choose_succ_succ (r+1) 1, Nat.choose_one_right, Nat.mul_succ]
      simp only [Nat.reduceSucc]; omega
  rw [hf, hg]; dsimp [ε]; rw [h, pow_add, pow_add]; ring

@[simp] theorem map_simplex (f : X ⟶ Y) {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.map f).app _ (simplex s) = simplex ((TopCat.toSSet.map f).app _ s) := rfl

private abbrev sign (n : ℕ) : ℤ := (-1) ^ ((n + 1).choose 2)

private lemma sign_face (n : ℕ) (i : Fin (n + 2)) :
    sign (n + 1) * (-1) ^ i.val = (-1) ^ i.rev.val * sign n := by
  simp only [sign, ← pow_add]
  apply neg_one_pow_congr
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  change Even (n + 1 + (n + 1).choose 2 + i.val) ↔ Even (i.rev.val + (n + 1).choose 2)
  simp only [Fin.val_rev, Nat.even_iff]
  omega

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

private abbrev K (X : TopCat.{w}) := (TopCat.toSSet.obj X).chainComplex R
private abbrev ins {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :=
  SSet.ιChainComplex (X := TopCat.toSSet.obj X) (R := R) s

private def component (X : TopCat.{w}) (n : ℕ) : (K R X).X n ⟶ (K R X).X n :=
  Sigma.desc fun s : TopCat.toSSet.obj X _⦋n⦌ => sign n • ins R (simplex s)

private lemma ins_component {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    ins R s ≫ component R X n = sign n • ins R (simplex s) := Sigma.ι_comp_desc _ _

private lemma comm_d (X : TopCat.{w}) (n : ℕ) :
    component R X (n + 1) ≫ (K R X).d (n+1) n = (K R X).d (n+1) n ≫ component R X n := by
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ _ ≫ _ = ins R s ≫ _ ≫ _
  rw [← Category.assoc, ins_component, Preadditive.zsmul_comp, SSet.ιChainComplex_d]
  rw [← Category.assoc, SSet.ιChainComplex_d, Finset.smul_sum, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ins_component, smul_smul, face_simplex, sign_face]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin (n + 2) =>
    ((-1 : ℤ) ^ i.val * sign n) • ins R (simplex ((TopCat.toSSet.obj X).δ i s)))

/-- **Signed reversal on singular chains.**
For singular chains with coefficients in a preadditive category admitting the required
coproducts, reverse the order of the vertices of each $n$-simplex and multiply its coefficient by
$(-1)^{n(n+1)/2}$. These maps commute with the boundary and are natural in the space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for integral chains. The construction in
a preadditive coefficient category admitting the required coproducts is derived here. -/
def chainMap : (singularChainComplexFunctor C).obj R ⟶ (singularChainComplexFunctor C).obj R where
  app X := { f := component R X, comm' := by rintro i j rfl; exact comm_d R X j }
  naturality X Y f := by
    apply HomologicalComplex.hom_ext; intro n
    apply SSet.chainComplex_hom_ext; intro s
    change ins R s ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n ≫ component R Y n =
      ins R s ≫ component R X n ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, ins_component, ← Category.assoc, ins_component,
      Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, map_simplex]

@[reassoc] theorem ι_chainMap {n : ℕ} (s : TopCat.toSSet.obj X _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex (R := R) s ≫ ((chainMap R).app X).f n =
      (-1 : ℤ) ^ ((n + 1).choose 2) • (TopCat.toSSet.obj X).ιChainComplex (R := R) (simplex s) :=
  ins_component R s

@[simp] theorem chainMap_f_zero (X : TopCat.{w}) : ((chainMap R).app X).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ component R X 0 = ins R s ≫ 𝟙 ((K R X).X 0)
  rw [ins_component, Category.comp_id]
  have hs : simplex s = s := by
    apply (X.toSSetObjEquiv _).injective; ext t
    exact congrArg (X.toSSetObjEquiv _ s) (Subsingleton.elim _ t)
  simp [hs]

/-- **Signed vertex reversal is a chain involution.**
On singular chains with coefficients in a preadditive category admitting the required
coproducts, applying signed reversal twice is the identity chain map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.11, pp. 210–211, for the signed integral chain map.
The involution identity in the stated generality is derived here. -/
@[simp] theorem chainMap_sq : chainMap R ≫ chainMap R = 𝟙 _ := by
  apply NatTrans.ext; funext X; apply HomologicalComplex.hom_ext; intro n
  apply SSet.chainComplex_hom_ext; intro s
  change ins R s ≫ component R X n ≫ component R X n = ins R s ≫ 𝟙 _
  rw [← Category.assoc, ins_component, Preadditive.zsmul_comp, ins_component, simplex_simplex,
    smul_smul, Category.comp_id]
  simp [sign, ← mul_pow]

end AlgebraicTopology.SingularReversal
