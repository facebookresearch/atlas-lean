/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.HasseMinkowski
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Tactic

/-!
# Isometric embeddings over the rationals and their completions

Work in orthogonal coordinates. Represent the first diagonal value using rational
Hasse–Minkowski for a scalar; complete that representing vector to an orthogonal basis.
At each completion an orthogonal reflection (possibly followed by negation) identifies
the local first vector with the global one. The remaining embedding problem lies in the
orthogonal complement. Iteration keeps all pairwise products, not only the vector norms.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §1.2, Theorem 2, p. 2,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Module Submodule
open scoped Matrix

private noncomputable abbrev B {F : Type*} [Field F] {n : ℕ} (w : Fin n → F) :=
  (diagonal w).toBilin'
private lemma valB {F : Type*} [Field F] {n : ℕ} (w x y : Fin n → F) :
    B w x y=∑ i, w i*x i*y i := by
  rw [Matrix.toBilin'_apply']; simp only [dotProduct,mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring
private lemma orthBasis {m : ℕ} (w x : Fin m → ℚ) (hw : ∀ i, w i ≠ 0) (hx : B w x x ≠ 0) :
    ∃ (k : ℕ) (t : Fin (k+1) → ℚ) (P : Matrix (Fin m) (Fin (k+1)) ℚ)
      (R : Matrix (Fin (k+1)) (Fin m) ℚ), t 0=B w x x ∧ (∀ i,t i≠0) ∧
      P*R=1 ∧ Pᵀ*diagonal w*P=diagonal t := by
  classical
  let b := B w
  have sym : b.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (isSymm_diagonal _)
  let U := (ℚ ∙ x).orthogonalBilin b
  let c := b.domRestrict₁₂ U U
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := c)
    (show c.IsSymm from ⟨fun u v ↦ sym.eq u v⟩)
  have orth (y : U) : b x y=0 := y.prop _ (mem_span_singleton_self x)
  let basis := Basis.mkFinCons x v (by
    intro r y hy e; have h := congrArg (b x) e
    simp only [map_add,map_smul,map_zero,smul_eq_mul,orth ⟨y,hy⟩,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hx) (by
    intro y; refine ⟨-(b x y/b x x),?_⟩; apply mem_orthogonalBilin_span.mpr
    intro z hz; rw [show z=x from hz]; change b x (y+ -(b x y/b x x) • x)=0
    rw [map_add,map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ hx,add_neg_cancel])
  have bh : b.IsOrthoᵢ basis := by
    intro i j ne; change b (basis i) (basis j)=0
    have bc : (basis : _ → _) = _ := Basis.coe_mkFinCons ..
    rw [bc]
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
    · exact (ne rfl).elim
    · exact orth _
    · rw [sym.eq]; exact orth _
    · apply hv; exact fun h ↦ ne (congrArg Fin.succ h)
  let base := Pi.basisFun ℚ (Fin m)
  have nd : b.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hw i))
  refine ⟨_,fun i ↦ b (basis i) (basis i),base.toMatrix basis,basis.toMatrix base,?_,?_,
    base.toMatrix_mul_toMatrix_flip basis,?_⟩
  · change b (basis 0) (basis 0)=b x x; simp [basis,Basis.coe_mkFinCons]
  · exact bh.not_isOrtho_basis_self_of_separatingLeft nd.1
  · have eq := b.toMatrix_mul_basis_toMatrix base basis
    rw [show b.toMatrix base=diagonal w by
      simp [b,base,B,LinearMap.BilinForm.toMatrix_basisFun]] at eq
    rw [eq]; ext i j; rw [LinearMap.BilinForm.toMatrix_apply]; by_cases h : i=j
    · subst j; simp
    · rw [diagonal_apply_ne _ h]; exact bh h

private lemma transport {F : Type*} [Field F] {m n : ℕ} {w : Fin m → F} {t : Fin n → F}
    {P : Matrix (Fin m) (Fin n) F} (hg : Pᵀ * diagonal w * P = diagonal t) (x y : Fin n → F) :
    B w (P *ᵥ x) (P *ᵥ y)=B t x y := by
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply',← hg]
  simp only [dotProduct_mulVec,← vecMul_vecMul,vecMul_transpose]
private abbrev frame {F : Type*} [Field F] {n m : ℕ} (d : Fin n → F) (w : Fin m → F) :=
  ∃ X : Fin n → Fin m → F, ∀ i j, B w (X i) (X j)=diagonal d i j
private def castW {n : ℕ} (F : Type*) [Field F] [CharZero F] (w : Fin n → ℚ) := fun i ↦ (w i:F)
private lemma changeFrame {F : Type*} [Field F] [CharZero F] {n m k} {d : Fin n → F}
    {w : Fin m → ℚ} {t : Fin k → ℚ} {P : Matrix (Fin m) (Fin k) ℚ} {R : Matrix (Fin k) (Fin m) ℚ}
    (inv : P * R = 1) (gram : Pᵀ * diagonal w * P = diagonal t) :
    frame d (castW F w) ↔ frame d (castW F t) := by
  let φ := Rat.castHom F; let p := P.map φ; let r := R.map φ
  have h : pᵀ * diagonal (castW F w) * p=diagonal (castW F t) := by
    have e := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ ↦ M.map φ) gram
    change (P.map φ)ᵀ * diagonal (fun i ↦ φ (w i)) * P.map φ=diagonal (fun i ↦ φ (t i))
    simpa only [Matrix.map_mul,Matrix.diagonal_map (map_zero φ),Matrix.transpose_map] using e
  have e : p*r=1 := by
    have e := congrArg (fun M : Matrix (Fin m) (Fin m) ℚ ↦ M.map φ) inv
    simpa only [Matrix.map_mul,Matrix.map_one _ (map_zero φ) (map_one φ)] using e
  constructor
  · rintro ⟨v,hv⟩; refine ⟨fun i ↦ r *ᵥ v i,fun i j ↦ ?_⟩
    rw [← transport h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e,one_mulVec,one_mulVec,hv]
  · rintro ⟨v,hv⟩; exact ⟨fun i ↦ p *ᵥ v i,fun i j ↦ (transport h ..).trans (hv i j)⟩

private lemma align {F M : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    (b : LinearMap.BilinForm F M) (sym : b.IsSymm) (x y : M) (h : b x x = b y y) (nz : b x x ≠ 0) :
    ∃ f : M → M, f x=y ∧ ∀ z w, b (f z) (f w)=b z w := by
  have one (v : M) (e : b v v=b x x) (ne : b (x-v) (x-v)≠0) :
      ∃ f : M → M, f x=v ∧ ∀ z w, b (f z) (f w)=b z w := by
    let u := x-v
    let f (z : M) := z-(2*b z u/b u u) • u
    have den : b u u = 2*b x u  := by
      dsimp [u]; simp [map_sub,LinearMap.sub_apply,sym.eq v x,e]; ring
    refine ⟨f,?_,?_⟩
    · have ratio : 2*b x u / b u u=1 := (div_eq_one_iff_eq ne).mpr den.symm
      change x-(2*b x u/b u u) • u=v; rw [ratio,one_smul]; dsimp [u]; abel
    · intro z w; dsimp only [f]
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [sym.eq u w]; have nzU : b u u ≠ 0 := ne; field_simp [nzU]; ring
  by_cases test : b (x-y) (x-y) ≠ 0
  · exact one y h.symm test
  · push Not at test
    have other : b (x- -y) (x- -y)≠0 := by
      simp only [sub_neg_eq_add,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply] at test ⊢
      rw [sym.eq y x,← h] at test ⊢; intro bad; apply nz; linear_combination (test+bad)/4
    obtain ⟨f,fx,ff⟩ := one (-y) (by simp [h]) other
    exact ⟨fun z ↦ -f z,by simp [fx],fun z w ↦ by simp [ff]⟩
private lemma tailFrame {F : Type*} [Field F] [CharZero F] {n k}
    (d : Fin (n + 1) → F) (w : Fin (k + 1) → F)
    (eq : w 0 = d 0) (nz : d 0 ≠ 0) : frame d w ↔ frame (Fin.tail d) (Fin.tail w) := by
  let e : Fin (k+1) → F := Pi.single 0 1
  have ev (z : Fin (k+1) → F) : B w e z=w 0*z 0 := by simp [valB,e,Pi.single_apply]
  have split (z y : Fin (k+1) → F) :
      B w z y=w 0*z 0*y 0+B (Fin.tail w) (Fin.tail z) (Fin.tail y) := by
    simp [valB,Fin.sum_univ_succ,Fin.tail]
  have h0 : B w e e=d 0 := by rw [ev]; simp [e,eq]
  constructor
  · rintro ⟨v,hv⟩; have zz : B w (v 0) (v 0)=d 0 := by simpa using hv 0 0
    obtain ⟨f,fe,iso⟩ := align (B w) (Matrix.isSymm_toBilin'_iff_isSymm.mpr (isSymm_diagonal w))
      _ e (zz.trans h0.symm) (zz ▸ nz)
    have zero (i : Fin n) : f (v i.succ) 0=0 := by
      have H := iso (v 0) (v i.succ)
      rw [fe,ev,hv,diagonal_apply_ne _ (Fin.succ_ne_zero i).symm,eq] at H
      exact (mul_eq_zero.mp H).resolve_left nz
    refine ⟨fun i ↦ Fin.tail (f (v i.succ)),fun i j ↦ ?_⟩
    have H := iso (v i.succ) (v j.succ); rw [split,zero, mul_zero,zero_mul,zero_add,hv] at H
    simpa [diagonal_apply,Fin.tail] using H
  · rintro ⟨v,hv⟩; let ys (i : Fin n) : Fin (k+1) → F := Fin.cons (0:F) (v i)
    refine ⟨Fin.cons e ys,?_⟩; intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ]
    · simpa using h0
    · rename_i j; rw [ev,diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]; simp [ys]
    · rw [(Matrix.isSymm_toBilin'_iff_isSymm.mpr (isSymm_diagonal w)).eq,ev]; simp [ys]
    · rw [split]; simpa [ys,Fin.tail,diagonal_apply] using hv _ _

set_option maxHeartbeats 600000 in
-- The induction changes the ambient dimension and specializes its coefficients to every completion.
private lemma solve (n : ℕ) {m} (d : Fin n → ℚ) (w : Fin m → ℚ)
    (hd : ∀ i, d i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hr : frame (castW ℝ d) (castW ℝ w))
    (hp : ∀ (p : ℕ) [Fact p.Prime], frame (castW ℚ_[p] d) (castW ℚ_[p] w)) : frame d w := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0⟩
  | succ n ih =>
    have rep (F : Type) [Field F] [CharZero F] (h : frame (castW F d) (castW F w)) :
        ∃ x : Fin m → F, ∑ i, (w i:F)*x i^2=(d 0:F) := by
      obtain ⟨X,e⟩ := h; exact ⟨X 0,by simpa [valB,castW,sq,mul_assoc] using e 0 0⟩
    obtain ⟨x,hx⟩ := (Rat.exists_diagonal_eq_iff_forall_local w hw (d 0)).mpr
      ⟨rep ℝ hr,fun p _ ↦ rep ℚ_[p] (hp p)⟩
    have dx : B w x x=d 0 := by simpa [valB,sq,mul_assoc] using hx
    obtain ⟨k,t,P,R,d0,ht,inv,gram⟩ := orthBasis w x hw (dx ▸ hd 0)
    replace d0 := d0.trans dx
    have step (F : Type) [Field F] [CharZero F] (h : frame (castW F d) (castW F w)) :
        frame (castW F (Fin.tail d)) (castW F (Fin.tail t)) :=
      (tailFrame (castW F d) (castW F t) (congrArg (Rat.cast : ℚ → F) d0)
        (show ((d 0:ℚ):F)≠0 from Rat.cast_ne_zero.mpr (hd 0))).mp
          ((changeFrame (F := F) inv gram).mp h)
    have tail := ih (Fin.tail d) (Fin.tail t) (fun i ↦ hd _) (fun i ↦ ht _)
      (step ℝ hr) (fun p _ ↦ step ℚ_[p] (hp p))
    have big := (tailFrame d t d0 (hd 0)).mpr tail
    have eqc {l} (v : Fin l → ℚ) : castW ℚ v=v := by funext i; simp [castW]
    rw [← eqc w]; exact (changeFrame (d := d) (F := ℚ) inv gram).mpr (eqc t ▸ big)

/-- **Isometric embeddings of rational quadratic spaces are detected in every completion.**
In orthogonal bases of two nondegenerate rational quadratic spaces, an isometric embedding
is a matrix whose columns have the prescribed Gram matrix. Such a rational matrix exists
if and only if one exists over the reals and over each p-adic field. The source and target
need not have equal dimension; nondegeneracy of the source ensures injectivity.

Source: Pete L. Clark, *Quadratic Forms over Global Fields*, §1.2, Theorem 2, p. 2,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
This is the rational specialization in orthogonal bases. -/
public theorem rational_quadratic_embedding_local_global {n m : ℕ} (d : Fin n → ℚ) (w : Fin m → ℚ)
    (hd : ∀ i, d i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    let embeds (F : Type) [Field F] [CharZero F] := ∃ f : (Fin n → F) →ₗ[F] (Fin m → F),
      Function.Injective f ∧ ∀ x y, ∑ i, (w i:F)*f x i*f y i = ∑ j, (d j:F)*x j*y j
    embeds ℚ ↔ embeds ℝ ∧ ∀ (p : ℕ) [Fact p.Prime], embeds ℚ_[p] := by
  classical
  intro embeds
  have iffF (F : Type) [Field F] [CharZero F] : embeds F ↔ frame (castW F d) (castW F w) := by
    constructor
    · rintro ⟨f,_,hf⟩; refine ⟨fun j ↦ f (Pi.single j 1),fun i j ↦ ?_⟩
      have H := hf (Pi.single i 1) (Pi.single j 1)
      change B (castW F w) (f (Pi.single i 1)) (f (Pi.single j 1))=_
      rw [valB]; exact H.trans ((valB (castW F d) _ _).symm.trans (Matrix.toBilin'_single ..))
    · rintro ⟨X,e⟩; let M : Matrix (Fin m) (Fin n) F := fun i j ↦ X j i
      have gram : Mᵀ*diagonal (castW F w)*M=diagonal (castW F d) := by
        ext i j; rw [mul_mul_apply,← e,Matrix.toBilin'_apply']; rfl
      have form := transport gram
      refine ⟨M.mulVecLin,?_,fun x y ↦ by simpa [valB,castW] using form x y⟩
      apply (LinearMap.ker_eq_bot).mp; apply LinearMap.ker_eq_bot'.mpr; intro x hx
      funext j; have eq := form x (Pi.single j 1); change M *ᵥ x=0 at hx
      rw [hx,map_zero,LinearMap.zero_apply] at eq
      have z : (d j:F)*x j=0 := by simpa [valB,castW,Pi.single_apply] using eq.symm
      exact (mul_eq_zero.mp z).resolve_left (Rat.cast_ne_zero.mpr (hd j))
  rw [iffF ℚ,iffF ℝ]; simp_rw [iffF]
  have eqc {l} (v : Fin l → ℚ) : castW ℚ v=v := by funext i; simp [castW]
  rw [eqc d,eqc w]
  constructor
  · rintro ⟨X,e⟩; have map (F : Type) [Field F] [CharZero F] : frame (castW F d) (castW F w) := by
      refine ⟨fun i j ↦ (X i j:F),fun i j ↦ ?_⟩; have H := congrArg (Rat.cast : ℚ → F) (e i j)
      by_cases h : i=j <;> simpa [valB,castW,diagonal_apply,h] using H
    exact ⟨map ℝ,fun p _ ↦ map ℚ_[p]⟩
  · rintro ⟨hr,hp⟩; exact solve n d w hd hw hr hp

end MathlibExt.NumberTheory
