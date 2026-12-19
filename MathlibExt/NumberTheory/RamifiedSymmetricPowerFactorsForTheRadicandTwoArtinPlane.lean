/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Basic.Complex.Basic
import Mathlib

/-! # Ramified symmetric powers for the cubic of radicand two -/

namespace MetaMathlibExt

open Finset MvPolynomial Matrix

private abbrev I (n : ℕ) := Fin (n+1)
private abbrev H (n : ℕ) := homogeneousSubmodule (Fin 2) ℂ n
private noncomputable def expo {n : ℕ} (i : I n) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n-i.val,i.val]
private theorem dExpo {n : ℕ} (i : I n) : (expo i).degree=n := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]; change n-i.val+i.val=n; omega
private theorem injExpo {n : ℕ} : Function.Injective (@expo n) := fun _ _ h ↦
  Fin.ext (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
private theorem ontoExpo {n : ℕ} (m : Fin 2 →₀ ℕ) (h : m.degree = n) : ∃ i : I n, expo i = m := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at h
  refine ⟨⟨m 1, by omega⟩, ?_⟩; ext j; fin_cases j
  · change n-m 1=m 0; omega
  · rfl
private noncomputable def coords (n : ℕ) : H n ≃ₗ[ℂ] (I n → ℂ) := by
  classical
  let f : H n →ₗ[ℂ] (I n → ℂ) :=
    { toFun := fun p i ↦ p.val.coeff (expo i)
      map_add' := by intro p q; funext i; simp
      map_smul' := by intro c p; funext i; exact coeff_smul _ _ _ }
  apply LinearEquiv.ofBijective f; constructor
  · intro p q e; apply Subtype.ext; apply MvPolynomial.ext; intro m
    by_cases h : m.degree=n
    · obtain ⟨i,rfl⟩ := ontoExpo m h; exact congrFun e i
    · rw [((mem_homogeneousSubmodule _ _).mp p.prop).coeff_eq_zero h,
          ((mem_homogeneousSubmodule _ _).mp q.prop).coeff_eq_zero h]
  · intro y; let p := ∑ i : I n, monomial (expo i) (y i)
    have hp : p ∈ homogeneousSubmodule (Fin 2) ℂ n :=
      Submodule.sum_mem _ fun i _ ↦ isHomogeneous_monomial _ (dExpo i)
    refine ⟨⟨p,hp⟩,?_⟩; funext j
    change p.coeff (expo j) = y j
    simp [p,coeff_monomial,injExpo.eq_iff]

private def admiss {n : ℕ} (i : I n) := (3:ℤ) ∣ (n:ℤ)-2*i.val
private abbrev J (n : ℕ) := {i : I n // admiss i}
private def flip {n : ℕ} (i : J n) : J n := ⟨i.val.rev,by
  obtain ⟨k,h⟩ := i.prop; use -k
  rw [Fin.val_rev,show n+1-(i.val.val+1)=n-i.val.val by omega]
  rw [Nat.cast_sub (by omega : i.val.val ≤ n)]; omega⟩
private theorem flip2 {n : ℕ} (i : J n) : flip (flip i)=i := Subtype.ext (Fin.rev_rev _)
private def lower {n : ℕ} (i : J n) := i.val ≤ (flip i).val
private abbrev Jp (n : ℕ) := {i : J n // lower i}
private abbrev Jm (n : ℕ) := {i : J n // ¬lower i}
private theorem revLo {n : ℕ} (i : J n) : ¬lower i → lower (flip i) := by
  unfold lower; rw [flip2]; exact le_of_not_ge
private theorem revHi {n : ℕ} (i : J n) (h : lower i) (ne : flip i ≠ i) : ¬lower (flip i) := by
  unfold lower at *; rw [flip2]; intro e; exact ne (Subtype.ext (le_antisymm e h))

open Classical in
private noncomputable def eigen (n : ℕ) : (J n → ℂ) ≃ₗ[ℂ] (J n → ℂ) where
  toFun v i := if flip i=i then v i else if lower i then v i+v (flip i) else v (flip i)-v i
  invFun v i := if flip i=i then v i else if lower i then (v i+v (flip i))/2 else (v (flip i)-v i)/2
  left_inv v := by
    funext i; by_cases e : flip i=i
    · simp [e]
    · by_cases h : lower i
      · simp [e,Ne.symm e,h,revHi i h e,flip2]
      · simp [e,Ne.symm e,h,revLo i h,flip2]
  right_inv v := by
    funext i; by_cases e : flip i=i
    · simp [e]
    · by_cases h : lower i
      · simp [e,Ne.symm e,h,revHi i h e,flip2];ring
      · simp [e,Ne.symm e,h,revLo i h,flip2];ring
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

open Classical in
private theorem action {n : ℕ} (v : J n → ℂ) (i : J n) :
    eigen n (fun j ↦ v (flip j)) i = (if lower i then 1 else -1)*eigen n v i := by
  change (if flip i=i then _ else if lower i then _ else _) = _
  by_cases e : flip i=i
  · have h : lower i := by unfold lower; rw [e]
    simp [e,h,eigen]
  · by_cases h : lower i <;> simp [eigen,e,h,flip2]; ring


private theorem degRev {n : ℕ} (i : I n) : i.rev.val = n-i.val := by rw [Fin.val_rev]; omega

private noncomputable def inertia (n : ℕ) (ζ : ℂ) : Submodule ℂ (H n) where
  carrier := {p | ∀ i : I n, ζ^((n:ℤ)-2*i.val) * coords n p i = coords n p i}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq i; simp only [map_add,Pi.add_apply,mul_add,hp i,hq i]
  smul_mem' := by
    intro a p hp i; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; rw [mul_left_comm, hp i]

private noncomputable def rest (n : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    inertia n ζ ≃ₗ[ℂ] (J n → ℂ) := by
  classical
  let f : inertia n ζ →ₗ[ℂ] (J n → ℂ) :=
    { toFun := fun p i ↦ coords n p.val i.val
      map_add' := by intro x y; funext i; exact congrFun ((coords n).map_add x.val y.val) i.val
      map_smul' := by intro c x; funext i; exact congrFun ((coords n).map_smul c x.val) i.val }
  have zeros (p : inertia n ζ) (i : I n) (h : ¬admiss i) : coords n p.val i=0 := by
    have e := p.prop i
    have ne := (hz.zpow_eq_one_iff_dvd ((n:ℤ)-2*i.val)).not.mpr h
    have vanish : (ζ ^ ((n : ℤ) - 2 * i.val) - 1) * coords n p.val i = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr ne)
  apply LinearEquiv.ofBijective f; constructor
  · intro p q h; apply Subtype.ext; apply (coords n).injective; funext i
    by_cases e : admiss i
    · exact congrFun h ⟨i,e⟩
    · rw [zeros _ _ e,zeros _ _ e]
  · intro g; let y (i : I n) := if h : admiss i then g ⟨i,h⟩ else 0
    have hy : (coords n).symm y ∈ inertia n ζ := by
      intro i; rw [LinearEquiv.apply_symm_apply]; by_cases h : admiss i
      · rw [(hz.zpow_eq_one_iff_dvd _).mpr h,one_mul]
      · simp [y,h]
    use ⟨(coords n).symm y,hy⟩; funext i
    change coords n ((coords n).symm y) i.val = g i; simp [y,i.prop]

private theorem fixed_iff {n : ℕ} (i : J n) : flip i=i ↔ i.val.val+i.val.val=n := by
  change (⟨i.val.rev,_⟩ : J n) = i ↔ _
  rw [Subtype.ext_iff,Fin.ext_iff,degRev]; have := i.val.isLt; omega

private theorem counts (n : ℕ) :
    Nat.card (Jp n) = (Nat.card (J n)+(if Even n then 1 else 0))/2 ∧
    Nat.card (Jm n) = (Nat.card (J n)-(if Even n then 1 else 0))/2 := by
  classical
  let F := {i : J n // flip i=i}
  have fix : Nat.card F = if Even n then 1 else 0 := by
    by_cases h : Even n
    · obtain ⟨k,e⟩ := h
      let i : I n := ⟨k,by omega⟩
      have ad : admiss i := by change (3:ℤ) ∣ (n:ℤ)-2*k; use 0; omega
      let j : J n := ⟨i,ad⟩
      have fj : flip j=j := (fixed_iff j).mpr e.symm
      let inhabitF : Nonempty F := ⟨⟨j,fj⟩⟩
      let singletonF : Subsingleton F := ⟨fun x y ↦ by
        have A := (fixed_iff x.val).mp x.prop; have B := (fixed_iff y.val).mp y.prop
        apply Subtype.ext; apply Subtype.ext; apply Fin.ext; omega⟩
      rw [ite_eq_left ⟨k,e⟩]; exact Nat.card_unique
    · rw [ite_eq_right h]; apply Nat.card_eq_zero.mpr; left
      exact ⟨fun i ↦ h ⟨i.val.val.val,((fixed_iff i.val).mp i.prop).symm⟩⟩
  let f : F ⊕ Jm n → Jp n := Sum.elim (fun i ↦ ⟨i.val,by unfold lower; rw [i.prop]⟩)
    (fun i ↦ ⟨flip i.val,revLo i.val i.prop⟩)
  have nonfix (i : Jm n) : flip i.val ≠ i.val := fun w ↦ i.prop (by unfold lower; rw [w])
  have fb : Function.Bijective f := by
    constructor
    · rintro (x|x) (y|y) h
      · apply congrArg Sum.inl; exact Subtype.ext (congrArg (fun j : Jp n ↦ j.val) h)
      · have e : x.val=flip y.val := congrArg Subtype.val h
        have E := congrArg flip e; rw [x.prop,flip2,e] at E; exact False.elim (nonfix y E)
      · have e : flip x.val=y.val := congrArg Subtype.val h
        have E := congrArg flip e; rw [flip2,y.prop,← e] at E; exact False.elim (nonfix x E.symm)
      · apply congrArg Sum.inr; apply Subtype.ext
        have e : flip x.val=flip y.val := congrArg Subtype.val h
        simpa only [flip2] using congrArg flip e
    · intro i; by_cases h : flip i.val = i.val
      · exact ⟨.inl ⟨i.val,h⟩,rfl⟩
      · exact ⟨.inr ⟨flip i.val,revHi i.val i.prop h⟩,Subtype.ext (flip2 i.val)⟩
  have A := Nat.card_congr (Equiv.ofBijective f fb)
  have B := Nat.card_congr (Equiv.sumCompl (@lower n))
  rw [Nat.card_sum,fix] at A; rw [Nat.card_sum] at B
  change Nat.card (Jp n)+Nat.card (Jm n)=Nat.card (J n) at B; omega

private noncomputable def swap (n : ℕ) : (J n → ℂ) →ₗ[ℂ] (J n → ℂ) where
  toFun v i := v (flip i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def diagMap {ι : Type*} (d : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v i := d i*v i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by funext i; exact mul_left_comm _ _ _

private theorem detDiag {ι : Type*} [Fintype ι] (d : ι → ℂ) :
    LinearMap.det (diagMap d) = ∏ i, d i := by
  classical
  rw [←LinearMap.det_toMatrix (Pi.basisFun ℂ ι)]
  have e : LinearMap.toMatrix (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) (diagMap d) =
      Matrix.diagonal d := by
    ext i j; rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
    change d i * (Pi.single j (1:ℂ) : ι → ℂ) i = _
    by_cases h : j = i <;> simp [h, Ne.symm, Matrix.diagonal]
  rw [e,Matrix.det_diagonal]

private theorem detSwap (n : ℕ) (t : ℂ) :
    LinearMap.det (LinearMap.id - t • swap n) = (1-t)^Nat.card (Jp n)*(1+t)^Nat.card (Jm n) := by
  classical
  let l := LinearMap.id - t • swap n
  have h : (eigen n).toLinearMap ∘ₗ l ∘ₗ (eigen n).symm.toLinearMap =
      diagMap (fun i : J n ↦ if lower i then 1-t else 1+t) := by
    apply LinearMap.ext; intro v; funext i
    change eigen n ( (eigen n).symm v - t • swap n ((eigen n).symm v)) i = _
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    change _ - t*(eigen n (fun j ↦ (eigen n).symm v (flip j)) i) = _
    rw [LinearEquiv.apply_symm_apply,action,LinearEquiv.apply_symm_apply]
    change _ = (if lower i then _ else _)*v i; split_ifs <;> ring
  have e := LinearMap.det_conj l (eigen n)
  rw [h,detDiag,Finset.prod_ite] at e
  simpa only [Finset.prod_const,←Fintype.card_subtype,←Nat.card_eq_fintype_card] using e.symm


private noncomputable def reflection (n : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    Module.End ℂ (inertia n ζ) := (rest n ζ hz).symm.conj (swap n)

private theorem reflectVal {n : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p : inertia n ζ)
    (i : J n) : coords n (reflection n ζ hz p).val i.val = coords n p.val i.val.rev := by
  let e := rest n ζ hz
  change e (e.symm (swap n (e p))) i = e p (flip i)
  rw [e.apply_symm_apply]; rfl

open Classical in
private noncomputable def plusCoord (n : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    (Module.End.eigenspace (M := ↥(inertia n ζ)) (reflection n ζ hz) (1:ℂ)) ≃ₗ[ℂ] (Jp n → ℂ) := by
  classical
  let W := inertia n ζ; let S := reflection n ζ hz; let e := rest n ζ hz
  let f : (Module.End.eigenspace (M := ↥W) S (1:ℂ)) →ₗ[ℂ] (Jp n → ℂ) :=
    { toFun := fun p i ↦ e p.val i.val
      map_add' := by intro x y; funext i; exact congrFun (e.map_add x.val y.val) i.val
      map_smul' := by intro c x; funext i; exact congrFun (e.map_smul c x.val) i.val }
  have refl (p : (Module.End.eigenspace (M := ↥W) S (1:ℂ))) (i : J n) :
      e p.val (flip i) = e p.val i := by
    have H := Module.End.mem_eigenspace_iff.mp p.prop
    rw [one_smul] at H
    exact (reflectVal hz p.val i).symm.trans (congrArg (fun w : W ↦ e w i) H)
  apply LinearEquiv.ofBijective f; constructor
  · intro p q h; apply Subtype.ext; apply e.injective; funext i
    by_cases w : lower i
    · exact congrFun h ⟨i,w⟩
    · rw [←refl p i,←refl q i]; exact congrFun h ⟨flip i,revLo i w⟩
  · intro y; let x (i : J n) := if h : lower i then y ⟨i,h⟩ else y ⟨flip i,revLo i h⟩
    have sym (i : J n) : x (flip i)=x i := by
      by_cases h : flip i=i
      · rw [h]
      · by_cases w : lower i
        · simp [x,w,revHi i w h,flip2]
        · simp [x,w,revLo i w]
    have H : e.symm x ∈ (Module.End.eigenspace (M := ↥W) S (1:ℂ)) := by
      rw [Module.End.mem_eigenspace_iff,one_smul]; apply e.injective; funext i
      change e (e.symm (swap n (e (e.symm x)))) i = e (e.symm x) i
      simp only [e.apply_symm_apply]; exact sym i
    use ⟨e.symm x,H⟩; funext i; change e (e.symm x) i.val = _
    simp [x,i.prop]

open Classical in
/-- **Ramified Euler factors of the symmetric powers of the radicand-two Artin plane**

Let $V$ be the standard plane for the splitting field of $X^3-2$ over $ℚ$. At $2$ take
inertia generated by a $3$-cycle and Frobenius represented by a reflection; at $3$ take the
whole group $S_3$ as inertia. Write $X^{n-j}Y^j$ for the monomials of degree $n$. The rotation
acts by $ζ^{n-2j}$ for a primitive cube root $ζ$, and reflection interchanges $j$ and $n-j$.
Put $h=|\{0≤j≤n:3∣n-2j\}|$, $δ=1$ for even $n$ and $δ=0$ otherwise. For $A=(h+δ)/2$ and
$B=(h-δ)/2$, the Euler polynomials on inertia invariants are $(1-T)^A(1+T)^B$ at $2$ and
$(1-T)^A$ at $3$. Each pair of distinct indices contributes one eigenvalue of each sign;
the middle monomial, when present, contributes only to the positive eigenspace.

Source: Tim Dokchitser, [Galois Representations, Lecture 3](https://people.maths.bris.ac.uk/~matyd/GR/Lecture3.pdf#page=4),
handwritten pp. 20–22, for the decomposition groups, inertia and the standard plane. The
symmetric powers and their ramified factors in every degree are derived here. -/
public theorem ramified_symmetric_power_factors_for_the_radicand_two_artin_plane
    (n : ℕ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ 3) :
    let V := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n
    let d (i : Fin (n+1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![n-i.val,i.val]
    let wt (i : Fin (n+1)) := (n:ℤ)-2*i.val
    let J := {i : Fin (n+1) // (3:ℤ) ∣ wt i}
    let h := Nat.card J
    let δ := if Even n then 1 else 0
    let a := (h+δ)/2
    let b := (h-δ)/2
    ∃ (W : Submodule ℂ V) (S : Module.End ℂ W),
      (∀ p : V, p ∈ W ↔ ∀ i, ζ^(wt i) * p.val.coeff (d i) = p.val.coeff (d i)) ∧
      (∀ p : W, ∀ i, (3:ℤ) ∣ wt i →
        (S p).val.val.coeff (d i) = p.val.val.coeff (d i.rev)) ∧
      Module.finrank ℂ W = h ∧ Module.finrank ℂ ((Module.End.eigenspace (M := ↥W) S (1:ℂ))) = a ∧
      Nonempty (Module.Basis (Fin a) ℂ (Module.End.eigenspace (M := ↥W) S (1:ℂ))) ∧
      ∃ E : W ≃ₗ[ℂ] (J → ℂ), (∀ p i, E p i = p.val.val.coeff (d i.val)) ∧
      ∀ t : ℂ, LinearMap.det ((LinearMap.id : Module.End ℂ (J → ℂ)) - t • (E.conj S)) =
          (1-t)^a*(1+t)^b ∧
        Matrix.det ((1-t) • (1 : Matrix (Fin a) (Fin a) ℂ)) = (1-t)^a := by
  intro V d wt J' h δ a b; classical
  let W := inertia n ζ; let e := rest n ζ hz; let S := reflection n ζ hz
  have cp := counts n
  have dim : Module.finrank ℂ W = h := by
    rw [e.finrank_eq,Module.finrank_pi,←Nat.card_eq_fintype_card]; rfl
  have dp : Module.finrank ℂ ((Module.End.eigenspace (M := ↥W) S (1:ℂ))) = a := by
    rw [(plusCoord n ζ hz).finrank_eq, Module.finrank_pi,←Nat.card_eq_fintype_card]; exact cp.1
  refine ⟨W,S,fun _ ↦ Iff.rfl,fun p i hi ↦ reflectVal hz p ⟨i,hi⟩,dim,dp,?_,?_⟩
  · let u : Jp n ≃ Fin a := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans cp.1)
    exact ⟨(Module.Basis.ofEquivFun (plusCoord n ζ hz)).reindex u⟩
  refine ⟨e,fun _ _ ↦ rfl,?_⟩
  intro t
  have rel : e.conj S = swap n := by
    apply LinearMap.ext; intro x
    change e (e.symm (swap n (e (e.symm x)))) = _
    simp only [e.apply_symm_apply]
  constructor
  · have u := congrArg (fun l : Module.End ℂ (J n → ℂ) ↦ LinearMap.det (LinearMap.id-t • l)) rel
    have ca : Nat.card (Jp n) = a := cp.1
    have cb : Nat.card (Jm n) = b := cp.2
    exact u.trans ((detSwap n t).trans (congrArg₂ (fun x y : ℕ ↦ (1-t)^x*(1+t)^y) ca cb))
  · simp

end MetaMathlibExt
