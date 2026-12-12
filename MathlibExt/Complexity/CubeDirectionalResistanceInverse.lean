/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The adjacent effective resistances identify directional conductances on a cube.**
Give all edges flipping coordinate $i$ the same positive conductance $c_i$. Its adjacent
resistance equals $2^{1-n}$ times the sum of reciprocal total conductances over all
frequency sets containing $i$. It is the least factor bounding squared potential drop
by the Dirichlet energy, with each undirected edge counted once. For any two positive
profiles the paired conductance increase and resistance decrease is a sum of nonnegative
squares. In particular the labeled resistances on just the edges from one vertex
uniquely determine the entire profile.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.53(a), pp. 65–66, compares squared cube differences. The
anisotropic edge resistances and inverse identification result are proved here. -/
theorem cube_directional_resistance_inverse (n : ℕ) :
    let load := fun (c : Fin n → ℝ) (S : Finset (Fin n)) => ∑ i∈S,c i
    let R := fun c i => (2/(2:ℝ)^n)*(∑ S : Finset (Fin n) with i∈S,(load c S)⁻¹)
    let E := fun c f => (2*(2:ℝ)^n)*(∑ i,c i*boolInfluence f i)
    let e : BoolCube n := fun _ => true
    (∀ c,(∀ i,0<c i) → ∀ i,IsLeast {r : ℝ | ∀ f : BoolCube n → ℝ,
      (f e-f (flipCoord e i))^2≤r*E c f} (R c i)) ∧
      ∀ c d,(∀ i,0<c i) → (∀ i,0<d i) →
        (∑ i,(c i-d i)*(R d i-R c i))=(2/(2:ℝ)^n)*(∑ S,(load c S-load d S)^2/(load c S*load d S)) ∧
          (R c=R d ↔ c=d) := by
  classical
  intro load R E e
  let N := (2:ℝ)^n; have pN : 0<N := pow_pos two_pos _
  have positive c (p : ∀ i,0<c i) S (h : S.Nonempty) : 0<load c S := sum_pos (fun i _ => p i) h
  have exchange (c : Fin n → ℝ) (g : Finset (Fin n) → ℝ) :
      (∑ i,c i*(∑ S with i∈S,g S))=∑ S,load c S*g S := by
    simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]; rw [sum_comm]; apply sum_congr rfl; intro S _
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_mul]
  have energy c f : E c f=2*N*(∑ S,load c S*(boolFourierCoeff n f S)^2) := by
    dsimp only [E]
    simp_rw [boolInfluence_eq_sum_sq,exchange c (fun S => (boolFourierCoeff n f S)^2)]; rfl
  have drop f i : f e-f (flipCoord e i)=2*(∑ S with i∈S,boolFourierCoeff n f S) := by
    conv_lhs => rw [←sum_boolFourierCoeff_mul_cubeChi f e,
      ←sum_boolFourierCoeff_mul_cubeChi f (flipCoord e i)]
    have ch S : cubeChi n S e=1 := by simp [cubeChi,e]
    simp_rw [cubeChi_flipCoord,ch]; rw [←sum_sub_distrib,mul_sum,sum_filter]; apply sum_congr rfl
    intro S _; split_ifs <;> ring
  constructor
  · intro c pc i; let U := univ.filter (fun S : Finset (Fin n) => i∈S); let Z := ∑ S∈U,(load c S)⁻¹
    have pu S (h : S∈U) := positive c pc S ⟨i,(mem_filter.mp h).2⟩
    have pz : 0<Z := sum_pos (fun S hs => inv_pos.mpr (pu S hs)) ⟨{i},by simp [U]⟩
    let a := fun S => if i∈S then (load c S)⁻¹ else 0
    have norm : (∑ S,load c S*(a S)^2)=Z := by
      dsimp only [Z,U]; rw [sum_filter]; apply sum_congr rfl; intro S _; dsimp only [a]
      split_ifs with h
      · field_simp [(positive _ pc _ ⟨i,h⟩).ne']
      · ring
    have dot (g : Finset (Fin n) → ℝ) : (∑ S,load c S*(a S*g S))=∑ S∈U,g S := by
      dsimp only [U]; rw [sum_filter]; apply sum_congr rfl; intro S _; dsimp only [a]
      split_ifs with h
      · field_simp [(positive _ pc _ ⟨i,h⟩).ne']
      · ring
    have inequality (g : Finset (Fin n) → ℝ) : (∑ S∈U,g S)^2≤Z*∑ S,load c S*(g S)^2 := by
      let k := (∑ S∈U,g S)/Z
      have cell S : load c S*(g S-k*a S)^2=load c S*(g S)^2-2*k*(load c S*(a S*g S))+k^2*(load c
        S*(a S)^2) := by ring
      have nn := sum_nonneg (s := univ) (fun S _ => mul_nonneg (sum_nonneg (s := S) (fun i _ => (pc
        i).le)) (sq_nonneg (g S-k*a S)))
      change 0≤∑ S,load c S*(g S-k*a S)^2 at nn
      simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,dot,norm] at nn; dsimp only [k] at nn
      field_simp [pz] at nn; nlinarith only [nn]
    refine ⟨?_,?_⟩
    · intro f; rw [drop,energy]; change (2*_ )^2≤(2/N*Z)*(2*N*_)
      have eq : (2/N*Z)*(2*N)=4*Z := by field_simp; ring
      rw [←mul_assoc,eq]; nlinarith only [inequality (boolFourierCoeff n f)]
    · intro r h; let f := fun x => ∑ S,a S*cubeChi n S x
      have coef S : boolFourierCoeff n f S=a S := boolFourierCoeff_sum_mul_cubeChi a S
      have eq : (∑ S∈U,a S)=Z := sum_congr rfl (fun S h => ite_eq_left (mem_filter.mp h).2)
      have v := h f; rw [drop,energy] at v; simp_rw [coef,norm] at v
      change (2*(∑ S∈U,a S))^2≤r*(2*N*Z) at v; rw [eq] at v
      have v₁ : 2*Z≤r*N := by
        apply le_of_mul_le_mul_right (a := 2*Z) _ (mul_pos two_pos pz); linarith only [v]
      change 2/N*Z≤r; rw [div_mul_eq_mul_div]; exact (div_le_iff₀ pN).mpr v₁
  · intro c d pc pd
    have eq : (∑ i,(c i-d i)*(R d i-R c i))=(2/N)*(∑ S,
      (load c S-load d S)^2/(load c S*load d S)) := by
      have cell i : (c i-d i)*(R d i-R c i)=(2/N)*((c i-d i)*∑ S with i∈S,
        ((load d S)⁻¹-(load c S)⁻¹)) := by dsimp only [R,N]; rw [sum_sub_distrib]; ring
      simp_rw [cell,←mul_sum,exchange (fun i => c i-d i)]; congr 1; apply sum_congr rfl; intro S _
      by_cases h : S.Nonempty
      · have u : load (fun i => c i-d i) S=load c S-load d S := sum_sub_distrib ..
        rw [u]; field_simp [(positive c pc S h).ne',(positive d pd S h).ne']
      · simp [not_nonempty_iff_eq_empty.mp h,load]
    refine ⟨eq,⟨fun z => ?_,fun z => z ▸ rfl⟩⟩
    rw [z] at eq; simp only [sub_self,mul_zero,sum_const_zero] at eq
    have zero := (mul_eq_zero.mp eq.symm).resolve_left (div_pos two_pos pN).ne'
    have nn S : 0≤(load c S-load d S)^2/(load c S*load d S) := div_nonneg (sq_nonneg _) (mul_nonneg
      (sum_nonneg (fun i _ => (pc i).le)) (sum_nonneg (fun i _ => (pd i).le)))
    funext i; have v := (sum_eq_zero_iff_of_nonneg (fun S _ => nn S)).mp zero {i} (mem_univ _)
    simpa [load,(pc i).ne',(pd i).ne',sub_eq_zero] using v

end BooleanCube
