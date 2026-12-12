/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset BooleanCube Real
open scoped BigOperators

/-- **Three heterogeneous binary readers identify two latent classes from centered moments.**
Let each reader have a class-specific head probability, with conditional independence and
an unknown interior class weight. Suppose every class contrast is nonzero and orient the
class labels by making the first reader’s contrast positive. The three means, three pair
covariances, and centered product moment determine the class weight and all six conditional
probabilities. The other readers’ contrasts may have either sign, and deterministic
readings in one class are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.2, p. 23, introduces product observables on binary
coordinates. The identification of two latent classes from three nonidentical, conditionally
independent binary readers is proved here. -/
theorem three_reader_latent_class_identification (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (u v : Fin 3 → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (orient : u 0 < v 0) (change₁ : u 1 ≠ v 1) (change₂ : u 2 ≠ v 2) :
    let cond := fun (a : Fin 3 → ℝ) (x : BoolCube 3) => ∏ i,if x i then a i else 1-a i
    let W := fun x => (1-p)*cond u x+p*cond v x
    let bit := fun (x : BoolCube 3) i => if x i then (1:ℝ) else 0
    let mean := fun i => ∑ x,W x*bit x i
    let M := fun (S : Finset (Fin 3)) => ∑ x,W x*∏ i∈S,(bit x i-mean i)
    let c01 := M {0,1}; let c02 := M {0,2}; let c12 := M {1,2}; let t := M {0,1,2}
    let r := t/c12; let d := sqrt (r^2+4*c01*c02/c12); let P := (1-r/d)/2
    let delta : Fin 3 → ℝ := ![d,c01/(P*(1-P)*d),c02/(P*(1-P)*d)]
    (∀ x,0≤W x) ∧ (∑ x,W x)=1 ∧ c12≠0 ∧ 0<d ∧ P=p ∧
      ∀ i,u i=mean i-P*delta i ∧ v i=mean i+(1-P)*delta i := by
  classical
  intro cond W bit mean M c01 c02 c12 t r d P delta
  have factor a (f : Fin 3 → Bool → ℝ) : (∑ x,cond a x*(∏ i,f i (x i)))=
      ∏ i,(a i*f i true+(1-a i)*f i false) := by
    let K := fun i (b : Bool) => (if b then a i else 1-a i)*f i b
    dsimp only [cond]; simp_rw [←prod_mul_distrib]; change (∑ x : BoolCube 3,∏ i,K i (x i))=_
    rw [←Fintype.piFinset_univ,sum_prod_piFinset]
    apply prod_congr rfl; intro i _; simp [K]
  have norm a : (∑ x,cond a x)=1 := by simpa using factor a (fun _ _ => 1)
  have weighted (f : Fin 3 → Bool → ℝ) : (∑ x,W x*(∏ i,f i (x i)))=
      (1-p)*(∏ i,(u i*f i true+(1-u i)*f i false))+p*(∏ i,(v i*f i true+(1-v i)*f i false)) := by
    dsimp only [W]; simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum,factor]
  have m i : mean i=(1-p)*u i+p*v i := by
    let F := fun (j : Fin 3) (x : Bool) => if j=i then (if x then (1:ℝ) else 0) else 1
    have cc (a : Fin 3 → ℝ) j : a j*F j true+(1-a j)*F j false=if j=i then a i else 1 := by
      by_cases eq : j=i <;> simp [F,eq]
    have e := weighted F; simp_rw [cc] at e; simpa [mean,bit,F] using e
  let D := fun i => v i-u i; let z := p*(1-p)
  have general S : M S=(1-p)*(∏ i∈S,-p*D i)+p*(∏ i∈S,(1-p)*D i) := by
    let F := fun (i : Fin 3) (x : Bool) => if i∈S then (if x then (1:ℝ) else 0)-mean i else 1
    have cv (a : Fin 3 → ℝ) i : a i*F i true+(1-a i)*F i false=if i∈S then a i-mean i else 1 := by
      by_cases h : i∈S <;> simp [F,h]; ring
    have eq := weighted F; simp_rw [cv,prod_ite_mem_eq] at eq
    have a i : u i-mean i= -p*D i := by rw [m]; dsimp only [D]; ring
    have b i : v i-mean i=(1-p)*D i := by rw [m]; dsimp only [D]; ring
    simp_rw [a,b] at eq; simpa only [F,prod_ite_mem_eq,bit,M] using eq
  have first : c01=z*D 0*D 1 := by rw [show c01=M {0,1} from rfl,general]; norm_num [z]; ring
  have second : c02=z*D 0*D 2 := by rw [show c02=M {0,2} from rfl,general]; norm_num [z]; ring
  have last : c12=z*D 1*D 2 := by rw [show c12=M {1,2} from rfl,general]; norm_num [z]; ring
  have third : t=z*(1-2*p)*D 0*D 1*D 2 := by
    rw [show t=M {0,1,2} from rfl,general]; norm_num [z]; ring
  have pz : 0<z := mul_pos hp.1 (sub_pos.mpr hp.2); have d0 : 0<D 0 := sub_pos.mpr orient
  have nz1 : D 1≠0 := sub_ne_zero.mpr change₁.symm; have nz2 : D 2≠0 := sub_ne_zero.mpr change₂.symm
  have nz : c12≠0 := last ▸ mul_ne_zero (mul_ne_zero pz.ne' nz1) nz2
  have tr : r=(1-2*p)*D 0 := by dsimp only [r]; rw [third,last]; field_simp [pz.ne',nz1,nz2]
  have dd : d=D 0 := by
    have sq : r^2+4*c01*c02/c12=(D 0)^2 := by
      rw [tr,first,second,last]; field_simp [pz.ne',nz1,nz2]; dsimp [z]; ring
    dsimp only [d]; rw [sq,Real.sqrt_sq d0.le]
  have pp : P=p := by dsimp only [P]; rw [dd,tr]; field_simp [d0.ne']; ring
  have all i : delta i=D i := by
    dsimp only [delta]; rw [pp,dd,first,second]
    change ![D 0,z*D 0*D 1/(z*D 0),z*D 0*D 2/(z*D 0)] i=D i
    fin_cases i <;> simp [pz.ne',d0.ne']
  have pos a (h : ∀ i,a i∈Set.Icc (0:ℝ) 1) x : 0≤cond a x := prod_nonneg fun i _ => by
    split_ifs <;> first | exact (h i).1 | exact sub_nonneg.mpr (h i).2
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) (pos u hu x))
    (mul_nonneg hp.1.le (pos v hv x)),?_,nz,dd ▸ d0,pp,?_⟩
  · dsimp only [W]; simp_rw [sum_add_distrib,←mul_sum,norm]; ring
  · intro i; rw [m,pp,all]; dsimp only [D]; constructor <;> ring

end MathlibExt.Probability
