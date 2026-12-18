/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import MathlibExt.Data.BitEncoding
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.EquivFin

namespace InformationTheory

open Finset Filter
open scoped Topology

private def v (i : Fin 3) : ℝ := if i = 0 then 2 else 1
private noncomputable def K (i j : Fin 3) : ℝ :=
  if i=0 ∨ (i=1 ∧ j≠0) ∨ (i=2 ∧ j=0) then v j/(2*v i) else 0
private noncomputable def path : (n : ℕ) → Fin 3 → (Fin n → Fin 3) → ℝ :=
  Nat.rec (fun _ _ => 1) (fun _ rec i w => K i (w 0)*rec (w 0) (Fin.tail w))

private lemma path_sum n i : (∑ w, path n i w) = 1 := by
  induction n generalizing i with
  | zero => simp [path]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
    change (∑ j, ∑ w : Fin n → Fin 3, K i j*path n j
      (Fin.tail (Fin.cons (α := fun _ : Fin (n+1) => Fin 3) j w))) = 1
    simp only [Fin.tail_cons, ← mul_sum, ih, mul_one]
    fin_cases i <;> norm_num [Fin.sum_univ_three,K,v]

private lemma weights n i w :
    0 ≤ path n i w ∧ path n i w * 2^n*v i ≤ 2 ∧
      (0 < path n i w → 1 ≤ path n i w * 2^n*v i) := by
  induction n generalizing i with
  | zero => fin_cases i <;> norm_num [path,v]
  | succ n ih =>
    let j := w 0
    let r := path n j (Fin.tail w)
    have z := ih j (Fin.tail w)
    change 0 ≤ r ∧ r*2^n*v j ≤ 2 ∧ (0<r → 1 ≤ r*2^n*v j) at z
    have vi : 0 < v i := by unfold v;split <;> norm_num
    have vj : 0 < v j := by unfold v;split <;> norm_num
    change 0 ≤ K i j*r ∧ _
    by_cases h : i=0 ∨ (i=1 ∧ j≠0) ∨ (i=2 ∧ j=0)
    · have e : K i j=v j/(2*v i) := ite_eq_left h
      have cancel : path (n+1) i w * 2^(n+1)*v i = r*2^n*v j := by
        change K i j*r*2^(n+1)*v i = _
        rw [e,pow_succ];field_simp
      rw [cancel];refine ⟨mul_nonneg (e ▸ div_nonneg vj.le (by positivity)) z.1,z.2.1,?_⟩
      intro pos;apply z.2.2;by_contra! neg
      have rz := le_antisymm neg z.1;change 0<K i j*r at pos;simp [rz] at pos
    · have e : K i j=0 := ite_eq_right h
      change 0 ≤ K i j*r ∧ K i j*r*2^(n+1)*v i ≤ 2 ∧ _
      simp only [e,zero_mul,le_refl,true_and,zero_le_two]
      change 0 < K i j*r → _;simp [e]

private lemma deficit (n : ℕ) :
    (∑ k ∈ range n, ((n:ℝ)-k)*2^k) = 2*(2:ℝ)^n-n-2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have eq (k : ℕ) : ((n:ℝ)+1-k)*2^k=((n:ℝ)-k)*2^k+2^k := by ring
    simp_rw [eq];rw [sum_add_distrib,ih]
    have geom := geom_sum_mul (2:ℝ) n
    norm_num at geom;rw [geom,pow_succ];ring

private lemma lower {W : Type*} [Fintype W] (n : ℕ) (p : W → ℝ) (pos : ∀ w, 0 ≤ p w)
    (one : ∑ w, p w = 1) (b : ∀ w, p w ≤ 2 / (2 : ℝ) ^ n) (c : W → List Bool)
    (inj : Set.InjOn c {w | 0<p w}) : (n:ℝ)-4 ≤ ∑ w,p w*(c w).length := by
  classical
  let S := fun k => univ.filter (fun w => 0<p w ∧ (c w).length=k)
  have size k : (S k).card ≤ 2^k := by
    have z := card_le_card_of_injOn (s := S k) (t := range (2^k))
      (fun w => Nat.ofBitsBE (c w)) (fun w hw => mem_range.mpr (by
        simpa only [(mem_filter.mp hw).2.2] using Nat.ofBitsBE_lt (c w))) (fun x hx y hy eq => by
          apply inj (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
          have e := congrArg (Nat.toBitsBE k) eq
          have dec (w : W) (hw : w∈S k) : Nat.toBitsBE k (Nat.ofBitsBE (c w)) = c w := by
            conv_lhs => arg 1; rw [← (mem_filter.mp hw).2.2]
            exact Nat.toBitsBE_ofBitsBE _
          exact (dec x hx).symm.trans (e.trans (dec y hy)))
    simpa using z
  let d := fun w k => if w ∈ S k then p w*((n:ℝ)-k) else 0
  have each w : p w*((n:ℝ)-(c w).length) ≤ ∑ k ∈ range n,d w k := by
    have nn (k : ℕ) (hk : k ∈ range n) : 0 ≤ d w k := by
      dsimp only [d];split
      · exact mul_nonneg (pos _) (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hk).le))
      · exact le_rfl
    by_cases h : 0<p w ∧ (c w).length<n
    · have z := single_le_sum (f := d w) nn (mem_range.mpr h.2)
      simpa [d,S,h.1] using z
    · apply le_trans _ (sum_nonneg nn)
      rcases (pos w).eq_or_lt with e | e
      · simp [← e]
      · have l : n ≤ (c w).length := le_of_not_gt (fun z => h ⟨e,z⟩)
        exact mul_nonpos_of_nonneg_of_nonpos e.le (sub_nonpos.mpr (by exact_mod_cast l))
  have bounds k (hk : k ∈ range n) : (∑ w,d w k) ≤ (2/(2:ℝ)^n)*(((n:ℝ)-k)*2^k) := by
    have kn : 0≤(n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hk).le)
    change (∑ w, if w ∈ S k then _ else 0) ≤ _
    rw [← sum_filter];simp only [filter_mem_eq_inter,univ_inter]
    calc _ ≤ ∑ _w ∈ S k,(2/(2:ℝ)^n)*((n:ℝ)-k) :=
              sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (b w) kn
         _ = ((S k).card:ℝ)*((2/(2:ℝ)^n)*((n:ℝ)-k)) := by simp [nsmul_eq_mul]
         _ ≤ _ := by have sz : ((S k).card:ℝ)≤(2:ℝ)^k := by exact_mod_cast size k
                     nlinarith [mul_nonneg (sub_nonneg.mpr sz)
                        (mul_nonneg (by positivity : 0≤2/(2:ℝ)^n) kn)]
  have h := (sum_le_sum (s := univ) fun w _ => each w)
  rw [sum_comm] at h;have z := h.trans (sum_le_sum bounds)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul] at z
  rw [← mul_sum,deficit] at z
  have ub : 2/(2:ℝ)^n*(2*2^n-n-2) ≤ 4 := by
    have e : 2/(2:ℝ)^n*(2*2^n)=4 := by field_simp;ring
    rw [← e];gcongr;linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  linarith

/-- **One explicit three-state Markov chain has optimal one-to-one compression rate one bit
per step.**
Start from any law on three states. The transition rows are $(1/2,1/4,1/4)$, $(0,1/2,1/2)$
and $(1,0,0)$. For the initial state and $n$ subsequent states, the infimum mean length
among binary descriptions injective on possible paths lies between $n-4$ and $n+3$ bits.
In particular the expected optimal length per observed state tends to one, independently
of the starting law. There is no prefix constraint.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.4, pp. 265–266, asks for the limiting optimal mean
length and whether it depends on initialization. The uniform finite-block constants and
the path-counting proof are derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_state_compression_rate (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (pn : ∑ i, p i = 1) :
    let K := fun i j : Fin 3 => if i=0 then (if j=0 then (1:ℝ)/2 else 1/4)
      else if i=1 then (if j=0 then 0 else 1/2) else (if j=0 then 1 else 0)
    let T := Nat.rec (motive := fun n => Fin 3 → (Fin n → Fin 3) → ℝ) (fun _ _ => 1)
      (fun _ rec i w => K i (w 0)*rec (w 0) (Fin.tail w))
    let M := fun n (w : Fin 3 × (Fin n → Fin 3)) => p w.1 * T n w.1 w.2
    let L := fun n => sInf {l | ∃ c : (Fin 3 × (Fin n → Fin 3)) → List Bool,
      Set.InjOn c {w | 0 < M n w} ∧ (∑ w,M n w*(c w).length)=l}
    (∀ n : ℕ, (n:ℝ)-4 ≤ L n ∧ L n ≤ n+3) ∧
      Tendsto (fun n : ℕ => L n/(n+1)) atTop (𝓝 1) := by
  classical
  intro K' T M L
  have ke (i j) : K' i j=K i j := by fin_cases i <;> fin_cases j <;> norm_num [K',K,v]
  have te n i w : T n i w=path n i w := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => change K' i _*T n _ _=K i _*path n _ _;rw [ke,ih]
  have finiteBounds (n : ℕ) : (n:ℝ)-4≤L n ∧ L n≤n+3 := by
    let W := Fin 3 × (Fin n → Fin 3)
    let S := univ.filter (fun w : W => 0<M n w)
    have mass : ∑ w,M n w=1 := by
      dsimp only [M];simp_rw [te];rw [Fintype.sum_prod_type]
      simp only [← mul_sum,path_sum,mul_one,pn]
    have pos w : 0≤M n w := by dsimp only [M];rw [te];exact mul_nonneg (hp _) (weights ..).1
    have vi i : 1≤v i ∧ v i≤2 := by unfold v;split <;> norm_num
    have b (w : W) : M n w≤2/(2:ℝ)^n := by
      have pp : p w.1≤1 := (single_le_sum (fun j _ => hp j) (mem_univ w.1)).trans_eq pn
      dsimp only [M];rw [te];apply (le_div_iff₀ (by positivity)).mpr
      have z := weights n w.1 w.2
      calc _ ≤ path n w.1 w.2*2^n := by gcongr;simpa using mul_le_mul_of_nonneg_right pp z.1
           _ ≤ _ := by
             nlinarith [(mul_le_mul_of_nonneg_left (vi w.1).1
               (mul_nonneg z.1 (by positivity : 0≤(2:ℝ)^n))),z.2.1]
    have size : S.card ≤ 2^(n+3) := by
      have tot : (∑ w : W,path n w.1 w.2)=3 := by rw [Fintype.sum_prod_type];simp [path_sum]
      have h := sum_le_sum (s := S) (g := fun w => path n w.1 w.2*(2*(2:ℝ)^n))
        (f := fun _ => (1:ℝ)) fun w hw => by
          have mpos := (mem_filter.mp hw).2
          have z := weights n w.1 w.2
          have pp : 0<path n w.1 w.2 := by
            dsimp only [M] at mpos;rw [te] at mpos
            exact pos_of_mul_pos_right mpos (hp _)
          nlinarith only [z.2.2 pp,
            mul_nonneg (mul_nonneg z.1 (by positivity : 0≤(2:ℝ)^n)) (sub_nonneg.mpr (vi w.1).2)]
      have hsub := sum_le_sum_of_subset_of_nonneg (S.subset_univ)
        (f := fun w : W => path n w.1 w.2) (fun w _ _ => (weights ..).1)
      rw [← sum_mul] at h;simp only [sum_const, nsmul_eq_mul,mul_one] at h
      have ub : (S.card:ℝ)≤(2:ℝ)^(n+3) := by
        rw [pow_add];norm_num
        nlinarith [mul_le_mul_of_nonneg_right (hsub.trans_eq tot) (by positivity : 0≤2*(2:ℝ)^n)]
      exact_mod_cast ub
    let r := Fintype.equivFin ↥S
    let c := fun w : W => if h : w ∈ S then Nat.toBitsBE (n+3) (r ⟨w,h⟩).val
      else Nat.toBitsBE (n+3) 0
    have len w : (c w).length=n+3 := by dsimp only [c];split <;> simp
    have inj : Set.InjOn c {w | 0<M n w} := by
      intro x hx y hy e;have sx : x∈S := mem_filter.mpr ⟨mem_univ _,hx⟩
      have sy : y∈S := mem_filter.mpr ⟨mem_univ _,hy⟩
      have lt (z : S) : (r z).val<2^(n+3) :=
        (r z).isLt.trans_le ((Fintype.card_coe _).le.trans size)
      have eq := congrArg Nat.ofBitsBE e
      simp only [c,dite_eq_left sx,dite_eq_left sy,Nat.ofBitsBE_toBitsBE_of_lt (lt _)] at eq
      exact congrArg Subtype.val (r.injective (Fin.ext eq))
    let opts := {l | ∃ c : W → List Bool, Set.InjOn c {w | 0<M n w} ∧ (∑ w,M n w*(c w).length)=l}
    have feas : ((n+3:ℕ):ℝ) ∈ opts := ⟨c,inj,by simp only [len,← sum_mul,mass,one_mul]⟩
    have low : ∀ l∈opts, (n:ℝ)-4≤l := fun _ ⟨c,hi,e⟩ => e ▸ lower n _ pos mass b c hi
    exact ⟨le_csInf ⟨_,feas⟩ low, by simpa using csInf_le (show BddBelow opts from ⟨_,low⟩) feas⟩
  refine ⟨finiteBounds,?_⟩
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
      (tendsto_add_atTop_nat 1) |>.congr (fun n => by simp)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n : ℕ => L n/(n+1))
    (g := fun n : ℕ => 1-5*((n:ℝ)+1)⁻¹) (h := fun n : ℕ => 1+2*((n:ℝ)+1)⁻¹)
  · simpa using tendsto_const_nhds.sub (h0.const_mul 5)
  · simpa using tendsto_const_nhds.add (h0.const_mul 2)
  · intro n;rw [le_div_iff₀ (by positivity)];convert (finiteBounds n).1 using 1;field_simp;ring
  · intro n;rw [div_le_iff₀ (by positivity)];convert (finiteBounds n).2 using 1;field_simp;ring

end InformationTheory
