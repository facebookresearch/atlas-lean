/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

namespace InformationTheory

open Finset Real

/-- **Minimum output Rényi divergence of two product channels.**
Fix order $a>1$ and finite nonempty input and output alphabets. Two competing experiments
each use two channels independently given their input pair. All transition probabilities are
strictly positive. Each experiment can choose its own input law, allowing dependence between
its two inputs. The infimum of output divergence is the sum of the two single-use infima.
Here $D_a(p\Vert q)=\log(\sum_y q_y(p_y/q_y)^a)/(a-1)$, in nats; the infima range over all
input probability laws, not just point masses. Product input laws suffice for this infimum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.12, Proposition 7.25, infimum identity (7.80), p. 146, for two uses
with positive finite rows and order greater than one.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem renyi_product_channel_separation {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (A B C D : X → Y → ℝ)
    (pos : ∀ K ∈ ({A,B,C,D} : Set (X → Y → ℝ)), ∀ x y, 0 < K x y)
    (norm : ∀ K ∈ ({A,B,C,D} : Set (X → Y → ℝ)), ∀ x, ∑ y, K x y = 1) {a : ℝ} (ha : 1 < a) :
    let law := fun r : X → ℝ => (∀ x, 0 ≤ r x) ∧ ∑ x, r x = 1
    let pair := fun r : X → X → ℝ => (∀ x z, 0 ≤ r x z) ∧ ∑ x, ∑ z, r x z = 1
    let mix := fun (K : X → Y → ℝ) (r : X → ℝ) y => ∑ x, r x*K x y
    let mom := fun (p q : Y → ℝ) => ∑ y, q y*(p y/q y)^a
    let R := fun K L => {v : ℝ | ∃ p q, law p ∧ law q ∧ v = log (mom (mix K p) (mix L q))/(a-1)}
    let out := fun (K L : X → Y → ℝ) (r : X → X → ℝ) y b => ∑ x, ∑ z, r x z*K x y*L z b
    let V := {v : ℝ | ∃ p q, pair p ∧ pair q ∧ v = log (∑ y, mom (out A B p y) (out C D q y))/(a-1)}
    sInf V = sInf (R A C) + sInf (R B D) := by
  classical
  intro law pair mix mom R out V
  let Ks : Set (X → Y → ℝ) := {A,B,C,D}
  have A0 : A ∈ Ks := by simp [Ks]
  have B0 : B ∈ Ks := by simp [Ks]
  have C0 : C ∈ Ks := by simp [Ks]
  have D0 : D ∈ Ks := by simp [Ks]
  have aa : 0 < a-1 := sub_pos.mpr ha
  have base : ∃ p, law p := ⟨fun x => if x=Classical.arbitrary X then 1 else 0,by
    constructor
    · intro x; by_cases e : x = Classical.arbitrary X <;> simp [e]
    · simp⟩
  have mp K (h : K ∈ Ks) p (hp : law p) y : 0 < mix K p y := by
    have someP : ∃ x, 0 < p x := by
      by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith [hp.2]
    obtain ⟨i,hi⟩ := someP; exact sum_pos' (fun x _ => mul_nonneg (hp.1 x) (pos K h x y).le)
      ⟨i,mem_univ _,mul_pos hi (pos K h i y)⟩
  have mn K (h : K ∈ Ks) p (hp : law p) : ∑ y, mix K p y = 1 := by
    dsimp only [mix]; rw [sum_comm]; simp only [← mul_sum,norm K h,mul_one,hp.2]
  have mpos (p q : Y → ℝ) (h : ∀ y, 0 < p y) (g : ∀ y, 0 < q y) : 0 < mom p q :=
    sum_pos (fun y _ => mul_pos (g _) (rpow_pos_of_pos (div_pos (h _) (g _)) _)) univ_nonempty
  have moment1 (p q : Y → ℝ) (h : ∀ y, 0 < p y) (g : ∀ y, 0 < q y)
      (pn : ∑ y, p y=1) (qn : ∑ y, q y=1) : 1 ≤ mom p q := by
    have j := (convexOn_rpow ha.le).map_sum_le (t := univ) (w := q) (p := fun y => p y/q y)
      (fun y _ => (g y).le) qn (fun y _ => div_nonneg (h _).le (g _).le)
    simpa only [smul_eq_mul,mul_div_cancel₀ _ (g _).ne',pn,one_rpow] using j
  have bdd K L (h : K ∈ Ks) (g : L ∈ Ks) : BddBelow (R K L) := by
    refine ⟨0,?_⟩; rintro _ ⟨p,q,hp,hq,rfl⟩
    exact div_nonneg (log_nonneg
      (moment1 _ _ (mp K h p hp) (mp L g q hq) (mn K h p hp) (mn L g q hq))) aa.le
  have ne K L : (R K L).Nonempty :=
    ⟨_,base.choose,base.choose,base.choose_spec,base.choose_spec,rfl⟩
  let marginal := fun r : X → X → ℝ => fun x => ∑ z, r x z
  have marg r (h : pair r) : law (marginal r) := ⟨fun x => sum_nonneg fun z _ => h.1 x z,h.2⟩
  let posterior := fun K r y z => (∑ x, r x z*K x y)/mix K (marginal r) y
  have post K r (hK : K ∈ Ks) (hr : pair r) y : law (posterior K r y) := by
    have m := mp K hK _ (marg r hr) y
    refine ⟨fun z => div_nonneg
      (sum_nonneg fun x _ => mul_nonneg (hr.1 x z) (pos K hK x y).le) m.le,?_⟩
    dsimp only [posterior]; rw [← sum_div,sum_comm]; simp_rw [← sum_mul]; exact div_self m.ne'
  have split K L r (hK : K ∈ Ks) (hr : pair r) y b : out K L r y b =
      mix K (marginal r) y * mix L (posterior K r y) b := by
    have m := mp K hK _ (marg r hr) y
    change (∑ x, ∑ z, r x z*K x y*L z b) = _; rw [sum_comm]; dsimp only [mix,posterior]
    rw [mul_sum]; apply sum_congr rfl; intro z _; rw [← sum_mul]
    change _ = mix K (marginal r) y*((_ / mix K (marginal r) y)*_)
    field_simp [m.ne']
  have scale (s t : ℝ) (p q : Y → ℝ) (hs : 0<s) (ht : 0<t) (pp : ∀ y, 0<p y) (qq : ∀ y, 0<q y) :
      mom (fun y => s*p y) (fun y => t*q y) = t*(s/t)^a*mom p q := by
    dsimp only [mom]; rw [mul_sum]; apply sum_congr rfl; intro y _
    rw [mul_div_mul_comm,mul_rpow (div_pos hs ht).le (div_pos (pp _) (qq _)).le]; ring
  have lower : ∀ v ∈ V, sInf (R A C)+sInf (R B D) ≤ v := by
    rintro _ ⟨p,q,hp,hq,rfl⟩
    let s := mix A (marginal p); let t := mix C (marginal q)
    let G := fun y => mom (mix B (posterior A p y)) (mix D (posterior C q y))
    have s0 := mp A A0 _ (marg p hp); have t0 := mp C C0 _ (marg q hq)
    have g0 y : 0 < G y := mpos _ _ (mp B B0 _ (post _ _ A0 hp y)) (mp D D0 _ (post _ _ C0 hq y))
    obtain ⟨y,_,min⟩ := exists_min_image univ G univ_nonempty
    have factor z : mom (out A B p z) (out C D q z) = t z*(s z/t z)^a*G z := by
      rw [show out A B p z = _ from funext (split A B p A0 hp z),
        show out C D q z = _ from funext (split C D q C0 hq z)]
      apply scale _ _ _ _ (s0 _) (t0 _) (mp B B0 _ (post _ _ A0 hp z))
        (mp D D0 _ (post _ _ C0 hq z))
    have mle : mom s t*G y ≤ ∑ z, mom (out A B p z) (out C D q z) := by
      change (∑ z, t z*(s z/t z)^a)*G y ≤ ∑ z, mom (out A B p z) (out C D q z)
      rw [sum_mul]; apply sum_le_sum; intro z hz; rw [factor]; exact mul_le_mul_of_nonneg_left
        (min z hz) (mul_pos (t0 _) (rpow_pos_of_pos (div_pos (s0 _) (t0 _)) _)).le
    have l := log_le_log (mul_pos (mpos _ _ s0 t0) (g0 y)) mle
    rw [log_mul (mpos _ _ s0 t0).ne' (g0 y).ne'] at l
    have l1 := csInf_le (bdd A C A0 C0) (show log (mom s t)/(a-1) ∈ R A C from
      ⟨_,_,marg p hp,marg q hq,rfl⟩)
    have l2 := csInf_le (bdd B D B0 D0) (show log (G y)/(a-1) ∈ R B D from
      ⟨_,_,post _ _ A0 hp y,post _ _ C0 hq y,rfl⟩)
    exact (add_le_add l1 l2).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right l aa.le)
  have product : ∀ u ∈ R A C, ∀ v ∈ R B D, u+v ∈ V := by
    rintro _ ⟨p,q,hp,hq,rfl⟩ _ ⟨r,s,hr,hs,rfl⟩
    have ok (p r) (hp : law p) (hr : law r) : pair (fun x z => p x*r z) :=
      ⟨fun x z => mul_nonneg (hp.1 _) (hr.1 _),by
      simp only [← mul_sum,hr.2,mul_one,hp.2]⟩
    refine ⟨_,_,ok p r hp hr,ok q s hq hs,?_⟩
    have op K L p r y : out K L (fun x z => p x*r z) y = fun b => mix K p y * mix L r b := by
      funext b; dsimp [out,mix]; rw [sum_mul]; apply sum_congr rfl; intro x _; rw [mul_sum]
      apply sum_congr rfl; intro z _; ring
    simp_rw [op,scale _ _ _ _ (mp A A0 p hp _) (mp C C0 q hq _)
      (mp B B0 r hr) (mp D D0 s hs),← sum_mul]
    rw [← add_div,log_mul (mpos _ _ (mp A A0 p hp) (mp C C0 q hq)).ne'
      (mpos _ _ (mp B B0 r hr) (mp D D0 s hs)).ne']
  have nv : V.Nonempty := ⟨_,product _ (ne A C).choose_spec _ (ne B D).choose_spec⟩
  refine le_antisymm ?_ (le_csInf nv lower)
  have ub u (hu : u ∈ R A C) : sInf V-u ≤ sInf (R B D) := le_csInf (ne B D) fun v hv =>
    sub_le_iff_le_add'.mpr (csInf_le ⟨_,lower⟩ (product u hu v hv))
  have h := le_csInf (ne A C) (fun u hu => show sInf V-sInf (R B D) ≤ u by linarith [ub u hu])
  linarith

end InformationTheory
