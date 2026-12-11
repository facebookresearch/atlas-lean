/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **Testing independence after compression is limited by the transmitted information.**
Let $(X,Y)$ have a positive law on finite nonempty alphabets. Under the competing hypothesis
$X,Y$ are independent with those same marginals. A positive finite-message encoder uses $X$
alone; a randomized test uses just its message $W$ and $Y$. Write $a,b$ for its acceptance
probabilities under the joint and independent laws. The latter law induces exactly the product
of the message and observation marginals. For test probabilities strictly between zero and
one, $a\log(1/b)\le I(W;Y)+h(a)$, where $h$ is binary entropy in nats. The sharper bound
$d(a\Vert b)\le I(W;Y)$ holds as well. A sample block may be treated as a single observation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §16.5, Theorem 16.6, finite-block converse in its proof, p. 327. The proof
compares a compressed independence test against the product of its marginals and gives a block
exponent bound using the constant $\log 2$. The finite positive stochastic-encoder version with
binary divergence and the acceptance-dependent entropy correction in nats is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem compressed_independence_converse {X Y W : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [Fintype W] [Nonempty W] (p : X → Y → ℝ) (E : X → W → ℝ)
    (pp : ∀ x y, 0 < p x y) (pn : ∑ x, ∑ y, p x y = 1) (ep : ∀ x w, 0 < E x w)
    (en : ∀ x, ∑ w, E x w = 1) (t : W × Y → ℝ) (ht : ∀ z, t z ∈ Set.Ioo 0 1) :
    let xlaw := fun x => ∑ y, p x y
    let ylaw := fun y => ∑ x, p x y
    let wlaw := fun w => ∑ x, xlaw x * E x w
    let P := fun z : W × Y => ∑ x, p x z.2 * E x z.1
    let Q := fun z : W × Y => ∑ x, (xlaw x * ylaw z.2) * E x z.1
    let a := ∑ z, P z * t z
    let b := ∑ z, Q z * t z
    let I := ∑ z, P z * log (P z / (wlaw z.1 * ylaw z.2))
    (∀ z, Q z = wlaw z.1 * ylaw z.2) ∧
    a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) ≤ I ∧
      a * log (1 / b) ≤ I - a * log a - (1 - a) * log (1 - a) := by
  intro xl yl wl P Q a b I
  have eq z : Q z=wl z.1*yl z.2 := by
    dsimp [Q,wl]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  have marg w : ∑ y,P (w,y)=wl w := by dsimp [P,wl,xl]; rw [sum_comm]; simp_rw [← sum_mul]
  have normP : ∑ z,P z=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [marg]
    dsimp only [wl]
    rw [sum_comm]
    simp_rw [← mul_sum,en,mul_one]
    exact pn
  have nY : ∑ y,yl y=1 := by dsimp only [yl]; rw [sum_comm,pn]
  have nW : ∑ w,wl w=1 := by rw [← normP,Fintype.sum_prod_type]; simp_rw [marg]
  have normQ : ∑ z,Q z=1 := by rw [Fintype.sum_prod_type]; simp_rw [eq,← mul_sum,nY,mul_one,nW]
  have posP z : 0<P z := sum_pos (fun x _ => mul_pos (pp _ _) (ep _ _)) univ_nonempty
  have posQ z : 0<Q z := sum_pos (fun x _ => mul_pos
    (mul_pos (sum_pos (fun y _ => pp _ y) univ_nonempty)
      (sum_pos (fun x _ => pp x _) univ_nonempty)) (ep _ _)) univ_nonempty
  have part (r : W × Y → ℝ) (pr : ∀ z, 0<r z) (nr : ∑ z,r z=1) :
      (∑ z,r z*(1-t z))=1-(∑ z,r z*t z) ∧ 0<(∑ z,r z*t z) ∧ 0<(∑ z,r z*(1-t z)) := by
    refine ⟨by simp_rw [mul_sub,mul_one,sum_sub_distrib,nr],
      sum_pos (fun z _ => mul_pos (pr _) (ht _).1) univ_nonempty,
      sum_pos (fun z _ => mul_pos (pr _) (sub_pos.mpr (ht _).2)) univ_nonempty⟩
  have ppart := part P posP normP; have qpart := part Q posQ normQ
  have ls (f : W × Y → ℝ) (f0 : ∀ z,0<f z) :=
    sum_mul_log_sum_div_sum_le_sum_mul_log_div univ
       (fun z => P z*f z) (fun z => Q z*f z)
      (fun z _ => (mul_pos (posP _) (f0 _)).le) (fun z _ => mul_pos (posQ _) (f0 _))
  have h1 := ls t (fun z => (ht z).1)
  have h0 := ls (fun z => 1-t z) (fun z => sub_pos.mpr (ht z).2)
  rw [ppart.1,qpart.1] at h0
  have f z (c : ℝ) (hc : 0<c) : P z*c/(Q z*c)=P z/Q z := by field_simp [hc.ne']
  simp only [f _ _ (ht _).1] at h1; simp only [f _ _ (sub_pos.mpr (ht _).2)] at h0
  have sum : (∑ z,P z*t z*log (P z/Q z))+(∑ z,P z*(1-t z)*log (P z/Q z))=I := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro z _; rw [eq]; ring
  have bound : a*log (a/b)+(1-a)*log ((1-a)/(1-b))≤I := by dsimp only [a,b]; linarith
  refine ⟨eq,bound,?_⟩; have a0 : 0<a := ppart.2.1; have b0 : 0<b := qpart.2.1
  have a1 : 0<1-a := ppart.1 ▸ ppart.2.2; have b1 : 0<1-b := qpart.1 ▸ qpart.2.2
  rw [log_div a0.ne' b0.ne',log_div a1.ne' b1.ne'] at bound; rw [one_div,log_inv]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos a1.le (log_nonpos b1.le (by linarith))]

end InformationTheory
