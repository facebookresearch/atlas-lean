/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LoadBalancing
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Selfish scheduling on two uniformly related machines

The load in units of work is the existing load sum. Dividing by the machine speed gives the
cost to a job assigned there. The comparison schedule is arbitrary, not a relaxation that
allows a fraction of a job to run on each machine.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LoadBalancing.Related

open Finset
open scoped goldenRatio

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- **Delay on a uniformly related machine.**
For finitely many jobs assigned to finitely many machines, the processing delay at a machine
is the total real weight assigned there divided by its real speed. In the scheduling game
weights are nonnegative, speeds are positive and there is no initial load.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (Acta Informatica, 2010), §1, delay model. The notation
here permits any finite number of machines. -/
noncomputable def delay (s : Fin m → ℝ) (w : ι → ℝ) (A : ι → Fin m) (j : Fin m) : ℝ :=
  load w A j / s j

/-- **Makespan with machine-dependent speeds.**
For finitely many jobs of nonnegative real weights and at least one of finitely many machines
of positive real speeds, the makespan of an assignment is the largest machine delay. Each
delay is assigned weight divided by speed; no machine starts with work already assigned.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), §1, makespan objective, extended here to an
arbitrary positive machine count. -/
noncomputable def time [NeZero m] (s : Fin m → ℝ) (w : ι → ℝ) (A : ι → Fin m) : ℝ :=
  univ.sup' univ_nonempty (delay s w A)

open scoped Classical in
/-- **Pure scheduling equilibrium for uniformly related machines.**
Each of finitely many jobs assigns its entire nonnegative real weight to one of finitely many
machines of positive real speeds. Its cost is its machine's total assigned weight divided by
that speed. At a pure equilibrium, moving just that job to any machine cannot lower its cost;
there are no initial loads or restrictions on reassignment.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), §1, pure equilibria. This formulation permits
arbitrarily many machines. -/
def Nash (s : Fin m → ℝ) (w : ι → ℝ) (A : ι → Fin m) : Prop :=
  ∀ i k, delay s w A (A i) ≤ delay s w (Function.update A i k) k

private theorem delay_le [NeZero m] (s : Fin m → ℝ) (w : ι → ℝ) (A : ι → Fin m) (j) :
    delay s w A j ≤ time s w A := le_sup' _ (mem_univ j)

/-- **A deviation test and a volume lower bound.**
The algebraic statements allow arbitrary real job weights on a finite job set, with a nonempty
finite set of machines of positive real speeds; the scheduling game uses nonnegative weights.
Every job is available to every machine, with no initial loads.
An assignment is a pure equilibrium exactly when each job's current delay is no greater than
the destination's current delay plus that job's weight divided by the destination's speed,
for every different destination. Total job weight is at most the sum of the speeds times the
makespan of any assignment, including one minimizing makespan.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), §1 and Proposition 4 (unilateral moves on two
machines). The general finite-machine test and volume inequality are proved here. -/
theorem nash_test_and_volume [NeZero m] (s : Fin m → ℝ) (hs : ∀ j, 0 < s j) (w : ι → ℝ)
    (A : ι → Fin m) : (Nash s w A ↔ ∀ i j, j ≠ A i →
      delay s w A (A i) ≤ delay s w A j + w i / s j) ∧
      ∑ i, w i ≤ (∑ j, s j) * time s w A := by
  classical
  have eval (i j) (hne : j ≠ A i) : delay s w (Function.update A i j) j =
      delay s w A j + w i / s j := by
    have h : univ.filter (fun k => Function.update A i j k = j) =
        insert i (univ.filter fun k => A k = j) := by
      ext k; by_cases e : k = i <;> simp [e,Function.update_of_ne]
    unfold delay load; rw [h,sum_insert (by simpa using Ne.symm hne),add_div,add_comm]
  constructor
  · constructor
    · intro n i j ne; rw [← eval i j ne]; exact n i j
    · intro test i j; by_cases e : j = A i
      · subst j; simp
      · rw [eval i j e]; exact test i j e
  · rw [← sum_load w A, sum_mul]; apply sum_le_sum; intro j _
    have h := (div_le_iff₀ (hs j)).mp (delay_le s w A j); simpa only [mul_comm] using h

private theorem calc_bound {x y C O : ℝ} (hx : 0 < x) (hy : 0 < y) (ho : 0 ≤ O)
    (h1 : y * C ≤ (x + y) * O) (h2 : (x + y) * C ≤ (x + 2 * y) * O) : C ≤ φ * O := by
  have p := Real.goldenRatio_pos
  have q := Real.goldenRatio_sq
  have one := Real.one_lt_goldenRatio
  by_cases h : φ * x ≤ y
  · have mult := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr one.le)
    have id : φ * x * (φ - 1) = x := by linear_combination x * q
    have b : x + y ≤ y * φ := by linarith
    have := h1.trans (mul_le_mul_of_nonneg_right b ho)
    exact (mul_le_mul_iff_right₀ hy).mp (by linarith : y*C ≤ y*(φ*O))
  · have two : 0 ≤ 2 - φ := by linarith [Real.goldenRatio_lt_two]
    have mult := mul_le_mul_of_nonneg_right (le_of_not_ge h) two
    have id : φ*x*(2-φ) = x*(φ-1) := by linear_combination -x*q
    have b : x + 2*y ≤ (x+y)*φ := by linarith
    have := h2.trans (mul_le_mul_of_nonneg_right b ho)
    exact (mul_le_mul_iff_right₀ (add_pos hx hy)).mp (by linarith : (x+y)*C ≤ (x+y)*(φ*O))

/-- **Golden-ratio upper bound for two machines of unequal or equal speeds.**
Suppose finitely many jobs have nonnegative real weights. Every job may choose either of two
initially empty machines of arbitrary positive real speeds and pays the total assigned weight
on its chosen machine divided by that machine's speed. For every pure Nash assignment its
makespan is at most $(1+\sqrt{5})/2$ times the makespan of any comparison assignment.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), §1, Theorem 1, no-initial-load case. This is the
uniform upper bound from its speed-dependent formula, not a formula at each fixed ratio. -/
theorem golden_bound (s : Fin 2 → ℝ) (hs : ∀ j, 0 < s j) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : ι → Fin 2) (eq : Nash s w A) (B : ι → Fin 2) : time s w A ≤ φ * time s w B := by
  classical
  apply sup'_le; intro j _
  let k : Fin 2 := 1-j
  have diff : k ≠ j := by fin_cases j <;> decide
  have other (v : Fin 2) (h : v ≠ j) : v = k := by fin_cases j <;> fin_cases v <;> simp_all [k]
  have sum2 (f : Fin 2 → ℝ) : ∑ u, f u = f j + f k := by
    fin_cases j <;> simp [Fin.sum_univ_two,k,add_comm]
  let C := delay s w A j
  let O := time s w B
  have Cdef : C * s j = load w A j := div_mul_cancel₀ _ (hs j).ne'
  have Onn : 0 ≤ O := (div_nonneg (load_nonneg hw B j) (hs j).le).trans (delay_le s w B j)
  have Ophi : O ≤ φ*O := by nlinarith [mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) Onn]
  by_cases hmove : ∃ i, A i = j ∧ B i ≠ j
  · obtain ⟨i,hi,hb⟩ := hmove; have bk := other (B i) hb
    have lew (D : ι → Fin 2) : w i ≤ load w D (D i) := by
      unfold load; exact single_le_sum (f := w) (fun k _ => hw k) (by simp)
    have wj := lew A; rw [hi] at wj
    have wk := lew B; rw [bk] at wk
    have bo := (div_le_iff₀ (hs k)).mp (delay_le s w B k)
    have vol := (nash_test_and_volume s hs w B).2; rw [sum2,← sum_load w A,sum2] at vol
    have dev := (nash_test_and_volume s hs w A).1.mp eq i k (hi ▸ diff)
    rw [hi] at dev; change C ≤ load w A k / s k + w i / s k at dev
    rw [← add_div,le_div_iff₀ (hs k)] at dev
    apply calc_bound (hs j) (hs k) Onn
    · linarith
    · linarith
  · have sub : (univ.filter fun i => A i = j) ⊆ univ.filter fun i => B i = j := by
      intro i hi; simp only [mem_filter,mem_univ,true_and] at *
      exact not_ne_iff.mp fun e => hmove ⟨i,hi,e⟩
    have hle : load w A j ≤ load w B j := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)
    exact ((div_le_div_of_nonneg_right hle (hs j).le).trans (delay_le s w B j)).trans Ophi

private theorem time_two (s : Fin 2 → ℝ) (w : ι → ℝ) (D : ι → Fin 2) :
    time s w D = max (delay s w D 0) (delay s w D 1) := by
  apply le_antisymm
  · apply sup'_le; intro k _; fin_cases k
    · exact le_max_left ..
    · exact le_max_right ..
  · exact max_le (delay_le _ _ _ _) (delay_le _ _ _ _)

/-- **Two jobs attain the golden-ratio loss.**
There are two positive real job weights, two positive real speeds and two assignments to the
initially empty machines with the following properties. One assignment is a pure equilibrium:
changing just one job does not improve its delay. Its makespan is $(1+\sqrt{5})/2$. The other
assignment has makespan one and minimizes makespan over all assignments. Delay is total weight
on the chosen machine divided by speed; either job may use either machine.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), Theorem 1 and §2, Table 2, instance J2 at the
golden-ratio speed, with Proposition 3 and Lemma 1. -/
theorem golden_attained : ∃ s w : Fin 2 → ℝ, (∀ j, 0 < s j) ∧ (∀ i, 0 < w i) ∧
    ∃ A B : Fin 2 → Fin 2, Nash s w A ∧ time s w A = φ ∧ time s w B = 1 ∧
      ∀ D : Fin 2 → Fin 2, time s w B ≤ time s w D := by
  classical
  let s : Fin 2 → ℝ := ![1,φ]
  let w : Fin 2 → ℝ := ![φ,1]
  let A : Fin 2 → Fin 2 := id
  let B : Fin 2 → Fin 2 := ![1,0]
  have lt := Real.one_lt_goldenRatio; have pos := Real.goldenRatio_pos
  have prod : φ * φ = φ + 1 := by nlinarith only [Real.goldenRatio_sq]
  have hs (j) : 0 < s j := by fin_cases j <;> simp [s,pos]
  have hw (i) : 0 < w i := by fin_cases i <;> simp [w,pos]
  have L (D : Fin 2 → Fin 2) (j) : load w D j =
      (if D 0 = j then φ else 0) + (if D 1 = j then 1 else 0) := by
    simp [load,sum_filter,Fin.sum_univ_two,w]
  have unit : 1/φ ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have nash : Nash s w A := by
    apply (nash_test_and_volume s hs w A).1.mpr
    intro i j ne; fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
    · change load w A 0 / 1 ≤ load w A 1 / φ + φ / φ
      rw [L,L]; simp only [A,id_eq,Fin.reduceEq,ite_false,
        ite_true,zero_add,add_zero,div_one,div_self pos.ne']
      have e : φ ≤ (1 + φ) / φ := (le_div_iff₀ pos).mpr (by linarith only [prod])
      rw [add_div 1 φ φ, div_self pos.ne'] at e
      exact e
    · change load w A 1 / φ ≤ load w A 0 / 1 + 1 / 1
      rw [L,L]; simp only [A,id_eq,Fin.reduceEq,ite_false,ite_true,zero_add,add_zero,div_one]
      linarith
  have tA : time s w A = φ := by
    rw [time_two]; change max (load w A 0 / 1) (load w A 1 / φ) = φ
    rw [L,L]; simpa only [A,id_eq,Fin.reduceEq,ite_false,ite_true,add_zero,zero_add,div_one]
      using max_eq_left (unit.trans lt.le)
  have tB : time s w B = 1 := by rw [time_two]; simp [delay,L,s,B,pos.ne']
  refine ⟨s,w,hs,hw,A,B,nash,tA,tB,?_⟩
  intro D; rw [tB]
  have h := golden_bound s hs w (fun i => (hw i).le) A nash D
  rw [tA] at h; exact (mul_le_mul_iff_right₀ pos).mp (by simpa : φ*1 ≤ φ*time s w D)

/-- **Speed-sensitive upper bound from the faster machine's capacity.**
Let two initially empty machines have real speeds $1$ and $r\ge1$. Every job in a finite set
has nonnegative real weight and can choose either machine. Each job pays its machine's total
weight divided by speed. The makespan of a pure Nash assignment is at most $1+1/r$ times that
of any comparison assignment. For $r\ge(1+\sqrt5)/2$ this factor is attained.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), §1, Theorem 1, upper branch of the no-initial-load
case. The bound is valid, but not asserted to be sharp, at smaller speeds. -/
theorem fast_bound (r : ℝ) (hr : 1 ≤ r) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {A : ι → Fin 2} (eq : Nash ![1, r] w A) (B : ι → Fin 2) :
    time ![1, r] w A ≤ ((1 + r) / r) * time ![1, r] w B := by
  classical
  have pos : 0 < r := by linarith
  let s : Fin 2 → ℝ := ![1, r]
  have hs (j) : 0 < s j := by fin_cases j <;> simp [s,pos]
  have vol := (nash_test_and_volume s hs w B).2
  rw [Fin.sum_univ_two,← sum_load w A,Fin.sum_univ_two] at vol
  change load w A 0 + load w A 1 ≤ (1+r) * time s w B at vol
  change time s w A ≤ _; rw [time_two]; apply max_le
  · change load w A 0 / 1 ≤ _; rw [div_one]
    by_cases someone : ∃ i, A i = 0
    · obtain ⟨i,h⟩ := someone
      have d := (nash_test_and_volume s hs w A).1.mp eq i 1 (by rw [h]; decide)
      rw [h] at d; change load w A 0 / 1 ≤ load w A 1 / r + w i / r at d
      rw [div_one,← add_div,le_div_iff₀ pos] at d
      have one : w i ≤ load w A 0 := by
        unfold load; apply single_le_sum (f := w) (fun k _ => hw k); simp [h]
      rw [div_mul_eq_mul_div,le_div_iff₀ pos]; change _ ≤ (1+r) * time s w B; linarith
    · have empty : univ.filter (fun i => A i = 0) = ∅ := by
        ext i; simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        exact fun h => someone ⟨i,h⟩
      have on : 0 ≤ time s w B :=
        (div_nonneg (load_nonneg hw B 0) (hs 0).le).trans (delay_le _ _ _ _)
      simp only [load,empty,sum_empty]; exact mul_nonneg (by positivity) on
  · change load w A 1 / r ≤ _; rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right pos]
    change _ ≤ (1+r) * time s w B; linarith [load_nonneg hw A 0]

/-- **Sharp inefficiency at each speed ratio at least the golden ratio.**
Give the two initially empty machines speeds $1$ and $r\ge(1+\sqrt5)/2$. Among finite instances
with nonnegative real job weights, the worst pure equilibrium has makespan exactly $1+1/r$
times the optimal makespan, in the sense of a universal bound and an attaining three-job
instance with positive optimum. Every job may choose either machine, and its delay equals
that machine's total assigned weight divided by speed. One job may have weight zero at the
endpoint; the golden-ratio example above uses only two jobs of strictly positive weights.

Source: L. Epstein, [author's manuscript](https://math.haifa.ac.il/lea/spoa_rel_revised4.pdf),
*Equilibria for two parallel links* (2010), Theorem 1, Table 1 (no initial load, upper speed
range), and §2, Table 2, instance J6. -/
theorem high_speed_sharp (r : ℝ) (hr : φ ≤ r) :
    (∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ∀ A B : Fin n → Fin 2,
      Nash ![1, r] w A → time ![1, r] w A ≤ (1 + r⁻¹) * time ![1, r] w B) ∧
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ A B : Fin 3 → Fin 2,
      Nash ![1, r] w A ∧ time ![1, r] w B = r ∧ time ![1, r] w A = (1 + r⁻¹) * r ∧
        ∀ D : Fin 3 → Fin 2, time ![1, r] w B ≤ time ![1, r] w D := by
  classical
  have one := Real.one_lt_goldenRatio.trans_le hr
  have pos : 0 < r := by linarith
  have fac : (1 + r) / r = 1 + r⁻¹ := by field_simp; ring
  refine ⟨fun n w h A B e => fac ▸ fast_bound r one.le w h e B, ?_⟩
  let s : Fin 2 → ℝ := ![1, r]
  let w : Fin 3 → ℝ := ![r+1,r,r*r-r-1]
  let A : Fin 3 → Fin 2 := ![0,1,1]
  let B : Fin 3 → Fin 2 := ![1,0,1]
  have third : 0 ≤ r*r-r-1 := by
    nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ r + φ - 1 by linarith [Real.goldenRatio_pos])]
  have hs (i) : 0 < s i := by fin_cases i <;> simp [s,pos]
  have hw (i) : 0 ≤ w i := by
    fin_cases i
    · change 0 ≤ r+1; linarith
    · exact pos.le
    · exact third
  have el (D : Fin 3 → Fin 2) (j) : load w D j =
      (if D 0 = j then r+1 else 0) + (if D 1 = j then r else 0) +
        (if D 2 = j then r*r-r-1 else 0) := by simp [load,sum_filter,Fin.sum_univ_three,w,add_assoc]
  have a0 : delay s w A 0 = r+1 := by simp [delay,el,s,A]
  have a1 : delay s w A 1 = (r*r-1)/r := by simp [delay,el,s,A]; ring
  have b0 : delay s w B 0 = r := by simp [delay,el,s,B]
  have b1 : delay s w B 1 = r := by simp [delay,el,s,B]
  have small : (r*r-1)/r ≤ r+1 := (div_le_iff₀ pos).mpr (by nlinarith)
  have ne : Nash s w A := by
    apply (nash_test_and_volume s hs w A).1.mpr
    intro i j e; fin_cases i <;> fin_cases j <;> try exact (e rfl).elim
    · change delay s w A 0 ≤ delay s w A 1 + (r+1)/r
      rw [a0,a1,← add_div,le_div_iff₀ pos]; linarith
    · change delay s w A 1 ≤ delay s w A 0 + r/1
      rw [a1,a0,div_one]; linarith
    · change delay s w A 1 ≤ delay s w A 0 + (r*r-r-1)/1
      rw [a1,a0,div_one]; linarith
  have ta : time s w A = r+1 := by rw [time_two,a0,a1,max_eq_left small]
  have tb : time s w B = r := by rw [time_two,b0,b1,max_self]
  have prod : (1+r⁻¹)*r = r+1 := by field_simp
  refine ⟨w,hw,A,B,ne,tb,ta.trans prod.symm,?_⟩
  intro D
  have lower := fast_bound r one.le w hw ne D
  rw [fac,ta,← prod] at lower
  change time s w B ≤ time s w D; rw [tb]
  exact (mul_le_mul_iff_right₀ (show 0 < 1+r⁻¹ by positivity)).mp lower

end MathlibExt.GameTheory.LoadBalancing.Related
