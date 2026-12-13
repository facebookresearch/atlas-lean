/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Turnover with capped customer acquisition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AcquisitionCapChurn

/-- **Net stationary receipts at two acquisition intensities.** A provider acquires
users from its rival at rate $x$ per rival subscriber and loses its own at rate $y$.
The steady fraction it serves is $x/(x+y)$ when the rival rate is positive. It earns
margin $m$ per subscriber and spends $x²$ per rival subscriber on acquisition, both
per unit time. A provider can reduce its own intensity to zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
strategies. The stationary flows and marketing bills are specified here. -/
def net (m x y : ℝ) := (m * x - y * x ^ 2) / (x + y)

/-- **Turnover reverses along strict acquisition equilibria as a common cap is relaxed.**
Keep margins fixed at eight and five. For $1≤r≤2$ put $q=\sqrt{5/(1+2r)}$ and
set both firms' cap to $K=rq$. It rises strictly with $r$. In the exhibited strict
equilibrium the first firm uses the cap and its rival uses $q$. The first firm's
share increases as $r/(1+r)$, but the rate of switches in both directions together
is uniquely highest along this family at the golden ratio, not at its largest cap.
No selection assertion about other equilibria is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the unilateral
comparison. The cap family and its turnover maximum are derived here. -/
theorem acquisition :
    let Q := fun r : ℝ => Real.sqrt (5 / (1 + 2 * r)); let K := fun r => r * Q r
    let move := fun r => 2 * K r * Q r / (K r + Q r); let g := (1 + Real.sqrt 5) / 2
    let I := Set.Icc (1 : ℝ) 2
    g ∈ I ∧ (∀ r ∈ I,∀ s ∈ I, r<s → K r<K s) ∧ ∀ r ∈ I,
      Q r ∈ Set.Icc 0 (K r) ∧ K r / (K r + Q r)=r / (1 + r) ∧
        (∀ z ∈ Set.Icc 0 (K r), net 8 z (Q r)≤net 8 (K r) (Q r) ∧
          (net 8 z (Q r)=net 8 (K r) (Q r) ↔ z=K r)) ∧
        (∀ z ∈ Set.Icc 0 (K r), net 5 z (K r)≤net 5 (Q r) (K r) ∧
          (net 5 z (K r)=net 5 (Q r) (K r) ↔ z=Q r)) ∧
        move r≤move g ∧ (move r=move g ↔ r=g) := by
  intro Q K move g I
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ)≤5); have nn := Real.sqrt_nonneg (5 : ℝ)
  have root : g ^ 2=g + 1 := by dsimp [g]; nlinarith only [sq]
  have gi : g ∈ I := by constructor <;> dsimp [g] <;> nlinarith
  have qp r (lo : r ∈ I) : 0<Q r := by
    apply Real.sqrt_pos.2; exact div_pos (by norm_num) (by linarith [lo.1])
  have law r (lo : r ∈ I) : (Q r) ^ 2 * (1 + 2 * r)=5 := by
    have pos : 0<1 + 2 * r := by linarith [lo.1]
    dsimp [Q]; rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ pos.ne']
  have squareK r (hr : r ∈ I) : (K r) ^ 2=5 * r ^ 2 / (1 + 2 * r) := by
    apply (eq_div_iff (by linarith [hr.1])).2; dsimp [K]
    nlinarith only [congrArg (fun x : ℝ => r ^ 2 * x) (law r hr)]
  have strict {m u v z : ℝ} (vp : 0<v) (up : 0≤u) (zp : 0≤z)
      (prof : 0<(u - z) * (m - u * z - (u + z) * v)) : net m z v<net m u v := by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [mul_pos vp prof]
  let curve := fun z : ℝ => 20 * z ^ 2 / ((1 + z) ^ 2 * (1 + 2 * z))
  have score z (hz : z ∈ I) : (move z) ^ 2=curve z := by
    have pos := qp z hz; have left : 0<z := by linarith [hz.1]
    have x : move z=2 * z * Q z / (z + 1) := by
      dsimp [move, K]; field_simp
    rw [x]; dsimp [curve]; field_simp
    nlinarith only [congrArg (fun x : ℝ => 4 * (1 + z) ^ 2 * x) (law z hz)]
  have rising r (hr : r ∈ I) : 0<move r := by
    have rp : 0<r := by linarith [hr.1]
    have q := qp r hr; dsimp [move, K]; positivity
  refine ⟨gi, ?_, ?_⟩
  · intro r hr s hs rs; have S := qp s hs
    have kp : 0<K s := by dsimp [K]; exact mul_pos (by linarith [hs.1]) S
    by_contra! back; have sqs := mul_self_le_mul_self kp.le back
    have ss : (K s) ^ 2≤(K r) ^ 2 := by nlinarith only [sqs]
    rw [squareK s hs, squareK r hr] at ss
    have cc := (div_le_div_iff₀ (by linarith [hs.1]) (by linarith [hr.1])).1 ss
    have rn : 0<r := by linarith [hr.1]
    have sn : 0<s := by linarith [hs.1]
    have sum : 0<s + r + 2 * s * r := by positivity
    nlinarith only [cc, mul_pos (sub_pos.mpr rs) sum]
  · intro r hr; let q := Q r; let k := K r; have pos : 0<q := qp r hr
    have rpos : 0<r := by linarith [hr.1]
    have kp : 0<k := mul_pos rpos pos
    have kq : q≤k := by dsimp [k, K]; nlinarith only [mul_nonneg (sub_nonneg.mpr hr.1) pos.le]
    have weak : q ^ 2 + 2 * k * q=5 := by dsimp [k, K, q]; nlinarith only [law r hr]
    have strong : k ^ 2 + 2 * k * q≤8 := by
      have h : 5 * r ^ 2 + 10 * r≤8 * (1 + 2 * r) := by
        have h5 : 0≤5 * r + 4 := by linarith [hr.1]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos h5 (sub_nonpos.mpr hr.2)]
      dsimp [k, K, q]; nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Q r)), law r hr]
    have sc : K r / (K r + Q r)=r / (1 + r) := by
      have hp : 0<Q r := pos
      apply (div_eq_div_iff (ne_of_gt (add_pos kp pos)) (by positivity)).2
      dsimp [K]; ring
    refine ⟨⟨pos.le, kq⟩, sc, ?_, ?_, ?_, ?_⟩
    · intro z hz; by_cases e : z=k
      · rw [e]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
      · have lt := lt_of_le_of_ne hz.2 e
        have a : 0<8 - k * z - (k + z) * q := by
          nlinarith only [strong, mul_pos (sub_pos.mpr lt) (add_pos kp pos)]
        have cmp := strict pos kp.le hz.1 (mul_pos (sub_pos.mpr lt) a)
        exact ⟨cmp.le, iff_of_false cmp.ne e⟩
    · intro z hz; by_cases e : z=q
      · rw [e]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
      · have pro : 0<(q - z) * (5 - q * z - (q + z) * k) := by
          rw [← weak]
          have delta := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e))
          nlinarith only [mul_pos delta (add_pos pos kp)]
        have cmp := strict kp pos.le hz.1 pro; exact ⟨cmp.le, iff_of_false cmp.ne e⟩
    all_goals
      have gr : 0<g := by linarith [gi.1]
      have d := show 0<(1 + r) ^ 2 * (1 + 2 * r) by positivity
      have f := show 0<(1 + g) ^ 2 * (1 + 2 * g) by positivity
      have diff : g ^ 2 * ((1 + r) ^ 2 * (1 + 2 * r)) - r ^ 2 * ((1 + g) ^ 2 * (1 + 2 * g))=
          (r - g) ^ 2 * (2 * g ^ 2 * r + 1) := by
        linear_combination (2 * (g + 1) * r * (r - g)) * root
      have peak (e : r≠g) : move r<move g := by
        have factor : 0<2 * g ^ 2 * r + 1 := by positivity
        have C : curve r<curve g := (div_lt_div_iff₀ d f).2 (by
          nlinarith only [diff, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) factor])
        rw [← score r hr,← score g gi] at C; nlinarith only [C, rising r hr, rising g gi]
    · by_cases e : r=g
      · rw [e]
      · exact (peak e).le
    · constructor
      · intro eq; by_contra e; exact (peak e).ne eq
      · rintro rfl; rfl

end MathlibExt.GameTheory.AcquisitionCapChurn
