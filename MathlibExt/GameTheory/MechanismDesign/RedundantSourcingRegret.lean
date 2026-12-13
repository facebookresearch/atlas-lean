/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Reserving redundant supply without knowing the outage dependence -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RedundantSourcingRegret

/-- **Procurement expense for a unit requirement under paired outages.** Source
availability has common marginal $p$. The probability of just the first source
being available, and likewise of just the second, is $u$. Reserve $x,y$ units,
each between zero and one, without requiring their sum to be one. Pay $c$ per unit
reserved, regardless of delivery, and the square of any unmet requirement. Excess
output is discarded. The last term is the loss when both sources are absent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a
choice with alternatives. The two-source reservation model is specified here. -/
def bill (p c u x y : ℝ) :=
  c * (x + y) + u * ((1 - x) ^ 2 + (1 - y) ^ 2) + (p - u) * (max 0 (1 - x - y)) ^ 2 + (1 - p - u)

/-- **Regret-optimal redundant purchases use the geometric mean of outage endpoints.**
Let the single-source availability mass range from $l²$ to $h²$, with $0<l<h$,
$h²≤p$, $p+h²≤1$, and unit cost $0<c<l²$. Against the cheapest reservation possible
when the law is known, the unique minimax plan buys $1-c/(2lh)$ from each source.
Its largest regret is $c²(h-l)²/(2l²h²)$ and occurs exactly at the two extreme
laws. If total reservations must instead equal one, compare to the same unrestricted
law-aware benchmark. Only the equal half-orders minimize worst regret. This value
is strictly higher, and now only the upper single-source mass attains it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
comparisons. The dependence-robust purchases and binding laws are derived here. -/
theorem robust (p c l h : ℝ) (pl : 0 < l) (lh : l < h) (hi : h ^ 2 ≤ p) (sum : p + h ^ 2 ≤ 1)
    (fee : c ∈ Set.Ioo 0 (l ^ 2)) :
    let I := Set.Icc (0 : ℝ) 1; let U := Set.Icc (l ^ 2) (h ^ 2); let X := 1 - c / (2 * l * h)
    let Q := fun u : ℝ => 1 - c / (2 * u); let V := c ^ 2 * (h - l) ^ 2 / (2 * l ^ 2 * h ^ 2)
    let loss := fun u x y => bill p c u x y - bill p c u (Q u) (Q u)
    let covers := fun x y e => x ∈ I ∧ y ∈ I ∧ ∀ u ∈ U, loss u x y≤e
    (∀ u ∈ U, 0≤p - u ∧ 0≤1 - p - u ∧ Q u ∈ I ∧
      ∀ x ∈ I,∀ y ∈ I, 0≤loss u x y ∧ (loss u x y=0 ↔ x=Q u ∧ y=Q u)) ∧
      covers X X V ∧ (∀ u ∈ U, loss u X X=V ↔ u=l ^ 2 ∨ u=h ^ 2) ∧
        (∀ e, (∃ x y, covers x y e) ↔ V≤e) ∧ (∀ x y, covers x y V ↔ x=X ∧ y=X) ∧
      let W := (h ^ 2 - c) ^ 2 / (2 * h ^ 2)
      V<W ∧ covers (1 / 2) (1 / 2) W ∧
        (∀ u ∈ U, loss u (1 / 2) (1 / 2)=W ↔ u=h ^ 2) ∧
          ∀ x y, x + y=1 → ∀ e, covers x y e → W≤e ∧ (e=W → x=1 / 2 ∧ y=1 / 2) := by
  intro I U X Q V loss covers; have ph := pl.trans lh; have cp := fee.1; have cf := fee.2
  have ll := sq_pos_of_pos pl; have bounds : l ^ 2<h ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr lh) (add_pos ph pl)]
  have geom : l ^ 2<l * h := by nlinarith only [mul_pos pl (sub_pos.mpr lh)]
  have xl : 1 / 2<X := by
    dsimp [X]; have z : c / (2 * l * h)<1 / 2 := (div_lt_iff₀ (by positivity)).2
      (by linarith only [cf, geom])
    linarith
  have xi : X ∈ I := ⟨by linarith, by
    dsimp [X]; linarith only [div_nonneg cp.le (show 0≤2 * l * h by positivity)]⟩
  have range u (hu : u ∈ U) : 1 / 2<Q u ∧ Q u≤1 := by
    have up := ll.trans_le hu.1; have z : c / (2 * u)<1 / 2 := (div_lt_iff₀ (by positivity)).2
      (by linarith only [hu.1, cf])
    dsimp [Q]; exact ⟨by linarith, by linarith only [div_nonneg cp.le (show 0≤2 * u by positivity)]⟩
  have exactLoss u (hu : u ∈ U) x y : loss u x y=
      u * ((x - Q u) ^ 2 + (y - Q u) ^ 2) + (p - u) * (max 0 (1 - x - y)) ^ 2 := by
    have up := ll.trans_le hu.1; have q := (range u hu).1; dsimp only [loss, bill]
    rw [max_eq_left (by linarith : 1 - Q u - Q u≤0)]; dsimp [Q]; field_simp; ring
  have atX u (hu : u ∈ U) : (V - loss u X X) * (2 * u * l ^ 2 * h ^ 2)=
      c ^ 2 * (u - l ^ 2) * (h ^ 2 - u) := by
    have up := ll.trans_le hu.1; rw [exactLoss u hu, max_eq_left (by linarith : 1 - X - X≤0)]
    dsimp [V, X, Q]; field_simp; ring
  have gap u (hu : u ∈ U) : loss u X X≤V ∧ (loss u X X=V ↔ u=l ^ 2 ∨ u=h ^ 2) := by
    have eq := atX u hu; have up := ll.trans_le hu.1
    have k : 0<2 * u * l ^ 2 * h ^ 2 := by positivity
    have nonneg := mul_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hu.1)) (sub_nonneg.mpr hu.2)
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (eq.symm ▸ nonneg) k), ?_, ?_⟩
    · intro tie; by_contra! bad
      have strict := mul_pos (mul_pos (sq_pos_of_pos cp) (sub_pos.mpr (lt_of_le_of_ne hu.1
        (Ne.symm bad.1)))) (sub_pos.mpr (lt_of_le_of_ne hu.2 bad.2)); rw [tie] at eq; linarith
    · intro either; apply eq_comm.mp; apply sub_eq_zero.mp; apply mul_right_cancel₀ k.ne'
      rcases either with e|e <;> rw [e] at eq ⊢ <;> nlinarith only [eq]
  have self : covers X X V := ⟨xi, xi, fun u hu => (gap u hu).1⟩
  have lower x y u (hu : u ∈ U) : u * ((x - X) ^ 2 + (y - X) ^ 2)+
      (x + y - 2 * X) * (c - 2 * u * (1 - X))≤loss u x y - loss u X X := by
    have up := ll.trans_le hu.1; rw [exactLoss u hu, exactLoss u hu]
    rw [max_eq_left (by linarith : 1 - X - X≤0)]; have z := mul_nonneg (sub_nonneg.mpr
      (hu.2.trans hi)) (sq_nonneg (max 0 (1 - x - y)))
    dsimp [Q] at *; field_simp; nlinarith only [mul_nonneg z up.le, mul_nonneg z (sq_nonneg u), z]
  have pick x y : ∃ u ∈ U, loss u X X=V ∧ 0≤(x + y - 2 * X) * (c - 2 * u * (1 - X)) := by
    by_cases positive : 2 * X≤x + y
    · have hu : l ^ 2 ∈ U := ⟨le_rfl, bounds.le⟩
      refine ⟨_, hu, (gap _ hu).2.2 (Or.inl rfl), mul_nonneg (sub_nonneg.mpr positive) ?_⟩
      dsimp [X]; field_simp; nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr lh.le)]
    · have hu : h ^ 2 ∈ U := ⟨bounds.le, le_rfl⟩
      refine ⟨_, hu, (gap _ hu).2.2 (Or.inr rfl), mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_⟩
      dsimp [X]; field_simp; nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr lh.le)]
  have certify x y e (ok : covers x y e) : V≤e ∧ (e=V → x=X ∧ y=X) := by
    obtain ⟨u, hu, eq, sign⟩ := pick x y; have low := lower x y u hu; have cap := ok.2.2 _ hu
    rw [eq] at low; have up := ll.trans_le hu.1
    have f := mul_nonneg up.le (sq_nonneg (x - X)); have g := mul_nonneg up.le (sq_nonneg (y - X))
    refine ⟨by nlinarith only [low, cap, sign, f, g], ?_⟩; rintro rfl; constructor
    · by_contra ne
      nlinarith only [low, cap, sign, g, mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · by_contra ne
      nlinarith only [low, cap, sign, f, mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  refine ⟨?_, self, fun u hu => (gap u hu).2, fun e => ⟨fun ⟨x, y, ok⟩ => (certify _ _ _ ok).1,
    fun ve => ⟨X, X, xi, xi, fun u hu => ((gap _ hu).1).trans ve⟩⟩, ?_, ?_⟩
  · intro u hu; have q := range u hu
    refine ⟨sub_nonneg.mpr (hu.2.trans hi), by linarith only [sum, hu.2],
      ⟨by linarith [q.1], q.2⟩, ?_⟩
    intro x _ y _; rw [exactLoss u hu]; have up := ll.trans_le hu.1
    have z := mul_nonneg (sub_nonneg.mpr (hu.2.trans hi)) (sq_nonneg (max 0 (1 - x - y)))
    have n := mul_nonneg up.le (sq_nonneg (x - Q u))
    have m := mul_nonneg up.le (sq_nonneg (y - Q u))
    refine ⟨by nlinarith only [z, n, m], ?_, ?_⟩
    · intro eq; constructor <;> by_contra ne
      · nlinarith only [eq, z, m, mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · nlinarith only [eq, z, n, mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl, rfl⟩; rw [max_eq_left (by linarith [q.1] : 1 - Q u - Q u≤0)]; ring
  · intro x y; constructor
    · intro ok; exact (certify x y V ok).2 rfl
    · rintro ⟨ex, ey⟩; rwa [ex, ey]
  · intro W; let K := h ^ 2; have kpos : 0<K := sq_pos_of_pos ph
    have ki : K ∈ U := ⟨bounds.le, le_rfl⟩
    have halfI : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    have slice u (hu : u ∈ U) x : loss u x (1 - x)=
        (u - c) ^ 2 / (2 * u) + 2 * u * (x - 1 / 2) ^ 2 := by
      have up := ll.trans_le hu.1; rw [exactLoss u hu]
      rw [max_eq_left (by linarith : 1 - x - (1 - x)≤0)]; dsimp [Q]; field_simp; ring
    have bal u (hu : u ∈ U) : loss u (1 / 2) (1 / 2)≤W ∧ (loss u (1 / 2) (1 / 2)=W ↔ u=K) := by
      have form := slice u hu (1 / 2); norm_num at form; rw [form]
      have up := ll.trans_le hu.1; have uk : u≤K := hu.2
      have coef : 0<K * u - c ^ 2 := by
        nlinarith only [mul_pos cp (sub_pos.mpr (cf.trans_le hu.1)),
          mul_nonneg up.le (show 0≤K - c by linarith [hu.1])]
      have id : (W - (u - c) ^ 2 / (2 * u)) * (2 * u * K)=
          (K - u) * (K * u - c ^ 2) := by
        dsimp [W, K] at *; field_simp; ring
      have scale : 0<2 * u * K := by positivity
      refine ⟨?_, ?_, ?_⟩
      · apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left (b := 2 * u * K) _ scale
        rw [id]; exact mul_nonneg (sub_nonneg.mpr uk) coef.le
      · intro tie; by_contra ne; rw [tie] at id
        nlinarith only [id, mul_pos (sub_pos.mpr (lt_of_le_of_ne uk ne)) coef]
      · rintro rfl; rfl
    have central : covers (1 / 2) (1 / 2) W := ⟨halfI, halfI, fun u hu => (bal u hu).1⟩
    have check := certify _ _ _ central
    refine ⟨lt_of_le_of_ne check.1
        (fun e => (ne_of_lt xl) ((check.2 e.symm).1)),
      central, fun u hu => (bal _ hu).2, ?_⟩
    intro x y total e ok; have cost := ok.2.2 K ki
    rw [show y=1 - x by linarith, slice K ki x] at cost
    change W + 2 * K * (x - 1 / 2) ^ 2≤e at cost
    refine ⟨by nlinarith only [cost, mul_nonneg kpos.le (sq_nonneg (x - 1 / 2))], ?_⟩
    intro eq; have same : x=1 / 2 := by
      by_contra ne
      nlinarith only [cost, eq, mul_pos kpos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    exact ⟨same, by linarith only [total, same]⟩

end MathlibExt.GameTheory.RedundantSourcingRegret
