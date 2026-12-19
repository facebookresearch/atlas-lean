/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Regret from posting one toll for an uncertain bypass -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UncertainBypassToll

/-- **Physical delay of a two-route split.** Two units of divisible traffic travel.
Flow $x$ on the first route experiences time $x^2$ per user. The other route has
constant time $3u^2$ per user in state $u$. The toll influences travelers but is
a transfer, not a delay. Each feasible split has $0≤x≤2$ and $0≤u≤1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, compares feasible traffic
flows. The two latency functions and the choice of states are specified here. -/
def delay (u x : ℝ) := x ^ 3 + (2 - x) * (3 * u ^ 2)

private def flow (a u : ℝ) := Real.sqrt (3 * (u ^ 2 - a ^ 2))
private def low (a : ℝ) := 2 * a ^ 3
private def high (a : ℝ) := 2 - 3 * a ^ 2 * flow a 1
private def loss (a u : ℝ) := delay u (flow a u) - delay u u

private theorem closedRoad {a u : ℝ} (un : 0 ≤ u) (le : u ≤ a) : flow a u=0 := by
  apply Real.sqrt_eq_zero_of_nonpos; nlinarith only [pow_le_pow_left₀ un le (n := 2)]

private theorem openRoad {a u : ℝ} (an : 0 ≤ a) (le : a ≤ u) :
    (flow a u) ^ 2=3 * (u ^ 2 - a ^ 2) := by
  apply Real.sq_sqrt; nlinarith only [pow_le_pow_left₀ an le (n := 2)]

private theorem costGap (u x : ℝ) : delay u x - delay u u=(x - u) ^ 2 * (x + 2 * u) := by
  dsimp [delay]; ring

private theorem openLoss {a u : ℝ} (an : 0 ≤ a) (le : a ≤ u) :
    loss a u=2 * u ^ 3 - 3 * a ^ 2 * flow a u := by
  dsimp [loss, delay]; nlinarith only [congrArg (fun t : ℝ => (flow a u) * t) (openRoad an le)]

private theorem equilibrium {a u x : ℝ} (an : 0 ≤ a) (iu : u ∈ Set.Icc (0 : ℝ) 1) :
    (x ∈ Set.Icc (0 : ℝ) 2 ∧ (0<x → x ^ 2 + 3 * a ^ 2≤3 * u ^ 2) ∧
      (x<2 → 3 * u ^ 2≤x ^ 2 + 3 * a ^ 2)) ↔
      x=flow a u := by
  have cap : u ^ 2≤1 := by nlinarith only [pow_le_pow_left₀ iu.1 iu.2 (n := 2)]
  by_cases off : u≤a
  · rw [closedRoad iu.1 off]; have ord := pow_le_pow_left₀ iu.1 off (n := 2)
    constructor
    · rintro ⟨ix, used, _⟩; rcases ix.1.eq_or_lt with z|pos
      · exact z.symm
      · nlinarith only [used pos, ord, sq_pos_of_pos pos]
    · rintro rfl; exact ⟨⟨le_rfl, by norm_num⟩, by simp, fun _ => by nlinarith only [ord]⟩
  · have sqr := openRoad an (le_of_not_ge off); have fn := Real.sqrt_nonneg (3 * (u ^ 2 - a ^ 2))
    change 0≤flow a u at fn; have fcap : flow a u<2 := by
      by_contra! no; nlinarith only [sqr, cap, sq_nonneg a,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) no (n := 2)]
    constructor
    · rintro ⟨ix, used, byp⟩; have xp : 0<x := by
        by_contra! bad; have z : x=0 := by linarith [ix.1]
        rw [z] at byp; nlinarith only [byp (by norm_num), (sq_lt_sq₀ an iu.1).2 (lt_of_not_ge off)]
      have xc : x<2 := by
        by_contra! no; nlinarith only [used xp, cap, sq_nonneg a,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) no (n := 2)]
      have id : x ^ 2=(flow a u) ^ 2 := by linarith only [sqr, used xp, byp xc]
      exact (sq_eq_sq₀ ix.1 fn).1 id
    · rintro rfl; exact ⟨⟨fn, fcap.le⟩, fun _ => by linarith only [sqr],
        fun _ => by linarith only [sqr]⟩

private theorem edgeBound {a u : ℝ} (ia : a ∈ Set.Icc (0 : ℝ) 1) (iu : u ∈ Set.Icc (0 : ℝ) 1) :
    loss a u≤max (low a) (high a) := by
  by_cases off : u≤a
  · have e : loss a u=2 * u ^ 3 := by dsimp [loss]; rw [closedRoad iu.1 off]; dsimp [delay]; ring
    rw [e]; apply le_trans _ (le_max_left ..); dsimp [low]
    nlinarith only [pow_le_pow_left₀ iu.1 off (n := 3)]
  · have au := lt_of_not_ge off; have small := au.trans_le iu.2
    have A : 0<1 - a ^ 2 := by nlinarith only [(sq_lt_sq₀ ia.1 zero_le_one).2 small]
    let x := flow a u; let y := flow a 1
    have sx : x ^ 2=3 * (u ^ 2 - a ^ 2) := openRoad ia.1 au.le
    have sy : y ^ 2=3 * (1 - a ^ 2) := by simpa using openRoad ia.1 ia.2
    have xn : 0≤x := Real.sqrt_nonneg _
    have xy : x≤y := by
      apply Real.sqrt_le_sqrt; nlinarith only [pow_le_pow_left₀ iu.1 iu.2 (n := 2)]
    have sec : (u ^ 2 - a ^ 2) * y≤(1 - a ^ 2) * x := by
      nlinarith only [congrArg (fun t : ℝ => x * t) sy, congrArg (fun t : ℝ => y * t) sx,
        mul_nonneg (mul_nonneg xn (xn.trans xy)) (sub_nonneg.mpr xy)]
    have chord : u ^ 3 * (1 - a ^ 2)≤a ^ 3 * (1 - u ^ 2) + (u ^ 2 - a ^ 2) := by
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ia.2)
        (sub_nonneg.mpr au.le)) (sub_nonneg.mpr iu.2))
        (add_nonneg (mul_nonneg (by linarith only [ia.1] : 0≤1 + a) iu.1) ia.1)]
    let M := max (low a) (high a)
    have U : 0≤u ^ 2 - a ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ ia.1 au.le 2)
    have V : 0≤1 - u ^ 2 := by nlinarith only [pow_le_pow_left₀ iu.1 iu.2 (n := 2)]
    have l : 2 * a ^ 3≤M := le_max_left ..
    have r : 2 - 3 * a ^ 2 * y≤M := le_max_right ..
    rw [openLoss ia.1 au.le]; change 2 * u ^ 3 - 3 * a ^ 2 * x≤M
    apply (mul_le_mul_iff_left₀ A).1
    nlinarith only [chord, mul_le_mul_of_nonneg_left sec (by positivity : 0≤3 * a ^ 2),
      mul_le_mul_of_nonneg_right l V, mul_le_mul_of_nonneg_right r U]

private theorem highDown {a b : ℝ} (an : 0 ≤ a) (ab : a < b) (cap : b ≤ 3 / 4) :
    high b<high a := by
  have ia : a≤1 := by linarith
  have ib : b≤1 := by linarith
  have bn := an.trans ab.le
  let x := flow a 1; let y := flow b 1
  have sa : x ^ 2=3 * (1 - a ^ 2) := by simpa using openRoad an ia
  have sb : y ^ 2=3 * (1 - b ^ 2) := by simpa using openRoad bn ib
  have xn : 0≤x := Real.sqrt_nonneg _; have yn : 0≤y := Real.sqrt_nonneg _
  have yl : 1<y := (sq_lt_sq₀ zero_le_one yn).1 (by
    nlinarith only [sb, pow_le_pow_left₀ bn cap (n := 2)])
  have lt : y<x := (sq_lt_sq₀ yn xn).1 (by nlinarith only [sa, sb, (sq_lt_sq₀ an bn).2 ab])
  have factor : 0<x ^ 2 + x * y + y ^ 2 - 3 := by
    nlinarith only [mul_pos (show 0<x - 1 by linarith) (show 0<y - 1 by linarith),
      (sq_lt_sq₀ zero_le_one yn).2 yl, (sq_lt_sq₀ zero_le_one xn).2 (yl.trans lt), yl, lt]
  change 2 - 3 * b ^ 2 * y<2 - 3 * a ^ 2 * x
  nlinarith only [congrArg (fun t : ℝ => x * t) sa, congrArg (fun t : ℝ => y * t) sb,
    mul_pos (sub_pos.mpr lt) factor]

/-- **The least-worst flat toll for a bypass of uncertain delay.**
Two units of traffic split as $x$ on the first route, with time $x^2$ per user, and $2-x$ on a
bypass with time $3u^2$ per user in a state $u\in[0,1]$; the total physical delay is
$x^3+(2-x)\cdot3u^2$. A flat toll $3a^2$, $a\ge0$, is charged on the first route and posted
before $u$ is known. Call $x$ an equilibrium if $0\le x\le2$, $x^2+3a^2\le3u^2$ when $x>0$, and
$3u^2\le x^2+3a^2$ when $x<2$. For $a\ge0$ and $u\in[0,1]$, the equilibrium first-route flow is
unique and equals the square root of the positive part of $3(u^2-a^2)$. For $u\in[0,1]$, every
split $0\le x\le2$ has total delay at least that of $x=u$, with equality only at $x=u$, so the
efficient first-route flow is $u$. Call $e$ a guarantee for $a$ if, for every $u\in[0,1]$,
every equilibrium $x$ and every split $0\le y\le2$, the total delay at $x$ exceeds that at $y$ by
at most $e$. For $0\le a\le1$, $e$ is a guarantee for $a$ exactly when
$e\ge\max\bigl(2a^3,\,2-3a^2\sqrt{3(1-a^2)}\bigr)$. There is $z$ with $1/2<z<3/4$ and
$2z^3=2-3z^2\sqrt{3(1-z^2)}$ such that, among all $a\ge0$, $2z^3$ is a guarantee only for $a=z$,
and $e$ is a guarantee for some $a\ge0$ exactly when $e\ge2z^3$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, gives an equilibrium flow
comparison. The state-dependent closure and the robust price are derived here. -/
theorem minimax :
    let I := Set.Icc (0 : ℝ) 1; let C := Set.Icc (0 : ℝ) 2
    let eq := fun a u x => x ∈ C ∧ (0<x → x ^ 2 + 3 * a ^ 2≤3 * u ^ 2) ∧
      (x<2 → 3 * u ^ 2≤x ^ 2 + 3 * a ^ 2)
    let safe := fun a e => ∀ u ∈ I,∀ x, eq a u x → ∀ y ∈ C, delay u x - delay u y≤e
    let L := fun (a : ℝ) => 2 * a ^ 3
    let H := fun (a : ℝ) => 2 - 3 * a ^ 2 * Real.sqrt (3 * (1 - a ^ 2))
    (∀ a≥0,∀ u ∈ I,∀ x, eq a u x ↔ x=Real.sqrt (3 * (u ^ 2 - a ^ 2))) ∧
      (∀ u ∈ I,∀ x ∈ C, delay u u≤delay u x ∧ (delay u x=delay u u ↔ x=u)) ∧
      (∀ a ∈ I,∀ e, safe a e ↔ max (L a) (H a)≤e) ∧
      ∃ z ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), L z=H z ∧ (∀ a≥0, safe a (L z) ↔ a=z) ∧
        ∀ e, (∃ a≥0, safe a e) ↔ L z≤e := by
  intro I C eq safe L H
  have opt u (iu : u ∈ I) x (ix : x ∈ C) : delay u u≤delay u x ∧ (delay u x=delay u u ↔ x=u) := by
    have h := costGap u x; constructor
    · nlinarith only [h, mul_nonneg (sq_nonneg (x - u)) (show 0≤x + 2 * u by linarith [ix.1, iu.1])]
    · constructor
      · intro e; by_contra! ne; have pos : 0<x + 2 * u := by
          by_contra! neg; exact ne (by linarith [ix.1, iu.1])
        nlinarith only [e, h, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) pos]
      · rintro rfl; rfl
  have form a e (an : 0≤a) : safe a e ↔ ∀ u ∈ I, loss a u≤e := by
    constructor
    · intro take u iu; exact take u iu _ ((equilibrium an iu).2 rfl) u ⟨iu.1, by linarith [iu.2]⟩
    · intro paid u iu x ex y iy; rw [(equilibrium an iu).1 ex]
      have g := paid u iu; dsimp [loss] at g; linarith only [g, (opt u iu y iy).1]
  have top a (ia : a ∈ I) : loss a 1=H a := by simpa [H, high, flow] using openLoss ia.1 ia.2
  have kink a (an : 0≤a) : loss a a=L a := by
    dsimp [loss, L]; rw [closedRoad an le_rfl]; dsimp [delay]; ring
  have cert a (ia : a ∈ I) e : safe a e ↔ max (L a) (H a)≤e := by
    rw [form _ _ ia.1]; constructor
    · intro all; apply max_le
      · rw [← kink a ia.1]; exact all a ia
      · rw [← top a ia]; exact all 1 ⟨zero_le_one, le_rfl⟩
    · intro w u iu; exact (edgeBound ia iu).trans (by simpa [L, H, low, high, flow] using w)
  have lh : L (1 / 2)<H (1 / 2) := by norm_num [L, H, Real.sqrt_div, Real.sqrt_eq_iff_eq_sq]
  have rh : H (3 / 4)<L (3 / 4) := by
    have g : (1 : ℝ)≤Real.sqrt (3 * (1 - (3 / 4 : ℝ) ^ 2)) :=
      (sq_le_sq₀ zero_le_one (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    dsimp [L, H]; linarith only [g]
  let F := fun a => L a - H a
  have cont : Continuous F := by dsimp [F, L, H]; fun_prop
  obtain ⟨z, iz, e⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ)≤3 / 4) cont.continuousOn
    (show 0 ∈ Set.Icc (F (1 / 2)) (F (3 / 4)) from ⟨sub_nonpos.mpr lh.le, sub_nonneg.mpr rh.le⟩)
  have cross := sub_eq_zero.mp e
  have left : 1 / 2<z := lt_of_le_of_ne iz.1 (by rintro rfl; exact lh.ne cross)
  have right : z<3 / 4 := lt_of_le_of_ne iz.2 (by rintro rfl; exact rh.ne' cross)
  have box : z ∈ I := ⟨by linarith, by linarith⟩
  have atZ (e : ℝ) : safe z e ↔ L z≤e := by rw [cert z box, cross, max_self]
  have strict a e (an : 0≤a) (ne : a≠z) (ok : safe a e) : L z<e := by
    rcases lt_or_gt_of_ne ne with less|more
    · have ia : a ∈ I := ⟨an, less.le.trans box.2⟩
      have worse := highDown an less right.le
      have h := (le_max_right ..).trans ((cert a ia e).1 ok)
      have cmp : H z<H a := by simpa [H, high, flow] using worse
      rw [cross]; exact cmp.trans_le h
    · by_cases cap : a≤1
      · have h := (le_max_left ..).trans ((cert a ⟨an, cap⟩ e).1 ok)
        have bigger := pow_lt_pow_left₀ more box.1 (by decide : 3≠0)
        dsimp [L] at *; linarith only [h, bigger]
      · have h := (form _ _ an).1 ok 1 ⟨zero_le_one, le_rfl⟩
        dsimp [loss] at h; rw [closedRoad zero_le_one (le_of_not_ge cap)] at h
        norm_num [delay] at h; dsimp [L]
        nlinarith only [h, pow_lt_pow_left₀ (show z<1 by linarith) box.1 (by decide : 3≠0)]
  refine ⟨fun _ an _ iu _ => equilibrium an iu, opt, cert, z,⟨left, right⟩, cross, ?_, ?_⟩
  · intro a an; constructor
    · intro ok; by_contra ne; exact (lt_irrefl _) (strict _ _ an ne ok)
    · rintro rfl; exact (atZ _).2 le_rfl
  · intro e; constructor
    · rintro ⟨a, an, ok⟩; rcases eq_or_ne a z with rfl|ne
      · exact (atZ _).1 ok
      · exact (strict _ _ an ne ok).le
    · intro cheap; exact ⟨z, box.1, (atZ _).2 cheap⟩

end MathlibExt.GameTheory.UncertainBypassToll
