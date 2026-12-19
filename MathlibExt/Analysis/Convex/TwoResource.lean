/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# Optimal allocations and shadow prices in a two-resource linear program

The resource columns are $(4,1)$ and $(1,2)$, with output coefficients $2$ and $1$.
Varying the available resources changes the optimal mix, and at a transition there can
be many valid prices even though the optimal allocation remains unique.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Convex.TwoResource

private abbrev feasible (b f x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ 4 * x + y ≤ b ∧ x + 2 * y ≤ f
private abbrev dual (u v : ℝ) := 0 ≤ u ∧ 0 ≤ v ∧ 2 ≤ 4 * u + v ∧ 1 ≤ u + 2 * v

/-- **Value as a function of the two resource capacities.** For nonnegative capacities $b,f$,
the greatest output of the two-activity problem is the lower envelope of the three linear forms
$b$, $(3b+2f)/7$, and $2f$. The formula is defined on all real pairs; the optimization
interpretation is for the nonnegative quadrant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example A.2.1 and (A.3)–(A.6), pp. 334–335, give the
constraints, objective, and a primal and dual solution for capacities $(6,5)$. The full
capacity-dependent formula is derived here. -/
def capacityValue (b f : ℝ) : ℝ := min b (min ((3 * b + 2 * f) / 7) (2 * f))

private def mix (b f : ℝ) : ℝ × ℝ :=
  if 2 * b ≤ f then (0, b) else if 4 * f ≤ b then (f, 0) else ((2 * b - f) / 7, (4 * f - b) / 7)

private theorem low (b f : ℝ) (hb : 0 ≤ b) (h : 2 * b ≤ f) : capacityValue b f = b := by
  unfold capacityValue; rw [min_eq_left (le_min (by linarith) (by linarith))]

private theorem high (b f : ℝ) (hf : 0 ≤ f) (h : 4 * f ≤ b) : capacityValue b f = 2 * f := by
  unfold capacityValue
  rw [min_eq_right (by linarith : 2 * f ≤ (3 * b + 2 * f) / 7), min_eq_right (by linarith)]

private theorem middle {b f : ℝ} (h₁ : f ≤ 2 * b) (h₂ : b ≤ 4 * f) :
    capacityValue b f = (3 * b + 2 * f) / 7 := by
  unfold capacityValue
  rw [min_eq_left (by linarith : (3 * b + 2 * f) / 7 ≤ 2 * f), min_eq_right (by linarith)]

private theorem maximum (b f : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    feasible b f (mix b f).1 (mix b f).2 ∧ 2 * (mix b f).1 + (mix b f).2 = capacityValue b f ∧
    ∀ x y, feasible b f x y → (2 * x + y ≤ capacityValue b f ∧
      (2 * x + y = capacityValue b f → x = (mix b f).1 ∧ y = (mix b f).2)) := by
  by_cases h : 2 * b ≤ f
  · simp only [mix, ite_eq_left h, low b f hb h]
    refine ⟨⟨le_rfl, hb, by linarith, by linarith⟩, by ring, ?_⟩
    rintro x y ⟨hx, hy, h1, h2⟩; refine ⟨by linarith, fun e => ⟨by linarith, by linarith⟩⟩
  · by_cases g : 4 * f ≤ b
    · simp only [mix, ite_eq_right h, ite_eq_left g, high b f hf g]
      refine ⟨⟨hf, le_rfl, by linarith, by linarith⟩, by ring, ?_⟩
      rintro x y ⟨hx, hy, h1, h2⟩; refine ⟨by linarith, fun e => ⟨by linarith, by linarith⟩⟩
    · simp only [mix, ite_eq_right h, ite_eq_right g,
        middle (by linarith : f ≤ 2 * b) (by linarith : b ≤ 4 * f)]
      refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by ring, ?_⟩
      rintro x y ⟨hx, hy, h1, h2⟩; refine ⟨by linarith, fun e => ⟨by linarith, by linarith⟩⟩

/-- **Unique optimizer for every pair of nonnegative capacities.** Maximize $2x+y$ with
nonnegative activities and resource limits $4x+y≤b$, $x+2y≤f$. If $2b≤f$ the sole optimum is
$(0,b)$; if $4f≤b$ it is $(f,0)$. Between those regimes both limits bind and the optimizer is
$((2b-f)/7,(4f-b)/7)$. The formulas agree where regimes meet, including the zero-capacity case.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example A.2.1 and Figure A.1, p. 334, give $(1,2)$ with
value $4$ at $(b,f)=(6,5)$. The complete regime and uniqueness statements are proved here. -/
theorem optimal_mix (b f : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    let F := fun x y : ℝ => 0 ≤ x ∧ 0 ≤ y ∧ 4 * x + y ≤ b ∧ x + 2 * y ≤ f
    IsGreatest {s : ℝ | ∃ x y, F x y ∧ s = 2 * x + y} (capacityValue b f) ∧
    ∀ x y, (F x y ∧ 2 * x + y = capacityValue b f) ↔ (x, y) =
      (if 2 * b ≤ f then (0, b) else if 4 * f ≤ b then (f, 0)
        else ((2 * b - f) / 7, (4 * f - b) / 7)) := by
  intro F; obtain ⟨fe, eq, best⟩ := maximum b f hb hf
  refine ⟨⟨⟨_, _, fe, eq.symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨x, y, h, rfl⟩; exact (best x y h).1
  · intro x y; change _ ↔ (x, y) = mix b f; constructor
    · rintro ⟨h, e⟩; exact Prod.ext (best x y h |>.2 e).1 (best x y h |>.2 e).2
    · intro h; have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
      change x = _ at h₁; change y = _ at h₂; rw [h₁, h₂]; exact ⟨fe, eq⟩

private theorem weak {b f x y u v : ℝ} (hp : feasible b f x y) (hd : dual u v) :
    2 * x + y ≤ b * u + f * v := by
  obtain ⟨hx, hy, h1, h2⟩ := hp; obtain ⟨hu, hv, h3, h4⟩ := hd
  nlinarith only [mul_le_mul_of_nonneg_right h1 hu, mul_le_mul_of_nonneg_right h2 hv,
    mul_le_mul_of_nonneg_right h3 hx, mul_le_mul_of_nonneg_right h4 hy]

private theorem upper {b f u v : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f) (hd : dual u v) :
    capacityValue b f ≤ b * u + f * v := by
  obtain ⟨hp, eq, _⟩ := maximum b f hb hf; rw [← eq]; exact weak hp hd

/-- **All global supporting prices of the value function.** Write $V$ for `capacityValue`. At
nonnegative capacities $b,f$, a price pair $(u,v)$ satisfies
$V(B,F) ≤ V(b,f) + (B-b)u + (F-f)v$ for all new capacity pairs $B,F ≥ 0$, including decreases,
exactly when it is dual feasible ($u ≥ 0$, $v ≥ 0$, $4u+v ≥ 2$, $u+2v ≥ 1$) and
$V(b,f) = bu + fv$. This covers capacities on the axes and at the origin; there is no
differentiability assumption.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §A.2.1, pp. 334–335, equations (A.3)–(A.6), gives the dual
cost bound and an attaining vector for its numerical example. The if-and-only-if over all
nonnegative new capacity pairs is proved here. -/
theorem supporting_iff (b f u v : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    (∀ B F : ℝ, 0 ≤ B → 0 ≤ F →
      capacityValue B F ≤ capacityValue b f + (B - b) * u + (F - f) * v) ↔
    (0 ≤ u ∧ 0 ≤ v ∧ 2 ≤ 4 * u + v ∧ 1 ≤ u + 2 * v) ∧ capacityValue b f = b * u + f * v := by
  constructor
  · intro bound; have hom : capacityValue (2 * b) (2 * f) = 2 * capacityValue b f := by
      unfold capacityValue; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring
    have o := bound 0 0 le_rfl le_rfl
    rw [show capacityValue 0 0 = 0 by norm_num [capacityValue]] at o
    have dbl := bound (2 * b) (2 * f) (by positivity) (by positivity); rw [hom] at dbl
    have eq : capacityValue b f = b * u + f * v := by nlinarith only [dbl, o]
    refine ⟨?_, eq⟩
    have aux (B F : ℝ) (hB : 0 ≤ B) (hF : 0 ≤ F) := bound B F hB hF
    have p₁ := aux 1 0 (by norm_num) le_rfl; have p₂ := aux 0 1 le_rfl (by norm_num)
    have p₃ := aux 4 1 (by norm_num) (by norm_num); have p₄ := aux 1 2 (by norm_num) (by norm_num)
    rw [eq] at p₁ p₂ p₃ p₄; norm_num [capacityValue] at p₁ p₂ p₃ p₄
    exact ⟨by nlinarith only [p₁], by nlinarith only [p₂], by nlinarith only [p₃],
      by nlinarith only [p₄]⟩
  · rintro ⟨h, eq⟩ B F hB hF; rw [eq]; nlinarith only [upper hB hF h]

/-- **Exact segments of supporting prices at both regime changes.** For positive $t$, at
capacities $(t,2t)$ the full set of supporting price pairs is $(1-2v,v)$ for $0≤v≤2/7$.
At $(4t,t)$ it is $(u,2-4u)$ for $0≤u≤3/7$. Prices support against every nonnegative capacity
pair, not just perturbations along the boundary. Both continua coexist with unique primal
allocations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §A.2.1, pp. 334–335, gives a dual solution at capacities
$(6,5)$. The supporting-price segments at the two different resource boundaries are proved here. -/
theorem transition_prices (t u v : ℝ) (ht : 0 < t) :
    let S := fun b f : ℝ => ∀ B F : ℝ, 0 ≤ B → 0 ≤ F →
      capacityValue B F ≤ capacityValue b f + (B - b) * u + (F - f) * v
    (S t (2 * t) ↔ u = 1 - 2 * v ∧ 0 ≤ v ∧ v ≤ 2 / 7) ∧
      (S (4 * t) t ↔ v = 2 - 4 * u ∧ 0 ≤ u ∧ u ≤ 3 / 7) := by
  intro S; dsimp [S]
  rw [supporting_iff _ _ u v ht.le (by positivity), supporting_iff _ _ u v (by positivity) ht.le,
    low t _ ht.le le_rfl, high _ t ht.le le_rfl]
  constructor
  · constructor
    · rintro ⟨⟨_, hv, a, _⟩, eq⟩
      have e : (u + 2 * v - 1) * t = 0 := by linarith only [eq]
      have h := (mul_eq_zero.mp e).resolve_right ht.ne'; exact ⟨by linarith, hv, by linarith⟩
    · rintro ⟨rfl, lo, hi⟩; exact ⟨⟨by linarith, lo, by linarith, by linarith⟩, by ring⟩
  · constructor
    · rintro ⟨⟨hu, _, _, a⟩, eq⟩
      have e : (4 * u + v - 2) * t = 0 := by linarith only [eq]
      have h := (mul_eq_zero.mp e).resolve_right ht.ne'; exact ⟨by linarith, hu, by linarith⟩
    · rintro ⟨rfl, lo, hi⟩; exact ⟨⟨lo, by linarith, by linarith, by linarith⟩, by ring⟩

/-- **The numerical primal and dual solution with uniqueness.** At capacities six and five,
output four is attained only by $(x,y)=(1,2)$. The only nonnegative dual-feasible prices
attaining total charge four are $(3/7,2/7)$. Thus the multiplicity of prices at the regime
boundaries is absent at these capacities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example A.2.1 and §A.2.1, pp. 334–335, give the primal
point, its value and the dual certificate. The uniqueness certificates are verified here. -/
theorem six_five (x y u v : ℝ) :
    capacityValue 6 5 = 4 ∧
    ((0 ≤ x ∧ 0 ≤ y ∧ 4 * x + y ≤ 6 ∧ x + 2 * y ≤ 5 ∧ 2 * x + y = 4) ↔ x = 1 ∧ y = 2) ∧
    ((0 ≤ u ∧ 0 ≤ v ∧ 2 ≤ 4 * u + v ∧ 1 ≤ u + 2 * v ∧ 6 * u + 5 * v = 4) ↔
      u = 3 / 7 ∧ v = 2 / 7) := by
  refine ⟨by norm_num [capacityValue], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, h₁, h₂, e⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num
  · rintro ⟨_, _, h₁, h₂, e⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

private theorem optimal_prices (b f : ℝ) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    ∃ u v, dual u v ∧ b * u + f * v = capacityValue b f := by
  by_cases h : 2 * b ≤ f
  · exact ⟨1, 0, by norm_num [dual], by simp [low _ _ hb h]⟩
  · by_cases g : 4 * f ≤ b
    · exact ⟨0, 2, by norm_num [dual], by rw [high _ _ hf g]; ring⟩
    · exact ⟨3 / 7, 2 / 7, by norm_num [dual], by rw [middle (by linarith) (by linarith)]; ring⟩

/-- **Reciprocal value of the normalized two-action resource game.** Let $b,f > 0$ and write
$V$ for `capacityValue`. The minimizing player picks $t ∈ [0,1]$, the share of one unit of
output made by the first activity; this uses $1+t$ units of the first resource and $2-3t/2$ of
the second. The maximizing player picks $s ∈ [0,1]$, and the payoff is
$s(1+t)/b + (1-s)(2-3t/2)/f$. This game has a saddle point $(t,s) ∈ [0,1]^2$ with value
$1/V(b,f)$. Every mix uses positive amounts of both resources; it is the pricing player whose
strategy may put all weight on one resource ($s = 0$ or $s = 1$).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §§A.1–A.2, pp. 333–335, connect minimax and linear programs
and give the two-resource example. This particular normalized game, its reciprocal value and
its optimal mixed strategies from the primal and dual certificates are derived here. -/
theorem resource_game (b f : ℝ) (hb : 0 < b) (hf : 0 < f) :
    let A := fun t s : ℝ =>
      s * (2 * t / b + (1 - t) / b) + (1 - s) * (t / (2 * f) + 2 * (1 - t) / f)
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      A t s = 1 / capacityValue b f ∧
        (∀ s' ∈ Set.Icc (0 : ℝ) 1, A t s' ≤ 1 / capacityValue b f) ∧
        ∀ t' ∈ Set.Icc (0 : ℝ) 1, 1 / capacityValue b f ≤ A t' s := by
  intro A
  let W := capacityValue b f
  have hw : 0 < W := by
    dsimp [W, capacityValue]; exact lt_min hb (lt_min (by positivity) (by positivity))
  let x := (mix b f).1; let y := (mix b f).2
  obtain ⟨⟨hx, hy, hb₁, hf₁⟩, ep, _⟩ := maximum b f hb.le hf.le
  change 2 * x + y = W at ep
  obtain ⟨u, v,⟨hu, hv, h₁, h₂⟩, ed⟩ := optimal_prices b f hb.le hf.le
  change b * u + f * v = W at ed
  let t := 2 * x / W; let s := b * u / W
  have htx : 0 ≤ x := hx; have hty : 0 ≤ y := hy
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; positivity, (div_le_one hw).2 (by linarith)⟩
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [s]; positivity,
    (div_le_one hw).2 (by nlinarith [mul_nonneg hf.le hv])⟩
  have et : 1 - t = y / W := by dsimp [t]; field_simp; linarith
  have es : 1 - s = f * v / W := by dsimp [s]; field_simp; linarith
  have top (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : A t z ≤ 1 / W := by
    have a : 2 * t / b + (1 - t) / b ≤ 1 / W := by
      rw [et]; dsimp [t]; field_simp; change 4 * x + y ≤ b at hb₁; linarith
    have c : t / (2 * f) + 2 * (1 - t) / f ≤ 1 / W := by
      rw [et]; dsimp [t]; field_simp; change x + 2 * y ≤ f at hf₁; linarith
    dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left a hz.1,
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hz.2)]
  have bot (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) : 1 / W ≤ A z s := by
    have g : 1 / W ≤ (z * (2 * u + v / 2) + (1 - z) * (u + 2 * v)) / W := by
      apply (div_le_div_iff_of_pos_right hw).2
      nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * u + v / 2 by linarith only [h₁]) hz.1,
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hz.2)]
    apply g.trans_eq; dsimp only [A]; rw [es]; dsimp [s]; field_simp; ring
  exact ⟨t, ht, s, hs, le_antisymm (top s hs) (bot t ht), top, bot⟩

end MathlibExt.Analysis.Convex.TwoResource
