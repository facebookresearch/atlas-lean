/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Individual effort when a project needs two of three deliveries -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TwoDeliveryTeam

/-- **Expected return to a partner who chooses a delivery probability.** For real
$v,x,y,z$, $\mathrm{net}(v,x,y,z)=v\,(yz+x(y(1-z)+z(1-y)))-x^2/2$. When
$x\in[0,1]$ is the focal partner's delivery probability, $y,z\in[0,1]$ are the
other two partners' probabilities, deliveries are independent and each partner
gets $v$ if at least two deliver, $yz+x(y(1-z)+z(1-y))$ is the probability that
at least two deliver, so this is the focal partner's expected return after
paying $x^2/2$, whether or not the project succeeds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
payoffs. The technology and costs of the two-delivery project are specified here. -/
def net (v x y z : ℝ) := v * (y * z + x * (y * (1 - z) + z * (1 - y))) - x ^ 2 / 2

private def gain (v y z : ℝ) := v * (y + z - 2 * y * z)
private def reply (v y z : ℝ) := min 1 (gain v y z)

private theorem best (v x y z : ℝ) (vp : 0 < v) (iy : y ∈ Set.Icc (0 : ℝ) 1)
    (iz : z ∈ Set.Icc (0 : ℝ) 1) :
    (x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, net v t y z≤net v x y z) ↔
      x=reply v y z := by
  let q := reply v y z
  have nn : 0≤gain v y z := by
    apply mul_nonneg vp.le; nlinarith only [mul_nonneg iy.1 (sub_nonneg.mpr iz.2),
      mul_nonneg iz.1 (sub_nonneg.mpr iy.2)]
  have iq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one nn, min_le_left ..⟩
  have loss t (it : t ∈ Set.Icc (0 : ℝ) 1) :
      (q - t) ^ 2≤2 * (net v q y z - net v t y z) := by
    have rem : 0≤(q - t) * (gain v y z - q) := by
      dsimp only [q, reply]; rcases le_total 1 (gain v y z) with h | h
      · rw [min_eq_left h]; exact mul_nonneg (sub_nonneg.mpr it.2) (sub_nonneg.mpr h)
      · rw [min_eq_right h, sub_self, mul_zero]
    dsimp only [net, gain] at *; nlinarith only [rem]
  constructor
  · rintro ⟨ix, ok⟩
    have id : (q - x) ^ 2=0 := by nlinarith only [loss x ix, ok q iq, sq_nonneg (q - x)]
    have eq : q - x=0 := sq_eq_zero_iff.mp id; exact (sub_eq_zero.mp eq).symm
  · rintro rfl; exact ⟨iq, fun t it => by nlinarith only [loss t it, sq_nonneg (q - t)]⟩

/-- **A branch of unequal efforts crosses the symmetric equilibrium in the interior.**
Take $v>1$ and name the three effort probabilities in increasing order $x≤y≤z$.
Besides zero effort, the fully specialized profile $(0,1,1)$ and the symmetric
positive profile $(s,s,s)$, put $a=(v+1)/(2v)$ and $b=(v^2-1)/(2v)$. While
$b≤1$, two partners can choose $a$ and the third $b$. That third partner works
less if $v<2$ and more if $v>2$; at $v=2$ both branches meet at $(3/4,3/4,3/4)$.
Once $v^2≥2v+1$, the upper-bound branch has efforts $(c,c,1)$ with $c=v/(1+v)$.
Here $s=1-1/(2v)$. These are all the sorted pure Nash profiles, including ties;
every partner can deviate to any delivery probability in the entire unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, provides the equilibrium
criterion. The complete effort classification and the two transitions are derived here. -/
theorem profiles (v : ℝ) (value : 1 < v) :
    let I := Set.Icc (0 : ℝ) 1
    let ok := fun x y z => x ∈ I ∧ ∀ t ∈ I, net v t y z≤net v x y z
    let eq := fun x y z => ok x y z ∧ ok y x z ∧ ok z x y
    let s := 1 - 1 / (2 * v); let a := (v + 1) / (2 * v)
    let b := (v ^ 2 - 1) / (2 * v)
    let c := v / (1 + v)
    (∀ x y z, x≤y → y≤z → (eq x y z ↔
      (x=0 ∧ y=0 ∧ z=0) ∨ (x=0 ∧ y=1 ∧ z=1) ∨ (x=s ∧ y=s ∧ z=s) ∨
      (b≤1 ∧ ((x=b ∧ y=a ∧ z=a) ∨ (x=a ∧ y=a ∧ z=b))) ∨
      (2 * v + 1≤v ^ 2 ∧ x=c ∧ y=c ∧ z=1))) ∧
      (b<a ↔ v<2) ∧ (b=a ↔ v=2) ∧ (a<b ↔ 2<v) ∧ (1≤b ↔ 2 * v + 1≤v ^ 2) ∧
      (v=2 → s=3 / 4 ∧ a=3 / 4 ∧ b=3 / 4) := by
  intro I ok eq s a b c
  have vp : 0<v := by linarith
  have den : 0<2 * v := by positivity
  have denC : 0<1 + v := by linarith
  have sa : s * (2 * v)=2 * v - 1 := by dsimp [s]; field_simp
  have aa : a * (2 * v)=v + 1 := div_mul_cancel₀ _ den.ne'
  have bb : b * (2 * v)=v ^ 2 - 1 := div_mul_cancel₀ _ den.ne'
  have cc : c * (1 + v)=v := div_mul_cancel₀ _ denC.ne'
  have si : s ∈ I := by
    constructor <;> apply (mul_le_mul_iff_left₀ den).mp <;> nlinarith only [sa, value]
  have ai : a ∈ I := by
    constructor <;> apply (mul_le_mul_iff_left₀ den).mp <;> nlinarith only [aa, value]
  have ci : c ∈ I := by
    constructor <;> apply (mul_le_mul_iff_left₀ denC).mp <;> nlinarith only [cc, value]
  have bn : 0≤b := by
    apply (mul_le_mul_iff_left₀ den).mp; nlinarith only [bb, value, sq_nonneg (v - 1)]
  have cap : 1≤b ↔ 2 * v + 1≤v ^ 2 := by
    rw [← mul_le_mul_iff_left₀ den]; constructor <;> intro h <;> nlinarith only [bb, h]
  have classify x y z (ix : x ∈ I) (iy : y ∈ I) (iz : z ∈ I) : eq x y z ↔
      x=reply v y z ∧ y=reply v x z ∧ z=reply v x y := by
    change (ok x y z ∧ ok y x z ∧ ok z x y) ↔ _
    dsimp [ok, I]; rw [best _ _ _ _ vp iy iz, best _ _ _ _ vp ix iz, best _ _ _ _ vp ix iy]
  have interior x y z (lt : x<1) (r : x=reply v y z) : x=gain v y z := by
    dsimp [reply] at r; rcases le_total 1 (gain v y z) with h | h
    · rw [min_eq_left h] at r; linarith only [lt, r]
    · rwa [min_eq_right h] at r
  have asolve t (h : 1 + v * (1 - 2 * t)=0) : t=a := by
    apply mul_right_cancel₀ den.ne'; nlinarith only [aa, h]
  have sbest : gain v s s=s := by
    dsimp [gain]; nlinarith only [congrArg (fun k : ℝ => k * s) sa]
  have abest : gain v a a=b := by
    apply mul_right_cancel₀ den.ne'; dsimp [gain]
    nlinarith only [aa, bb, congrArg (fun k : ℝ => k ^ 2) aa, congrArg (fun k : ℝ => 2 * v * k) aa]
  have abr : gain v a b=a := by
    dsimp [gain, a, b]; field_simp [vp.ne']; ring
  have cbr : gain v c 1=c := by dsimp [gain]; nlinarith only [cc]
  have ceiling : 1≤gain v c c ↔ 2 * v + 1≤v ^ 2 := by
    have id : gain v c c * (1 + v) ^ 2=2 * v ^ 2 := by
      dsimp [gain]; nlinarith only [congrArg (fun k : ℝ => k ^ 2) cc,
        congrArg (fun k : ℝ => 2 * v * k * (1 + v)) cc, congrArg (fun k : ℝ => 2 * v * k ^ 2) cc]
    rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos denC)]
    constructor <;> intro h <;> nlinarith only [id, h]
  have symm u w : gain v u w=gain v w u := by dsimp [gain]; ring
  have nn0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have nn1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, cap, ?_⟩
  · intro x y z xy yz; constructor
    · intro h; obtain ⟨ix, iy, iz⟩ : x ∈ I ∧ y ∈ I ∧ z ∈ I := ⟨h.1.1, h.2.1.1, h.2.2.1⟩
      obtain ⟨X, Y, Z⟩ := (classify _ _ _ ix iy iz).1 h
      rcases lt_or_eq_of_le iz.2 with nz|rfl
      · have l := interior _ _ _ (xy.trans_lt (yz.trans_lt nz)) X
        have m := interior _ _ _ (yz.trans_lt nz) Y; have n := interior _ _ _ nz Z
        dsimp [gain] at l m n
        rcases eq_or_lt_of_le (xy.trans yz) with same|diff
        · have ey : y=x := by linarith only [xy, yz, same]
          rw [ey,← same] at l ⊢
          have p : x * (x * (2 * v) - (2 * v - 1))=0 := by nlinarith only [l]
          rcases mul_eq_zero.mp p with z|pos
          · exact Or.inl ⟨z, z, z⟩
          · have t : x=s := mul_right_cancel₀ den.ne' (by linarith only [pos, sa])
            exact Or.inr (Or.inr (Or.inl ⟨t, t, t⟩))
        · have p : (x - z) * (1 + v * (1 - 2 * y))=0 := by nlinarith only [l, n]
          have ey := asolve y ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr diff.ne))
          have q : (x - y) * (1 + v * (1 - 2 * z))=0 := by nlinarith only [l, m]
          rcases mul_eq_zero.mp q with left|right
          · have ex := (sub_eq_zero.mp left).trans ey
            have ez : z=b := by change z=gain v x y at n; rwa [ex, ey, abest] at n
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ez ▸ iz.2, Or.inr ⟨ex, ey, ez⟩⟩)))
          · have ez := asolve z right
            have ex : x=b := by change x=gain v y z at l; rwa [ey, ez, abest] at l
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ex ▸ ix.2, Or.inl ⟨ex, ey, ez⟩⟩)))
      · rcases lt_or_eq_of_le iy.2 with ny|rfl
        · have l := interior _ _ _ (xy.trans_lt ny) X; have m := interior _ _ _ ny Y
          dsimp [gain] at l m
          have p : (x - y) * (v - 1)=0 := by nlinarith only [l, m]
          have same := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr value.ne'))
          have ex : x=c := by
            apply mul_right_cancel₀ denC.ne'
            nlinarith only [l, same, cc, congrArg (fun t : ℝ => v * t) same]
          have ey := same.symm.trans ex; rw [ex, ey] at Z
          have cz : 1≤gain v c c := Z.le.trans (min_le_right ..)
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ceiling.mp cz, ex, ey, rfl⟩)))
        · have ex : x=0 := X.trans (by norm_num [reply, gain])
          exact Or.inr (Or.inl ⟨ex, rfl, rfl⟩)
    · rintro (⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨bound, p⟩|⟨bound, rfl, rfl, rfl⟩)
      · exact (classify _ _ _ nn0 nn0 nn0).2 (by norm_num [reply, gain])
      · exact (classify _ _ _ nn0 nn1 nn1).2 (by norm_num [reply, gain, min_eq_left value.le])
      · exact (classify _ _ _ si si si).2 (by simp [reply, sbest, min_eq_right si.2])
      · have bi : b ∈ I := ⟨bn, bound⟩; rcases p with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩
        · apply (classify _ _ _ bi ai ai).2
          simp [reply, abest, symm b a, abr, min_eq_right bound, min_eq_right ai.2]
        · apply (classify _ _ _ ai ai bi).2
          simp [reply, abest, abr, min_eq_right bound, min_eq_right ai.2]
      · apply (classify _ _ _ ci ci nn1).2
        simp [reply, cbr, min_eq_right ci.2, min_eq_left (ceiling.mpr bound)]
  · have id : (b - a) * (2 * v)=(v + 1) * (v - 2) := by nlinarith only [aa, bb]
    constructor <;> intro h <;> by_contra! no <;> first
      | nlinarith only [id, mul_neg_of_neg_of_pos (sub_neg.mpr h) den,
          mul_nonneg (by linarith : 0≤v + 1) (sub_nonneg.mpr no)]
      | nlinarith only [id, mul_nonneg (sub_nonneg.mpr no) den.le,
          mul_neg_of_pos_of_neg (by linarith : 0<v + 1) (sub_neg.mpr h)]
  · constructor
    · intro e; have p : (v + 1) * (v - 2)=0 := by rw [e] at bb; nlinarith only [aa, bb]
      exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (by linarith))
    · rintro rfl; norm_num [a, b]
  · have id : (b - a) * (2 * v)=(v + 1) * (v - 2) := by nlinarith only [aa, bb]
    constructor <;> intro h <;> by_contra! no <;> first
      | nlinarith only [id, mul_pos (sub_pos.mpr h) den,
          mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤v + 1) (sub_nonpos.mpr no)]
      | nlinarith only [id, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) den.le,
          mul_pos (by linarith : 0<v + 1) (sub_pos.mpr h)]
  · rintro rfl; norm_num [s, a, b]

end MathlibExt.GameTheory.TwoDeliveryTeam
