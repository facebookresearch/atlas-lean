/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Financing a target share through fractions of contest receipts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ContestRebateRoster
open Finset

/-- **Utility when a bidder changes its own payment.** Against rival outlays $R$,
an expenditure $x$ gives fraction $x/(R+x)$ of the prize, worth $v$ to the bidder.
It pays its expenditure and collects a prescribed fraction $b$ of *all* outlays,
including its own: the utility is $vx/(R+x)-x+b(R+x)$. When $R+x=0$ the prize term is $0$
(division by zero gives $0$), so with no outlays nobody receives the prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
payoffs. The contest and the return of receipts are defined here. -/
def utility (v b R x : ℝ) := v * x / (R + x) - x + b * (R + x)

private theorem optimum (v b R x : ℝ) (vp : 0 < v) (rp : 0 < R) (xp : 0 < x) :
    (∀ z≥0, utility v b R z≤utility v b R x) ↔ (1 - b) * (R + x) ^ 2=v * R := by
  have den : 0<R + x := by linarith
  constructor
  · intro best
    have localMax : IsLocalMax (utility v b R) x := IsMaxOn.isLocalMax
      (s := Set.Ioi 0) (fun z hz => best z hz.le) (Ioi_mem_nhds xp)
    have ident : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have plus := HasDerivAt.const_add R ident
    have h := HasDerivAt.div (HasDerivAt.const_mul v ident) plus den.ne'
    have z := localMax.hasDerivAt_eq_zero (HasDerivAt.add (HasDerivAt.sub h ident)
      (HasDerivAt.const_mul b plus))
    field_simp at z; nlinarith only [z]
  · intro eq z zn; have dz : 0<R + z := by linarith
    have diff : (utility v b R x - utility v b R z) * (R + z)=(1 - b) * (x - z) ^ 2 := by
      dsimp [utility]; field_simp
      nlinarith only [congrArg (fun u : ℝ => u * (x - z)) eq]
    have pp : 0<1 - b := by by_contra! neg; nlinarith only [eq, mul_pos vp rp,
      mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (R + x))]
    by_contra! fail; nlinarith only [diff, mul_nonneg pp.le (sq_nonneg (x - z)),
      mul_neg_of_neg_of_pos (sub_neg.mpr fail) dz]

/-- **The minimum rebate needed for a target depends on its largest marginal.**
Say that rebate fractions $b$ implement shares $s$ at total outlay $T$ for prize values $v$ when
$T>0$ and, for every bidder $i$, $b_i\ge0$ and the outlay $Ts_i$ maximises
$\mathrm{utility}(v_i,b_i,T(1-s_i),z)$ over all outlays $z\ge0$; here $T(1-s_i)$ is taken as
the rivals' total outlay.
(1) Let $n$ bidders have values $v_i>0$ and shares $s_i$ with $0<s_i<1$; set
$w_i=v_i(1-s_i)$ and fix $k$ with $w_i\le w_k=M$ for all $i$. Then $b,T$ implement the shares
exactly when $T\ge M$ and $b_i=1-w_i/T$ for all $i$, and the least value of $\sum_i b_i$ over
all implementations is $\sum_i(1-w_i/M)$.
(2) For three bidders with positive values and shares $s_i=v_i/\sum_j v_j$, some
implementation has $\sum_i b_i\le1$.
(3) For $n\ge1$ and $h\ge1$, with $n+1$ bidders, bidder $0$ of value $h$, the other $n$ of
value $1$ and shares $s_i=v_i/(h+n)$, the least value of $\sum_i b_i$ over all
implementations is $(n-1)(1-1/h)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, specifies the deviation
test. The target implementation costs and roster distinction are derived here. -/
-- When the shares sum to one, $T(1-s_i)$ is what the others spend at the outlays $Ts_j$, so
-- an implementation makes these outlays a pure Nash equilibrium. In (3), any $n>2$ with
-- $h>(n-1)/(n-2)$ gives a least value above $1$, so the design need not fit the receipts.
theorem roster :
    let ok := fun {n : ℕ} (v s b : Fin n → ℝ) (T : ℝ) =>
      0<T ∧ ∀ i, 0≤b i ∧ ∀ z≥0, utility (v i) (b i) (T * (1 - s i)) z≤
        utility (v i) (b i) (T * (1 - s i)) (T * s i)
    let bill := fun {n : ℕ} (v s : Fin n → ℝ) => {z | ∃ b T, ok v s b T ∧ z=∑ i, b i}
    (∀ {n : ℕ} (v s : Fin n → ℝ) (k : Fin n), (∀ i, 0<v i ∧ s i ∈ Set.Ioo (0 : ℝ) 1) →
      let w := fun i => v i * (1 - s i); let M := w k
      (∀ i, w i≤M) → (∀ b T, ok v s b T ↔ M≤T ∧ ∀ i, b i=1 - w i / T) ∧
        IsLeast (bill v s) (∑ i, (1 - w i / M))) ∧
      (∀ (v : Fin 3 → ℝ), (∀ i, 0<v i) → let s := fun i => v i / (∑ j, v j)
        ∃ z ∈ bill v s, z≤1) ∧
      ∀ (n : ℕ) (h : ℝ), 0<n → 1≤h → let v : Fin (n + 1) → ℝ := Fin.cases h (fun _ => 1)
        let s := fun i => v i / (h + n)
        IsLeast (bill v s) (((n : ℝ) - 1) * (1 - 1 / h)) := by
  intro ok bill
  have gen {n : ℕ} (v s : Fin n → ℝ) k (pos : ∀ i, 0<v i ∧ s i ∈ Set.Ioo (0 : ℝ) 1)
      (maxi : ∀ i, v i * (1 - s i)≤v k * (1 - s k)) :
      let w := fun i => v i * (1 - s i); let M := w k
      (∀ b T, ok v s b T ↔ M≤T ∧ ∀ i, b i=1 - w i / T) ∧
        IsLeast (bill v s) (∑ i, (1 - w i / M)) := by
    intro w M; have wp i : 0<w i := mul_pos (pos i).1 (sub_pos.mpr (pos i).2.2)
    have rule (T : ℝ) (tp : 0<T) i b :
        (∀ z≥0, utility (v i) b (T * (1 - s i)) z≤utility (v i) b (T * (1 - s i)) (T * s i)) ↔
          b=1 - w i / T := by
      rw [optimum _ _ _ _ (pos i).1 (mul_pos tp (sub_pos.mpr (pos i).2.2))
        (mul_pos tp (pos i).2.1)]
      rw [show T * (1 - s i) + T * s i=T by ring]; dsimp [w]; constructor
      · intro e; apply (eq_sub_iff_add_eq).2; field_simp
        apply mul_right_cancel₀ tp.ne'; nlinarith only [e]
      · intro e; rw [e]; field_simp; ring
    have test b T : ok v s b T ↔ M≤T ∧ ∀ i, b i=1 - w i / T := by
      constructor
      · rintro ⟨tp, yes⟩; have f i := (rule _ tp i _).1 (yes i).2
        refine ⟨?_, f⟩; have bk := (yes k).1; rw [f] at bk
        exact (div_le_one tp).1 (by linarith only [bk])
      · rintro ⟨mt, f⟩; have tp := (wp k).trans_le mt
        refine ⟨tp, fun i => ⟨?_, (rule _ tp i _).2 (f i)⟩⟩
        rw [f]; exact sub_nonneg.mpr ((div_le_one tp).2 ((maxi i).trans mt))
    refine ⟨test,⟨⟨_, M, (test _ M).2 ⟨le_rfl, fun _ => rfl⟩, rfl⟩, ?_⟩⟩
    rintro _ ⟨b, T, yes, rfl⟩; obtain ⟨mt, f⟩ := (test ..).1 yes
    apply sum_le_sum; intro i _; rw [f]; apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (wp i).le (wp k) mt
  refine ⟨fun v s k p h => gen v s k p h, ?_, ?_⟩
  · intro v pos s; let V := ∑ j, v j; let w := fun i => v i * (1 - s i)
    have vp : 0<V := sum_pos (fun j _ => pos j) univ_nonempty
    have si i : s i ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (pos i) vp, (div_lt_one vp).2 ?_⟩
      dsimp [V]; rw [Fin.sum_univ_three]
      fin_cases i <;> first | change v 0<_ | change v 1<_ | change v 2<_
      all_goals linarith [pos 0, pos 1, pos 2]
    obtain ⟨k, _, mk⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty w
    have all i : w i≤w k := by rw [← mk]; exact le_sup' _ (mem_univ i)
    have cert := gen v s k (fun i => ⟨pos i, si i⟩) all
    refine ⟨_, cert.2.1, ?_⟩
    have wk : 0<w k := mul_pos (pos k) (sub_pos.mpr (si k).2)
    change (∑ i, (1 - w i / w k))≤1
    have eq i : w i * V=v i * (V - v i) := by
      dsimp only [w, s]; change v i * (1 - v i / V) * V=_; field_simp
    have sumV : V=v 0 + v 1 + v 2 := Fin.sum_univ_three _
    have total : 2 * w k≤w 0 + w 1 + w 2 := by
      apply (mul_le_mul_iff_left₀ vp).1
      rw [add_mul, add_mul, mul_assoc, eq, eq, eq, eq, sumV]
      let F := fun j : Fin 3 => v j * (v 0 + v 1 + v 2 - v j)
      change 2 * F k≤F 0 + F 1 + F 2
      fin_cases k <;> first | change 2 * F 0≤_ | change 2 * F 1≤_ | change 2 * F 2≤_
      all_goals dsimp only [F]
      all_goals
        nlinarith only [mul_pos (pos 0) (pos 1),
          mul_pos (pos 0) (pos 2), mul_pos (pos 1) (pos 2)]
    rw [Fin.sum_univ_three]; field_simp; linarith only [total]
  · intro n h nn high v s; have np : 0<(n : ℝ) := by exact_mod_cast nn
    have hp : 0<h := by linarith
    have dp : 0<h + n := by linarith
    have v0 : v 0=h := rfl; have vs i : v (Fin.succ i)=1 := rfl
    have s0 : s 0=h / (h + n) := rfl; have ss i : s (Fin.succ i)=1 / (h + n) := rfl
    have pos i : 0<v i ∧ s i ∈ Set.Ioo (0 : ℝ) 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨hp, div_pos hp dp, (div_lt_one dp).2 (by linarith)⟩
      · change 0<(1 : ℝ) ∧ 1 / (h + n) ∈ Set.Ioo (0 : ℝ) 1
        exact ⟨zero_lt_one, div_pos zero_lt_one dp, (div_lt_one dp).2 (by linarith)⟩
    have peak i : v i * (1 - s i)≤v 0 * (1 - s 0) := by
      refine Fin.cases le_rfl (fun j => ?_) i; rw [vs, ss, v0, s0]; field_simp
      have positive : (1 : ℝ)≤n := by exact_mod_cast Nat.succ_le_of_lt nn
      nlinarith only [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr positive)]
    have res := (gen v s 0 pos peak).2
    have nz : 0<v 0 * (1 - s 0) := mul_pos (pos 0).1 (sub_pos.mpr (pos 0).2.2)
    have e : (∑ i, (1 - v i * (1 - s i) / (v 0 * (1 - s 0))))=((n : ℝ) - 1) * (1 - 1 / h) := by
      rw [Fin.sum_univ_succ]; simp_rw [vs, ss]; rw [v0, s0]; simp
      field_simp [np.ne']; ring
    rwa [e] at res

end MathlibExt.GameTheory.ContestRebateRoster
