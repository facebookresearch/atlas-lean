/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombSAW.Planar

/-!
# The parafermionic observable in a parallelogram

At the critical activity `x_c = (2 cos (π/8))⁻¹` and spin `σ = 5/8`, the Duminil-Copin-Smirnov
vertex relation, summed over the parallelogram `InPara T L`, leaves only boundary terms. Its
real part reads `1 = cos (3π/8) A + B + cos (π/8) E_L + cos (π/4) E_R`, where each term sums
`x_c ^ (number of vertices)` over the walks from the origin ending next to one side: the bottom
(away from the origin), the top, the left and the right.

## Proof organization

A *term* is a walk `l` in the parallelogram together with a direction `d` of a final half-step
from its last vertex that does not go straight back. Its weight is
`x_c ^ l.length * ρ ^ W`, where `ρ = exp (iπ/8)` and `W` is the winding of the walk entered from
`below` and extended by the half-step. Since the heading of the half-step is `exp (iπW/3)` times
the initial heading, this is the summand of the vertex relation with `σ = 5/8`, up to a constant
factor. We show that the terms whose half-step leaves the parallelogram have total weight `1`:

* the two extensions of a term whose half-step enters a new vertex of the parallelogram have,
  together, the weight of that term (`1 = x_c (ρ + ρ⁻¹)`);
* the terms whose half-step returns to a vertex of the walk cancel in pairs, by reversing the
  loop they close (`loop_winding` makes the windings differ by `8`);
* the walk with one vertex has total weight `1`.

The real part of the remaining sum is the boundary identity, by the exit windings of `Planar`.

## References

* H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
  sqrt(2 + sqrt 2)*, Ann. of Math. 175 (2012), 1653–1665,
  [doi:10.4007/annals.2012.175.3.14](https://doi.org/10.4007/annals.2012.175.3.14).
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant
open Combinatorics.HoneycombBridge

namespace Observable

/-! ### The parallelogram is finite -/

private def paraBox (T L : ℕ) : Finset HoneycombVertex :=
  ((Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Ico (0 : ℤ) T) ×ˢ (Finset.univ : Finset Bool)).image
    fun p ↦ ⟨p.1.1, p.1.2, p.2⟩

private theorem mem_paraBox {T L : ℕ} {v : HoneycombVertex} (hv : InPara T L v) :
    v ∈ paraBox T L := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  exact Finset.mem_image.2 ⟨((v.x, v.y), v.side), by simp [h1, h2, h3, h4], rfl⟩

private instance instDecidableInPara (T L : ℕ) : DecidablePred (InPara T L) := fun v ↦ by
  unfold InPara; infer_instance

private theorem paraWalk_iff {T L : ℕ} {l : List HoneycombVertex} :
    ParaWalk T L l ↔
      (l.Nodup ∧ l.IsChain Adjacent) ∧ l.head? = some origin ∧ ∀ v ∈ l, InPara T L v :=
  Iff.rfl

end Observable

open Observable in
theorem finite_paraWalk (T L : ℕ) : {l | ParaWalk T L l}.Finite := by
  classical
  refine ((paraBox T L).powerset.finite_toSet.biUnion fun s _ ↦
    (s.toList.permutations.toFinset : Finset (List HoneycombVertex)).finite_toSet).subset ?_
  intro l hl
  obtain ⟨⟨hnd, -⟩, -, hall⟩ := paraWalk_iff.1 hl
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_powerset, List.mem_toFinset,
    List.mem_permutations, exists_prop]
  refine ⟨l.toFinset, fun v hv ↦ mem_paraBox (hall v (List.mem_toFinset.1 hv)), ?_⟩
  exact List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.nodup_toList _)
    (Finset.toList_toFinset _).symm

/-- The critical weight of the walks in the parallelogram with property `P`. -/
noncomputable def paraSum (T L : ℕ) (P : List HoneycombVertex → Prop) : ℝ :=
  ∑' l : {l // ParaWalk T L l ∧ P l}, criticalActivity ^ l.1.length

/-- Walks ending at a bottom vertex other than the origin. -/
noncomputable def paraA (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ i : ℤ, i ≠ 0 ∧ l.getLast? = some ⟨i, 0, false⟩

/-- Walks ending at a top vertex. -/
noncomputable def paraB (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ i : ℤ, l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩

/-- Walks ending at a left-side vertex. -/
noncomputable def paraEL (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ j : ℤ, l.getLast? = some ⟨-(L : ℤ), j, false⟩

/-- Walks ending at a right-side vertex. -/
noncomputable def paraER (T L : ℕ) : ℝ :=
  paraSum T L fun l ↦ ∃ j : ℤ, l.getLast? = some ⟨(L : ℤ), j, true⟩

namespace Observable

/-! ### Elementary facts about walks -/

private theorem ne_nil_of_paraWalk {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    l ≠ [] := by
  rintro rfl
  simp [paraWalk_iff] at hl

private theorem below_not_inPara {T L : ℕ} : ¬ InPara T L below := by
  simp [InPara, below]

private theorem step_side (v : HoneycombVertex) (d : Fin 3) : (step v d).side = !v.side := by
  rcases v with ⟨x, y, s⟩
  cases s <;> fin_cases d <;> rfl

private theorem step_ne (v : HoneycombVertex) (d : Fin 3) : step v d ≠ v := by
  intro h
  have := congrArg HoneycombVertex.side h
  rw [step_side] at this
  cases hs : v.side <;> simp [hs] at this

private theorem dirTo_step (v : HoneycombVertex) (d : Fin 3) : dirTo v (step v d) = some d := by
  have h : ∀ d' : Fin 3, (step v d' = step v d) ↔ d' = d := fun d' ↦ (step_injective v).eq_iff
  unfold dirTo
  simp only [h]
  fin_cases d <;> decide

/-- The direction of the step from `a` to `b` (meaningful when they are adjacent). -/
private def dirOf (a b : HoneycombVertex) : Fin 3 := (dirTo a b).getD 0

private theorem dirOf_step (v : HoneycombVertex) (d : Fin 3) : dirOf v (step v d) = d := by
  simp [dirOf, dirTo_step]

private theorem step_dirOf {a b : HoneycombVertex} (h : Adjacent a b) : step a (dirOf a b) = b := by
  obtain ⟨d, rfl⟩ := h
  rw [dirOf_step]

/-- The turn between two steps of given labels at a common vertex. -/
private def tau (a b : Fin 3) : ℤ := if b = a + 2 then 1 else if b = a + 1 then -1 else 0

private theorem turn_step (v : HoneycombVertex) (a b : Fin 3) :
    turn (step v a) v (step v b) = tau a b := by
  unfold turn
  rw [dirTo_step, dirTo_step]
  rfl

private theorem turn_swap (u v w : HoneycombVertex) : turn w v u = -turn u v w := by
  unfold turn
  generalize dirTo v u = p
  generalize dirTo v w = q
  revert p q
  decide

private theorem tau_three :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (tau a b = 1 ∨ tau a b = -1) ∧ tau a c = -tau a b ∧ tau c b = -tau a b := by
  decide

/-! ### Winding of concatenations -/

private theorem winding_cons3 (u v w : HoneycombVertex) (r : List HoneycombVertex) :
    winding (u :: v :: w :: r) = turn u v w + winding (v :: w :: r) := rfl

private theorem winding_pair (a b : HoneycombVertex) : winding [a, b] = 0 := rfl

private theorem winding_split (v w : HoneycombVertex) (Y : List HoneycombVertex) :
    ∀ (c : HoneycombVertex) (m : List HoneycombVertex),
      winding (c :: (m ++ v :: w :: Y)) =
        winding (c :: (m ++ [v])) + turn (m.getLastD c) v w + winding (v :: w :: Y)
  | c, [] => by simp [winding_cons3, winding_pair]
  | c, [c'] => by simp [winding_cons3, winding_pair]; ring
  | c, c' :: c'' :: m => by
      have ih := winding_split v w Y c' (c'' :: m)
      simp only [List.cons_append] at ih ⊢
      rw [winding_cons3, winding_cons3, ih]
      simp only [List.getLastD_cons]
      ring

private theorem winding_snoc (a b c : HoneycombVertex) (m : List HoneycombVertex) :
    winding (c :: (m ++ [a, b])) = winding (c :: (m ++ [a])) + turn (m.getLastD c) a b := by
  have := winding_split a b [] c m
  rwa [winding_pair, add_zero] at this

private theorem winding_reverse : ∀ l : List HoneycombVertex, winding l.reverse = -winding l
  | [] => rfl
  | [_] => rfl
  | [a, b] => by simp [winding_pair]
  | u :: v :: w :: r => by
      have ih := winding_reverse (v :: w :: r)
      obtain ⟨c, m, hcm⟩ : ∃ c m, r.reverse ++ [w] = c :: m := List.exists_cons_of_ne_nil (by simp)
      have h1 : (u :: v :: w :: r).reverse = (c :: m) ++ [v, u] := by rw [← hcm]; simp
      have h2 : (v :: w :: r).reverse = (c :: m) ++ [v] := by rw [← hcm]; simp
      have h3 : m.getLastD c = w := by
        have := congrArg (fun l ↦ List.getLastD l c) hcm
        simp only [List.getLastD_concat, List.getLastD_cons] at this
        exact this.symm
      rw [h1, List.cons_append, winding_snoc, ← List.cons_append, ← h2, ih, h3, winding_cons3,
        turn_swap w v u]
      ring

/-! ### The weight `ρ = exp (iπ/8)` -/

/-- `ρ = exp (iπ/8)`: the factor `exp (-iσπ/3) · exp (iπ/3)` per unit of winding. -/
private noncomputable def rho : ℂ := Complex.exp (↑(Real.pi / 8) * Complex.I)

private theorem rho_ne_zero : rho ≠ 0 := Complex.exp_ne_zero _

private theorem rho_zpow_eight : rho ^ (8 : ℤ) = -1 := by
  unfold rho
  rw [← Complex.exp_int_mul]
  have : ((8 : ℤ) : ℂ) * (↑(Real.pi / 8) * Complex.I) = ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

private theorem cos_pi_div_eight_pos : 0 < Real.cos (Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem rho_add_inv : rho + rho⁻¹ = 2 * (Real.cos (Real.pi / 8) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.two_cos]
  unfold rho
  rw [← Complex.exp_neg, neg_mul]

private theorem crit_mul : (criticalActivity : ℂ) * (rho + rho⁻¹) = 1 := by
  have h : (2 * (Real.cos (Real.pi / 8) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 cos_pi_div_eight_pos.ne')
  have hc : (criticalActivity : ℂ) = (2 * (Real.cos (Real.pi / 8) : ℂ))⁻¹ := by
    unfold criticalActivity; push_cast; rfl
  rw [rho_add_inv, hc]
  exact inv_mul_cancel₀ h

private theorem re_rho_zpow (n : ℤ) : (rho ^ n).re = Real.cos (n * Real.pi / 8) := by
  unfold rho
  rw [← Complex.exp_int_mul]
  have : (n : ℂ) * (↑(Real.pi / 8) * Complex.I) = ↑((n : ℝ) * Real.pi / 8) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

private theorem tau_sum (d : Fin 3) :
    ∑ d' ∈ Finset.univ.filter (· ≠ d), rho ^ tau d d' = rho + rho⁻¹ := by
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases d <;> simp [tau, zpow_neg] <;> ring

/-! ### Terms and their weights -/

/-- The last vertex of a walk entered from `below`. -/
private def lastV (l : List HoneycombVertex) : HoneycombVertex := l.getLastD below

/-- The vertex before the last one, `below` for a walk with one vertex. -/
private def prevV (l : List HoneycombVertex) : HoneycombVertex := lastV l.dropLast

/-- The target of the final half-step in direction `d`. -/
private def tgt (l : List HoneycombVertex) (d : Fin 3) : HoneycombVertex := step (lastV l) d

/-- The weight of a term. -/
private noncomputable def wt (l : List HoneycombVertex) (d : Fin 3) : ℂ :=
  (criticalActivity : ℂ) ^ l.length * rho ^ winding (below :: (l ++ [tgt l d]))

private theorem lastV_concat (l : List HoneycombVertex) (w : HoneycombVertex) :
    lastV (l ++ [w]) = w :=
  List.getLastD_concat

private theorem prevV_concat (l : List HoneycombVertex) (w : HoneycombVertex) :
    prevV (l ++ [w]) = lastV l := by
  unfold prevV; rw [List.dropLast_concat]

private theorem prevV_concat2 (l : List HoneycombVertex) (y z : HoneycombVertex) :
    prevV (l ++ [y, z]) = y := by
  rw [show l ++ [y, z] = (l ++ [y]) ++ [z] by simp, prevV_concat, lastV_concat]

private theorem tgt_concat (l : List HoneycombVertex) (w : HoneycombVertex) (d : Fin 3) :
    tgt (l ++ [w]) d = step w d := by
  unfold tgt; rw [lastV_concat]

private theorem getLast?_eq {l : List HoneycombVertex} (h : l ≠ []) :
    l.getLast? = some (lastV l) := by
  obtain ⟨l', b, rfl⟩ := (List.eq_nil_or_concat l).resolve_left h
  simp [lastV]

/-- The total weight of the terms of a walk. -/
private noncomputable def G (l : List HoneycombVertex) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d ↦ tgt l d ≠ prevV l), wt l d

/-- Terms entering a new vertex of the parallelogram. -/
private noncomputable def N (T L : ℕ) (l : List HoneycombVertex) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d ↦ InPara T L (tgt l d) ∧ tgt l d ∉ l), wt l d

/-- Terms returning to a vertex of the walk. -/
private noncomputable def Lp (l : List HoneycombVertex) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d ↦ tgt l d ≠ prevV l ∧ tgt l d ∈ l), wt l d

/-- Terms leaving the parallelogram. -/
private noncomputable def E (T L : ℕ) (l : List HoneycombVertex) : ℂ :=
  ∑ d ∈ Finset.univ.filter (fun d ↦ tgt l d ≠ prevV l ∧ ¬ InPara T L (tgt l d)), wt l d

/-- The two extensions of a term into its target have, together, the weight of the term. -/
private theorem G_concat (l : List HoneycombVertex) (d : Fin 3) :
    G (l ++ [tgt l d]) = wt l d := by
  have hlast : l.getLastD below = step (tgt l d) d := (step_step (lastV l) d).symm
  have hfilter : (Finset.univ.filter fun d' ↦ tgt (l ++ [tgt l d]) d' ≠ prevV (l ++ [tgt l d])) =
      Finset.univ.filter (· ≠ d) := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tgt_concat, prevV_concat]
    rw [show lastV l = step (tgt l d) d from hlast]
    exact (step_injective _).ne_iff
  have hwt : ∀ d', wt (l ++ [tgt l d]) d' = (criticalActivity : ℂ) * wt l d * rho ^ tau d d' := by
    intro d'
    unfold wt
    rw [tgt_concat, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, winding_snoc, hlast, turn_step, zpow_add₀ rho_ne_zero, pow_succ]
    ring
  unfold G
  rw [hfilter, Finset.sum_congr rfl fun d' _ ↦ hwt d', ← Finset.mul_sum, tau_sum, mul_right_comm,
    crit_mul, one_mul]

/-! ### Extending walks -/

private theorem paraWalk_concat {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l)
    {d : Fin 3} (hin : InPara T L (tgt l d)) (hnot : tgt l d ∉ l) :
    ParaWalk T L (l ++ [tgt l d]) := by
  have hne := ne_nil_of_paraWalk hl
  obtain ⟨⟨hnd, hch⟩, hhd, hall⟩ := paraWalk_iff.1 hl
  refine paraWalk_iff.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    rintro rfl
    exact hnot (hb ▸ ha)
  · refine List.IsChain.append hch (List.isChain_singleton _) fun x hx y hy ↦ ?_
    rw [getLast?_eq hne, Option.mem_def, Option.some_inj] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy
    subst hx hy
    exact ⟨d, rfl⟩
  · simp [List.head?_append, hhd]
  · intro v hv
    rcases List.mem_append.1 hv with h | h
    · exact hall v h
    · rw [List.mem_singleton] at h
      exact h ▸ hin

private theorem paraWalk_of_concat {T L : ℕ} {l : List HoneycombVertex} {w : HoneycombVertex}
    (hl : ParaWalk T L (l ++ [w])) (hne : l ≠ []) :
    ParaWalk T L l ∧ w ∉ l ∧ InPara T L w ∧ Adjacent (lastV l) w := by
  obtain ⟨⟨hnd, hch⟩, hhd, hall⟩ := paraWalk_iff.1 hl
  obtain ⟨hnd1, -, hdisj⟩ := List.nodup_append.1 hnd
  refine ⟨paraWalk_iff.2 ⟨⟨hnd1, hch.left_of_append⟩, ?_, fun v hv ↦ hall v (by simp [hv])⟩,
    fun h ↦ hdisj w h w (List.mem_singleton_self _) rfl, hall w (by simp), ?_⟩
  · rw [List.head?_append] at hhd
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa using hhd
  · exact (List.isChain_append.1 hch).2.2 (lastV l) (by rw [getLast?_eq hne]; rfl) w rfl

/-! ### Reversing loops -/

/-- Reverse the part of `l` after its first visit to `v`. -/
private def flipAt (v : HoneycombVertex) (l : List HoneycombVertex) : List HoneycombVertex :=
  l.take (l.idxOf v) ++ v :: (l.drop (l.idxOf v + 1)).reverse

private theorem flipAt_eq {v : HoneycombVertex} {pre post : List HoneycombVertex} (h : v ∉ pre) :
    flipAt v (pre ++ v :: post) = pre ++ v :: post.reverse := by
  have hi : (pre ++ v :: post).idxOf v = pre.length := by
    rw [List.idxOf_append_of_notMem h, List.idxOf_cons_self, add_zero]
  have hd : (pre ++ v :: post).drop (pre.length + 1) = post := by
    rw [show pre ++ v :: post = (pre ++ [v]) ++ post by simp,
      show pre.length + 1 = (pre ++ [v]).length by simp, List.drop_append_length]
  rw [flipAt, hi, hd, List.take_left]

private theorem adjacent_symm_eq : (fun a b ↦ Adjacent b a) = Adjacent := by
  funext a b
  exact propext ⟨Adjacent.symm, Adjacent.symm⟩

/-- The weights of a term returning to its walk and of its reversed partner cancel. -/
private theorem loop_pair {T L : ℕ} {l : List HoneycombVertex} {d : Fin 3} {v : HoneycombVertex}
    (hl : ParaWalk T L l) (hv : tgt l d = v) (hok : v ≠ prevV l) (hmem : v ∈ l) :
    ParaWalk T L (flipAt v l) ∧ tgt (flipAt v l) (dirOf (lastV (flipAt v l)) v) = v ∧
      v ≠ prevV (flipAt v l) ∧ v ∈ flipAt v l ∧ flipAt v (flipAt v l) = l ∧
      dirOf (lastV l) v = d ∧ flipAt v l ≠ l ∧
      wt l d + wt (flipAt v l) (dirOf (lastV (flipAt v l)) v) = 0 := by
  obtain ⟨⟨hnd, hch⟩, hhd, hall⟩ := paraWalk_iff.1 hl
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  have hvpre : v ∉ pre := fun h ↦ (List.nodup_append.1 hnd).2.2 v h v (by simp) rfl
  have hvpost : v ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hstep : step (lastV (pre ++ v :: post)) d = v := hv
  -- the walk continues for at least two vertices after `v`
  obtain ⟨w₁, rest₀, ur, rfl⟩ : ∃ w₁ rest₀ ur, post = w₁ :: (rest₀ ++ [ur]) := by
    rcases post with _ | ⟨w₁, post'⟩
    · exact absurd (by simpa [lastV_concat] using hstep) (step_ne v d)
    · rcases List.eq_nil_or_concat post' with rfl | ⟨rest₀, ur, rfl⟩
      · exact absurd (prevV_concat2 pre v w₁).symm hok
      · exact ⟨w₁, rest₀, ur, by simp⟩
  have hlast : lastV (pre ++ v :: w₁ :: (rest₀ ++ [ur])) = ur := by
    rw [show pre ++ v :: w₁ :: (rest₀ ++ [ur]) = (pre ++ v :: w₁ :: rest₀) ++ [ur] by simp,
      lastV_concat]
  rw [hlast] at hstep
  have hflip : flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])) =
      pre ++ v :: ur :: (rest₀.reverse ++ [w₁]) := by
    rw [flipAt_eq hvpre]; simp
  have hlast₂ : lastV (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur]))) = w₁ := by
    rw [hflip, show pre ++ v :: ur :: (rest₀.reverse ++ [w₁]) =
      (pre ++ v :: ur :: rest₀.reverse) ++ [w₁] by simp, lastV_concat]
  -- adjacencies at `v`
  have hvw₁ : Adjacent v w₁ := by
    have := hch.right_of_append
    exact (List.isChain_cons_cons.1 this).1
  have hvur : Adjacent v ur := Adjacent.symm ⟨d, hstep⟩
  have hdir₂ : step w₁ (dirOf w₁ v) = v := step_dirOf hvw₁.symm
  have hperm : List.Perm (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])))
      (pre ++ v :: w₁ :: (rest₀ ++ [ur])) := by
    rw [hflip]
    refine List.Perm.append_left pre (List.Perm.cons v ?_)
    have := List.reverse_perm (w₁ :: (rest₀ ++ [ur]))
    rwa [show (w₁ :: (rest₀ ++ [ur])).reverse = ur :: (rest₀.reverse ++ [w₁]) by simp] at this
  have hnd₂ : (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur]))).Nodup := hperm.nodup_iff.2 hnd
  have hw₁post : w₁ ∉ rest₀ ++ [ur] := by
    have h := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
    exact (List.nodup_cons.1 h).1
  have hw₁ur : w₁ ≠ ur := fun h ↦ hw₁post (by simp [h])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the reversed walk is a walk in the parallelogram
    refine paraWalk_iff.2 ⟨⟨hnd₂, ?_⟩, ?_, fun u hu ↦ hall u (hperm.mem_iff.1 hu)⟩
    · rw [hflip]
      have h1 := List.isChain_append.1 hch
      refine List.IsChain.append h1.1 ?_ ?_
      · refine List.isChain_cons.2 ⟨by simpa using hvur, ?_⟩
        have h2 : (w₁ :: (rest₀ ++ [ur])).IsChain Adjacent :=
          (List.isChain_cons.1 h1.2.1).2
        have h3 : (w₁ :: (rest₀ ++ [ur])).reverse.IsChain Adjacent :=
          List.isChain_reverse.2 (by rw [adjacent_symm_eq]; exact h2)
        simpa using h3
      · simpa using h1.2.2
    · rw [hflip]
      rcases pre with _ | ⟨b, pre⟩ <;> simpa using hhd
  · rw [hlast₂, tgt, hlast₂, hdir₂]
  · rw [hflip]
    rcases rest₀ with _ | ⟨r, rest₁⟩
    · rw [show pre ++ v :: ur :: (([] : List HoneycombVertex).reverse ++ [w₁]) =
        (pre ++ [v]) ++ [ur, w₁] by simp, prevV_concat2]
      exact fun h ↦ step_ne ur d (hstep.trans h)
    · rw [show pre ++ v :: ur :: ((r :: rest₁).reverse ++ [w₁]) =
        (pre ++ v :: ur :: rest₁.reverse) ++ [r, w₁] by simp, prevV_concat2]
      rintro rfl
      exact hvpost (by simp)
  · rw [hflip]; simp
  · rw [hflip, flipAt_eq hvpre]; simp
  · rw [hlast, ← hstep, dirOf_step]
  · intro h
    have := congrArg lastV h
    rw [hlast₂, hlast] at this
    exact hw₁ur this
  · -- the windings differ by eight
    have hlen : (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur]))).length =
        (pre ++ v :: w₁ :: (rest₀ ++ [ur])).length := hperm.length_eq
    have htgt₂ : tgt (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])))
        (dirOf (lastV (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])))) v) = v := by
      rw [hlast₂, tgt, hlast₂, hdir₂]
    have hW₁ : winding (below :: ((pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) =
        winding (below :: (pre ++ [v])) +
        turn (pre.getLastD below) v w₁ + winding (v :: w₁ :: (rest₀ ++ [ur, v])) := by
      rw [show (pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v] =
        pre ++ v :: w₁ :: (rest₀ ++ [ur, v]) by simp, winding_split]
    have hW₂ : winding (below :: (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) =
        winding (below :: (pre ++ [v])) +
        turn (pre.getLastD below) v ur - winding (v :: w₁ :: (rest₀ ++ [ur, v])) := by
      rw [hflip, show (pre ++ v :: ur :: (rest₀.reverse ++ [w₁])) ++ [v] =
        pre ++ v :: ur :: (rest₀.reverse ++ [w₁, v]) by simp, winding_split]
      have hrev : (v :: w₁ :: (rest₀ ++ [ur, v])).reverse =
          v :: ur :: (rest₀.reverse ++ [w₁, v]) := by simp
      rw [← hrev, winding_reverse]
      ring
    have hcyc : cycleWinding (v :: w₁ :: (rest₀ ++ [ur])) =
        turn ur v w₁ + winding (v :: w₁ :: (rest₀ ++ [ur, v])) := by
      have h1 : (v :: w₁ :: (rest₀ ++ [ur])).getLast? = some ur := by
        rw [show v :: w₁ :: (rest₀ ++ [ur]) = (v :: w₁ :: rest₀) ++ [ur] by simp]
        exact List.getLast?_concat
      have h2 : (v :: w₁ :: (rest₀ ++ [ur])).head? = some v := rfl
      rw [cycleWinding, h1, h2]
      change winding (ur :: ((v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) = _
      rw [show (v :: w₁ :: (rest₀ ++ [ur])) ++ [v] = v :: w₁ :: (rest₀ ++ [ur, v]) by simp,
        winding_cons3]
    have hloop : cycleWinding (v :: w₁ :: (rest₀ ++ [ur])) =
        -6 * turn (pre.getLastD below) v w₁ := by
      have hclose : Adjacent ((w₁ :: (rest₀ ++ [ur])).getLast (List.cons_ne_nil _ _)) v := by
        rw [List.getLast_eq_getLastD, List.getLastD_concat]
        exact ⟨d, hstep⟩
      have := loop_winding pre (rest₀ ++ [ur]) v w₁ ⟨hnd, hch⟩ hhd
        (fun u hu ↦ (hall u hu).1) (by simp) hclose
      rwa [List.getLast_eq_getLastD] at this
    -- labels of the three neighbors of `v`
    have ht₀mem : pre.getLastD below ∈ below :: pre := List.getLastD_mem_cons
    have hnot_pre : ∀ u ∈ v :: w₁ :: (rest₀ ++ [ur]), u ∉ below :: pre := by
      intro u hu hu'
      rcases List.mem_cons.1 hu' with rfl | hu'
      · exact below_not_inPara (hall _ (List.mem_append_right _ hu))
      · exact (List.nodup_append.1 hnd).2.2 u hu' u hu rfl
    have ht₀w₁ : pre.getLastD below ≠ w₁ := fun h ↦ hnot_pre w₁ (by simp) (h ▸ ht₀mem)
    have ht₀ur : pre.getLastD below ≠ ur := fun h ↦ hnot_pre ur (by simp) (h ▸ ht₀mem)
    have hvt₀ : Adjacent v (pre.getLastD below) := by
      rcases pre.eq_nil_or_concat with hpre | ⟨pre', b, hpre⟩
      · subst hpre
        have hvo : v = origin := by simpa using hhd
        subst hvo
        exact ⟨2, by decide⟩
      · subst hpre
        have h1 := (List.isChain_append.1 hch).2.2 b (by simp) v (by simp)
        have hb : (pre'.concat b).getLastD below = b := by simp
        rw [hb]; exact h1.symm
    obtain ⟨a, ha⟩ := hvt₀
    obtain ⟨b, hb⟩ := hvw₁
    obtain ⟨c, hc⟩ := hvur
    have hab : a ≠ b := fun h ↦ ht₀w₁ (by rw [← ha, ← hb, h])
    have hac : a ≠ c := fun h ↦ ht₀ur (by rw [← ha, ← hc, h])
    have hbc : b ≠ c := fun h ↦ hw₁ur (by rw [← hb, ← hc, h])
    obtain ⟨hε, h₁, h₂⟩ := tau_three a b c hab hac hbc
    have e₁ : turn (pre.getLastD below) v w₁ = tau a b := by rw [← ha, ← hb, turn_step]
    have e₂ : turn (pre.getLastD below) v ur = tau a c := by rw [← ha, ← hc, turn_step]
    have e₃ : turn ur v w₁ = tau c b := by rw [← hc, ← hb, turn_step]
    have hW : winding (below :: (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) =
          winding (below :: ((pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) + 8 ∨
        winding (below :: (flipAt v (pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) =
          winding (below :: ((pre ++ v :: w₁ :: (rest₀ ++ [ur])) ++ [v])) - 8 := by
      omega
    unfold wt
    rw [hv, htgt₂, hlen, ← mul_add]
    refine mul_eq_zero_of_right _ ?_
    rcases hW with h | h <;> rw [h]
    · rw [zpow_add₀ rho_ne_zero, rho_zpow_eight]; ring
    · rw [zpow_sub₀ rho_ne_zero, rho_zpow_eight]; ring

/-! ### Splitting the terms of a walk -/

private theorem mem_W {T L : ℕ} {l : List HoneycombVertex} :
    l ∈ (finite_paraWalk T L).toFinset ↔ ParaWalk T L l :=
  Set.Finite.mem_toFinset _

private theorem prevV_mem (l : List HoneycombVertex) : prevV l = below ∨ prevV l ∈ l := by
  have h : prevV l ∈ below :: l.dropLast := List.getLastD_mem_cons
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  · exact Or.inr ((List.dropLast_sublist l).subset h)

private theorem G_split {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    G l = N T L l + Lp l + E T L l := by
  unfold G N Lp E
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hmemIn : tgt l d ∈ l → InPara T L (tgt l d) := fun h ↦ (paraWalk_iff.1 hl).2.2 _ h
  by_cases h1 : tgt l d ≠ prevV l
  · by_cases h2 : tgt l d ∈ l
    · rw [ite_eq_left h1, ite_eq_right (fun h ↦ h.2 h2), ite_eq_left ⟨h1, h2⟩,
        ite_eq_right (fun h ↦ h.2 (hmemIn h2))]
      ring
    · by_cases h3 : InPara T L (tgt l d)
      · rw [ite_eq_left h1, ite_eq_left ⟨h3, h2⟩, ite_eq_right (fun h ↦ h2 h.2),
          ite_eq_right (fun h ↦ h.2 h3)]
        ring
      · rw [ite_eq_left h1, ite_eq_right (fun h ↦ h3 h.1), ite_eq_right (fun h ↦ h2 h.2),
          ite_eq_left ⟨h1, h3⟩]
        ring
  · have he : tgt l d = prevV l := not_not.1 h1
    have hN : ¬ (InPara T L (tgt l d) ∧ tgt l d ∉ l) := by
      rintro ⟨hin, hnot⟩
      rcases prevV_mem l with h | h
      · rw [he, h] at hin; exact below_not_inPara hin
      · rw [← he] at h; exact hnot h
    rw [ite_eq_right h1, ite_eq_right hN, ite_eq_right (fun h ↦ h1 h.1),
      ite_eq_right (fun h ↦ h1 h.1)]
    ring

private theorem origin_paraWalk {T L : ℕ} (hT : 1 ≤ T) : ParaWalk T L [origin] := by
  refine paraWalk_iff.2 ⟨⟨List.nodup_singleton _, List.isChain_singleton _⟩, rfl, ?_⟩
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < T ∧ -(L : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ L
  omega

/-- The terms entering a new vertex carry the weight of all walks but the one-vertex walk. -/
private theorem sum_G {T L : ℕ} (hT : 1 ≤ T) :
    ∑ l ∈ (finite_paraWalk T L).toFinset, G l =
      1 + ∑ l ∈ (finite_paraWalk T L).toFinset, N T L l := by
  have h0 : [origin] ∈ (finite_paraWalk T L).toFinset := mem_W.2 (origin_paraWalk hT)
  rw [← Finset.add_sum_erase _ G h0]
  congr 1
  · have : [origin] = ([] : List HoneycombVertex) ++ [tgt [] 2] := by decide
    rw [this, G_concat]
    simp [wt, winding_pair]
  · symm
    calc ∑ l ∈ (finite_paraWalk T L).toFinset, N T L l
        = ∑ p ∈ (finite_paraWalk T L).toFinset.sigma
            (fun l ↦ Finset.univ.filter fun d ↦ InPara T L (tgt l d) ∧ tgt l d ∉ l),
            G (p.1 ++ [tgt p.1 p.2]) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          unfold N
          exact Finset.sum_congr rfl fun d _ ↦ (G_concat l d).symm
      _ = ∑ l ∈ (finite_paraWalk T L).toFinset.erase [origin], G l := by
          refine Finset.sum_bij (fun p _ ↦ p.1 ++ [tgt p.1 p.2]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · rintro ⟨l, d⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            obtain ⟨hl, hin, hnot⟩ := hp
            have hl' := mem_W.1 hl
            refine Finset.mem_erase.2 ⟨fun h ↦ ?_, mem_W.2 (paraWalk_concat hl' hin hnot)⟩
            have := congrArg List.length h
            simp only [List.length_append, List.length_singleton, Nat.add_eq_right,
              List.length_eq_zero_iff] at this
            exact ne_nil_of_paraWalk hl' this
          · rintro ⟨l₁, d₁⟩ _ ⟨l₂, d₂⟩ _ h
            obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
            have : d₁ = d₂ := step_injective _ (List.cons.inj h').1
            subst this
            rfl
          · intro l' hl'
            obtain ⟨hne', hl'⟩ := Finset.mem_erase.1 hl'
            have hpw := mem_W.1 hl'
            obtain ⟨l, w, rfl⟩ :=
              (List.eq_nil_or_concat l').resolve_left (ne_nil_of_paraWalk hpw)
            rw [List.concat_eq_append] at hne' hpw
            have hne : l ≠ [] := by
              rintro rfl
              apply hne'
              obtain ⟨-, hhd, -⟩ := paraWalk_iff.1 hpw
              simpa using hhd
            obtain ⟨hl, hw, hin, ⟨d, hd⟩⟩ := paraWalk_of_concat hpw hne
            refine ⟨⟨l, d⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨mem_W.2 hl, ?_, ?_⟩
              · rw [tgt, hd]; exact hin
              · rw [tgt, hd]; exact hw
            · change l ++ [tgt l d] = l.concat w
              rw [List.concat_eq_append, tgt, hd]

/-- The terms returning to their walk cancel in pairs. -/
private theorem sum_Lp {T L : ℕ} : ∑ l ∈ (finite_paraWalk T L).toFinset, Lp l = 0 := by
  have hs : ∑ l ∈ (finite_paraWalk T L).toFinset, Lp l =
      ∑ p ∈ (finite_paraWalk T L).toFinset.sigma
        (fun l ↦ Finset.univ.filter fun d ↦ tgt l d ≠ prevV l ∧ tgt l d ∈ l), wt p.1 p.2 := by
    rw [Finset.sum_sigma]
    rfl
  rw [hs]
  refine Finset.sum_involution (fun p _ ↦ ⟨flipAt (tgt p.1 p.2) p.1,
    dirOf (lastV (flipAt (tgt p.1 p.2) p.1)) (tgt p.1 p.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨l, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (loop_pair (mem_W.1 hp.1) rfl hp.2.1 hp.2.2).2.2.2.2.2.2.2
  · rintro ⟨l, d⟩ hp - h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (loop_pair (mem_W.1 hp.1) rfl hp.2.1 hp.2.2).2.2.2.2.2.2.1 (congrArg Sigma.fst h)
  · rintro ⟨l, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h1, h2, h3, h4, -⟩ := loop_pair (mem_W.1 hp.1) rfl hp.2.1 hp.2.2
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨mem_W.2 h1, by rw [h2]; exact h3, by rw [h2]; exact h4⟩
  · rintro ⟨l, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨-, h2, -, -, h5, h6, -⟩ := loop_pair (mem_W.1 hp.1) rfl hp.2.1 hp.2.2
    dsimp only
    rw [h2, h5, h6]

/-! ### The exits -/

private theorem inPara_iff {T L : ℕ} {x y : ℤ} {s : Bool} :
    InPara T L ⟨x, y, s⟩ ↔ 0 ≤ y ∧ y < T ∧ -(L : ℤ) ≤ x ∧ x ≤ L :=
  Iff.rfl

private theorem step_f1 (x y : ℤ) : step ⟨x, y, false⟩ 1 = ⟨x - 1, y, true⟩ := rfl
private theorem step_f2 (x y : ℤ) : step ⟨x, y, false⟩ 2 = ⟨x, y - 1, true⟩ := rfl
private theorem step_t1 (x y : ℤ) : step ⟨x, y, true⟩ 1 = ⟨x + 1, y, false⟩ := rfl
private theorem step_t2 (x y : ℤ) : step ⟨x, y, true⟩ 2 = ⟨x, y + 1, false⟩ := rfl

private theorem exit_setup {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    l.getLast? = some (lastV l) ∧ InPara T L (lastV l) := by
  have hz := getLast?_eq (ne_nil_of_paraWalk hl)
  refine ⟨hz, (paraWalk_iff.1 hl).2.2 _ ?_⟩
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hz
  have : lastV l ∈ ys ++ [lastV l] := by simp
  rwa [← hys] at this

private theorem re_wt (l : List HoneycombVertex) (d : Fin 3) :
    (wt l d).re = criticalActivity ^ l.length *
      Real.cos (winding (below :: (l ++ [tgt l d])) * Real.pi / 8) := by
  unfold wt
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, re_rho_zpow]

private theorem eq_singleton_of_lastV {T L : ℕ} {l : List HoneycombVertex}
    (hl : ParaWalk T L l) (h : lastV l = origin) : l = [origin] := by
  obtain ⟨⟨hnd, -⟩, hhd, -⟩ := paraWalk_iff.1 hl
  obtain ⟨ys, w, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (ne_nil_of_paraWalk hl)
  rw [List.concat_eq_append] at hnd hhd h ⊢
  rw [lastV_concat] at h
  subst h
  rcases ys with _ | ⟨b, ys⟩
  · rfl
  · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp at hnd

private theorem cond_iff {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) (d : Fin 3) :
    (tgt l d ≠ prevV l ∧ ¬ InPara T L (tgt l d)) ↔
      (¬ InPara T L (tgt l d) ∧ tgt l d ≠ below) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hb ↦ ?_⟩
    obtain ⟨-, hin⟩ := exit_setup hl
    have hu : lastV l = step below d := by rw [← hb, tgt, step_step]
    rw [hu] at hin
    fin_cases d
    · exact absurd hin.1 (by decide)
    · exact absurd hin.1 (by decide)
    · have ho : lastV l = origin := by rw [hu]; decide
      have := eq_singleton_of_lastV hl ho
      subst this
      exact h1 (hb.trans rfl)
  · rintro ⟨h1, h2⟩
    refine ⟨fun he ↦ ?_, h1⟩
    rcases prevV_mem l with h | h
    · exact h2 (he.trans h)
    · exact h1 (by rw [he]; exact (paraWalk_iff.1 hl).2.2 _ h)

private theorem exit0 {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    (if ¬ InPara T L (tgt l 0) ∧ tgt l 0 ≠ below then (wt l 0).re else 0) = 0 := by
  obtain ⟨-, hin⟩ := exit_setup hl
  refine ite_eq_right fun h ↦ h.1 ?_
  unfold tgt
  generalize lastV l = u at hin ⊢
  rcases u with ⟨x, y, s⟩
  cases s <;> exact hin

open Classical in
private theorem exit1 {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    (if ¬ InPara T L (tgt l 1) ∧ tgt l 1 ≠ below then (wt l 1).re else 0) =
      Real.cos (Real.pi / 8) * (if ∃ j : ℤ, l.getLast? = some ⟨-(L : ℤ), j, false⟩ then
          criticalActivity ^ l.length else 0) +
        Real.cos (Real.pi / 4) * (if ∃ j : ℤ, l.getLast? = some ⟨(L : ℤ), j, true⟩ then
          criticalActivity ^ l.length else 0) := by
  obtain ⟨hz, hin⟩ := exit_setup hl
  rw [re_wt]
  unfold tgt
  generalize lastV l = u at hz hin ⊢
  rcases u with ⟨x, y, s⟩
  rw [inPara_iff] at hin
  cases s
  · rw [step_f1]
    by_cases hx : x = -L
    · subst hx
      rw [ite_eq_left ⟨by rw [inPara_iff]; omega,
          fun h ↦ by have := congrArg HoneycombVertex.y h; simp [below] at this; omega⟩,
        ite_eq_left ⟨y, hz⟩, ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj),
        winding_exit_left hl hz, Int.cast_one, one_mul]
      ring
    · rw [ite_eq_right (by rintro ⟨h, -⟩; rw [inPara_iff] at h; omega),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj; omega),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj)]
      ring
  · rw [step_t1]
    by_cases hx : x = L
    · subst hx
      rw [ite_eq_left ⟨by rw [inPara_iff]; omega, fun h ↦ by simp [below] at h⟩,
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj), ite_eq_left ⟨y, hz⟩,
        winding_exit_right hl hz,
        show ((-2 : ℤ) : ℝ) * Real.pi / 8 = -(Real.pi / 4) by push_cast; ring, Real.cos_neg]
      ring
    · rw [ite_eq_right (by rintro ⟨h, -⟩; rw [inPara_iff] at h; omega),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj; omega)]
      ring

open Classical in
private theorem exit2 {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    (if ¬ InPara T L (tgt l 2) ∧ tgt l 2 ≠ below then (wt l 2).re else 0) =
      Real.cos (3 * Real.pi / 8) * (if ∃ i : ℤ, i ≠ 0 ∧ l.getLast? = some ⟨i, 0, false⟩ then
          criticalActivity ^ l.length else 0) +
        (if ∃ i : ℤ, l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩ then
          criticalActivity ^ l.length else 0) := by
  obtain ⟨hz, hin⟩ := exit_setup hl
  rw [re_wt]
  unfold tgt
  generalize lastV l = u at hz hin ⊢
  rcases u with ⟨x, y, s⟩
  rw [inPara_iff] at hin
  cases s
  · rw [step_f2]
    by_cases hy : y = 0
    · subst hy
      by_cases hx0 : x = 0
      · subst hx0
        rw [ite_eq_right (fun h ↦ h.2 (by decide)),
          ite_eq_right (by rintro ⟨i, hi, hj⟩; simp [hz] at hj; omega),
          ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj)]
        ring
      · rw [ite_eq_left ⟨by rw [inPara_iff]; omega,
            fun h ↦ hx0 (by have := congrArg HoneycombVertex.x h; simpa [below] using this)⟩,
          ite_eq_left ⟨x, hx0, hz⟩, ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj), zero_sub,
          winding_exit_bottom hl hx0 hz]
        split_ifs
        · push_cast; ring
        · rw [show ((-3 : ℤ) : ℝ) * Real.pi / 8 = -(3 * Real.pi / 8) by push_cast; ring,
            Real.cos_neg]
          ring
    · rw [ite_eq_right (by rintro ⟨h, -⟩; rw [inPara_iff] at h; omega),
        ite_eq_right (by rintro ⟨i, hi, hj⟩; simp [hz] at hj; omega),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj)]
      ring
  · rw [step_t2]
    by_cases hy : y = (T : ℤ) - 1
    · subst hy
      rw [ite_eq_left ⟨by rw [inPara_iff]; omega, fun h ↦ by simp [below] at h⟩,
        ite_eq_right (by rintro ⟨i, hi, hj⟩; simp [hz] at hj), ite_eq_left ⟨x, hz⟩, sub_add_cancel,
        winding_exit_top hl hz, Int.cast_zero, zero_mul, zero_div, Real.cos_zero]
      ring
    · rw [ite_eq_right (by rintro ⟨h, -⟩; rw [inPara_iff] at h; omega),
        ite_eq_right (by rintro ⟨i, hi, hj⟩; simp [hz] at hj),
        ite_eq_right (by rintro ⟨j, hj⟩; simp [hz] at hj; omega)]
      ring

open Classical in
private theorem E_re {T L : ℕ} {l : List HoneycombVertex} (hl : ParaWalk T L l) :
    (E T L l).re =
      Real.cos (3 * Real.pi / 8) * (if ∃ i : ℤ, i ≠ 0 ∧ l.getLast? = some ⟨i, 0, false⟩ then
          criticalActivity ^ l.length else 0) +
        (if ∃ i : ℤ, l.getLast? = some ⟨i, (T : ℤ) - 1, true⟩ then
          criticalActivity ^ l.length else 0) +
        Real.cos (Real.pi / 8) * (if ∃ j : ℤ, l.getLast? = some ⟨-(L : ℤ), j, false⟩ then
          criticalActivity ^ l.length else 0) +
        Real.cos (Real.pi / 4) * (if ∃ j : ℤ, l.getLast? = some ⟨(L : ℤ), j, true⟩ then
          criticalActivity ^ l.length else 0) := by
  have hsplit : E T L l =
      ∑ d, if ¬ InPara T L (tgt l d) ∧ tgt l d ≠ below then wt l d else 0 := by
    unfold E
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ ↦ if_congr (cond_iff hl d) rfl rfl
  rw [hsplit, Complex.re_sum, Fin.sum_univ_three]
  simp only [apply_ite Complex.re, Complex.zero_re]
  rw [exit0 hl, exit1 hl, exit2 hl]
  ring

private theorem paraSum_eq (T L : ℕ) (P : List HoneycombVertex → Prop) [DecidablePred P] :
    paraSum T L P = ∑ l ∈ (finite_paraWalk T L).toFinset,
      if P l then criticalActivity ^ l.length else 0 := by
  have : Finite {l // ParaWalk T L l ∧ P l} :=
    ((finite_paraWalk T L).subset (t := {l | ParaWalk T L l ∧ P l}) fun _ hl ↦ hl.1).to_subtype
  have := Fintype.ofFinite {l // ParaWalk T L l ∧ P l}
  rw [paraSum, tsum_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype ((finite_paraWalk T L).toFinset.filter P) (fun l ↦ by simp)
    (fun l ↦ criticalActivity ^ l.length)).symm

end Observable

open Observable in
/-- **Boundary identity in a parallelogram.** Let $T \ge 1$ and $L \ge 0$ be integers and
$x_c = (2\cos(\pi/8))^{-1}$. Weight each self-avoiding walk from the origin that stays in the
parallelogram $0 \le y < T$, $-L \le x \le L$ by $x_c$ to the number of its listed vertices,
and let $A$, $B$, $E_L$ and $E_R$ be the total weights of those walks that end at a bottom
vertex other than the origin, at a top vertex, at a left-side vertex and at a right-side
vertex, respectively. Then
$$\cos(3\pi/8)\,A + B + \cos(\pi/8)\,E_L + \cos(\pi/4)\,E_R = 1.$$

Source: adapted from H. Duminil-Copin and S. Smirnov, Ann. of Math. 175 (2012), 1653–1665,
Lemma 2, which states the identity for a trapezoid; the source does not state this
parallelogram form or its side coefficients. -/
theorem boundary_identity {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    Real.cos (3 * Real.pi / 8) * paraA T L + paraB T L +
      Real.cos (Real.pi / 8) * paraEL T L + Real.cos (Real.pi / 4) * paraER T L = 1 := by
  classical
  have hE : ∑ l ∈ (finite_paraWalk T L).toFinset, E T L l = 1 := by
    have h1 := sum_G (L := L) hT
    have h2 := sum_Lp (T := T) (L := L)
    have h3 : ∑ l ∈ (finite_paraWalk T L).toFinset, G l =
        ∑ l ∈ (finite_paraWalk T L).toFinset, N T L l +
          ∑ l ∈ (finite_paraWalk T L).toFinset, Lp l +
            ∑ l ∈ (finite_paraWalk T L).toFinset, E T L l := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l hl ↦ G_split (mem_W.1 hl)
    rw [h3, h2, add_zero] at h1
    linear_combination h1
  have hre := congrArg Complex.re hE
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [paraA, paraB, paraEL, paraER, paraSum_eq, paraSum_eq, paraSum_eq, paraSum_eq,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hre]
  exact Finset.sum_congr rfl fun l hl ↦ (E_re (mem_W.1 hl)).symm

end Combinatorics.HoneycombSAW
