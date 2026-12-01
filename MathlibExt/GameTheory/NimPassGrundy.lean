/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.GameTheory.NimPassIndicator
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Bitwise
import MathlibExt.GameTheory.ChocolateBarNSPropertyExistsOfLtFoldlXor
import MathlibExt.GameTheory.ChocolateBarNSPropertyImageXorEq
import MathlibExt.GameTheory.ChocolateBarNSPropertyGrundy
public import Mathlib.Data.Fin.VecNotation

/-! # Grundy numbers of height-one chocolate bars

When each coordinate section reaches height one, every legal position has its nim-sum value
exactly when all section thresholds are even. The argument also covers Nim with a restricted
pass.

For strictly positive pile thresholds, the Grundy number of every legal position is the
nim-sum of its pile sizes and pass bit if and only if every threshold is even. Here a
pass-on position is legal only if at least one pile meets its threshold. The positivity
hypothesis matters: a zero threshold would keep the pass available regardless of the other
thresholds, so an odd threshold could no longer force the pass to be lost.

## References

* Ryohei Miyadera, Hikaru Manabe and Aditi Singh,
  *Generalizations of Two-Dimensional and Three-Dimensional Chocolate Bar Games*,
  INTEGERS 25 (2025), Article G3, pp. 1–29, Definitions 15–17 and 20–21, Theorem 7,
  Lemma 10 and Corollary 2. The mex argument here specializes the height-cut argument
  to a single pass bit; the converse uses a move across an odd threshold.
* The proof uses `exists_of_lt_foldl_xor` and `foldl_xor_update` from
  `MathlibExt.GameTheory.ChocolateBarNSPropertyExistsOfLtFoldlXor`, and
  `nimPassIndicator_sections_hasNSProperty_iff` from `MathlibExt.GameTheory.NimPassIndicator`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Grundy number of a chocolate bar with a height function.** Let $s \in \mathbb{N}$ and
$F : \mathbb{N}^s \to \mathbb{N}$. In the formal game at $(x, y)$, a move either lowers one
coordinate $x_i$ to some $a < x_i$, clamping the height to $\min(F(x'), y)$ for the new position
$x'$, or lowers the height $y$ to some $v < y$. The value is the mex (least natural number not
attained) of the values of the positions reachable in one move. This recursion is defined for
arbitrary $F$, $x \in \mathbb{N}^s$, and $y \in \mathbb{N}$.

When $F$ is monotone for the coordinatewise order and $y \le F(x)$, the value is the Grundy
number of the $(s + 1)$-dimensional chocolate bar $\mathrm{CB}(F, x_1, \dots, x_s, y)$, whose
column at $u \le x$ has height $\min(F(u), y) + 1$. After a coordinate cut to $x'$, monotonicity
gives $F(u) \le F(x')$ for each remaining column $u \le x'$, so the clamp leaves those columns
unchanged. For nonmonotone $F$, a formal move need not agree with a geometric cut.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Definitions 15, 16 and 17 (and Definition 13 with second function `0`). -/
public noncomputable def heightChocolateBarGrundy {s : ℕ} (F : (Fin s → ℕ) → ℕ)
    (x : Fin s → ℕ) (y : ℕ) : ℕ :=
  sInf {m | (∀ i u, u < x i → heightChocolateBarGrundy F (Function.update x i u)
      (min (F (Function.update x i u)) y) ≠ m) ∧
    ∀ v, v < y → heightChocolateBarGrundy F x v ≠ m}
termination_by (∑ t, x t) + y
decreasing_by
  · have hlt : ∑ t, Function.update x i u t < ∑ t, x t := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, by simpa⟩
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne hj]
    have := min_le_right (F (Function.update x i u)) y
    omega
  · omega

/-- **Mex recursion for chocolate bars with a height function.** Let $s \in \mathbb{N}$ and
$F : \mathbb{N}^s \to \mathbb{N}$, and write $G(x, y)$ for `heightChocolateBarGrundy F x y`.
For all $x \in \mathbb{N}^s$ and $y \in \mathbb{N}$, $G(x, y)$ is the least natural number $m$
such that $m \ne G(x', \min(F(x'), y))$ for every $x'$ obtained from $x$ by lowering one
coordinate $x_i$ to some $u < x_i$, and $m \ne G(x, v)$ for every $v < y$.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Definition 17. -/
public theorem heightChocolateBarGrundy_eq {s : ℕ} (F : (Fin s → ℕ) → ℕ) (x : Fin s → ℕ)
    (y : ℕ) :
    heightChocolateBarGrundy F x y =
      sInf {m | (∀ i u, u < x i → heightChocolateBarGrundy F (Function.update x i u)
          (min (F (Function.update x i u)) y) ≠ m) ∧
        ∀ v, v < y → heightChocolateBarGrundy F x v ≠ m} := by
  rw [heightChocolateBarGrundy]

local notation "pileXor" x:max => (List.foldl (· ^^^ ·) 0 (List.ofFn x))

private theorem xor_one_div_two (u : ℕ) : (u ^^^ 1) / 2 = u / 2 := by
  simpa using (Nat.xor_div_two (a := u) (b := 1))

private theorem heightChocolateBarGrundy_eq_xor_of_pair {s : ℕ} {F : (Fin s → ℕ) → ℕ}
    (hle : ∀ x, F x ≤ 1)
    (hpair : ∀ (x : Fin s → ℕ) i {u v : ℕ}, u / 2 = v / 2 →
      F (Function.update x i u) = F (Function.update x i v))
    (x : Fin s → ℕ) (p : ℕ) (hp : p ≤ F x) :
    heightChocolateBarGrundy F x p = pileXor x ^^^ p := by
  have hp_le := hp.trans (hle x)
  have hcut (i : Fin s) (u : ℕ) (hu : u < x i) :
      heightChocolateBarGrundy F (Function.update x i u) (min (F (Function.update x i u)) p) =
        pileXor (Function.update x i u) ^^^ min (F (Function.update x i u)) p :=
    heightChocolateBarGrundy_eq_xor_of_pair hle hpair _ _ (min_le_left ..)
  have hpass (v : ℕ) (hv : v < p) : heightChocolateBarGrundy F x v = pileXor x ^^^ v :=
    heightChocolateBarGrundy_eq_xor_of_pair hle hpair x v (hv.le.trans hp)
  have hupdate (i : Fin s) (u : ℕ) :
      pileXor (Function.update x i u) = pileXor x ^^^ (x i ^^^ u) := by
    simpa only [Nat.xor_xor_cancel_left] using foldl_xor_update x i (x i ^^^ u)
  rw [heightChocolateBarGrundy_eq]
  let missing : Set ℕ := {c | (∀ i u, u < x i →
      heightChocolateBarGrundy F (Function.update x i u) (min (F (Function.update x i u)) p) ≠ c) ∧
    ∀ v, v < p → heightChocolateBarGrundy F x v ≠ c}
  change sInf missing = pileXor x ^^^ p
  have hmissing : pileXor x ^^^ p ∈ missing := by
    refine ⟨?_, fun v hv h ↦ hv.ne (by simpa only [hpass v hv, Nat.xor_right_inj] using h)⟩
    intro i u hu h
    rw [hcut i u hu, hupdate] at h
    by_cases hkeep : p ≤ F (Function.update x i u)
    · rw [min_eq_right hkeep, Nat.xor_left_inj] at h
      have hz := Nat.xor_right_injective (h.trans (Nat.xor_zero _).symm)
      exact hu.ne (Nat.xor_eq_zero_iff.mp hz).symm
    · have hp1 : p = 1 := by omega
      have hu0 : F (Function.update x i u) = 0 := by omega
      rw [hp1, hu0, Nat.zero_min, Nat.xor_zero, Nat.xor_right_inj] at h
      have hu_eq : u = x i ^^^ 1 := by
        simpa only [Nat.xor_xor_cancel_left] using congrArg (fun n ↦ x i ^^^ n) h
      rw [hu_eq, hpair x i (xor_one_div_two _), Function.update_eq_self] at hu0
      omega
  refine le_antisymm (Nat.sInf_le hmissing) ?_
  by_contra! hlt
  have hmex := Nat.sInf_mem (s := missing) ⟨_, hmissing⟩
  rcases exists_of_lt_foldl_xor (f := fun i _ ↦ x i) (fun i ↦ hasNSProperty_const (x i))
      (fun _ ↦ le_rfl) hlt with ⟨i, u, hu, he⟩ | ⟨v, hv, he⟩
  · by_cases hkeep : p ≤ F (Function.update x i u)
    · exact hmex.1 i u hu (by rw [hcut i u hu, min_eq_right hkeep, ← he])
    · have hp1 : p = 1 := by omega
      have hu0 : F (Function.update x i u) = 0 := by omega
      let v := u ^^^ 1
      have hvdiv : v / 2 = u / 2 := xor_one_div_two u
      have hv0 : F (Function.update x i v) = 0 := (hpair x i hvdiv).trans hu0
      have hdiv : u / 2 < x i / 2 := by
        refine lt_of_le_of_ne (Nat.div_le_div_right hu.le) (fun heq ↦ ?_)
        rw [hpair x i heq, Function.update_eq_self] at hu0
        omega
      have hv : v < x i := by omega
      apply hmex.1 i v hv
      rw [hcut i v hv, hv0, Nat.zero_min, Nat.xor_zero, he, hp1]
      simp only [hupdate, v, Nat.xor_assoc]
  · exact hmex.2 v hv (by simpa only [min_self, hpass v hv] using he.symm)
termination_by (∑ t, x t) + p
decreasing_by
  · have hlt : ∑ t, Function.update x i u t < ∑ t, x t := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, by simpa⟩
      by_cases hj : j = i
      · subst hj; simpa using hu.le
      · simp [Function.update_of_ne hj]
    exact Nat.add_lt_add_of_lt_of_le hlt (min_le_right ..)
  · exact Nat.add_lt_add_left hv _

private theorem heightChocolateBarGrundy_eq_xor_of_sections {s : ℕ} {F : (Fin s → ℕ) → ℕ}
    (hle : ∀ x, F x ≤ 1) (hns : ∀ (x : Fin s → ℕ) i,
      HasNSProperty fun t ↦ F (Function.update x i t))
    (x : Fin s → ℕ) (p : ℕ) (hp : p ≤ F x) :
    heightChocolateBarGrundy F x p = pileXor x ^^^ p := by
  refine heightChocolateBarGrundy_eq_xor_of_pair hle (fun x i u v huv ↦ ?_) x p hp
  simpa only [pow_one, Nat.sub_self, pow_zero, Nat.div_one] using
    (hns x i).2 u v 1 (by decide) (by simpa only [pow_one] using huv)


private theorem heightChocolateBarGrundy_eq_xor_of_ns {s : ℕ} {F : (Fin s → ℕ) → ℕ}
    (hns : ∀ (x : Fin s → ℕ) i, HasNSProperty fun u ↦ F (Function.update x i u))
    (x : Fin s → ℕ) (y : ℕ) (hy : y ≤ F x) :
    heightChocolateBarGrundy F x y = pileXor x ^^^ y := by
  have hcoord (i : Fin s) (u : ℕ) (hu : u < x i) :
      heightChocolateBarGrundy F (Function.update x i u) (min (F (Function.update x i u)) y) =
        pileXor (Function.update x i u) ^^^ min (F (Function.update x i u)) y :=
    heightChocolateBarGrundy_eq_xor_of_ns hns _ _ (min_le_left ..)
  have hheight (v : ℕ) (hv : v < y) : heightChocolateBarGrundy F x v = pileXor x ^^^ v :=
    heightChocolateBarGrundy_eq_xor_of_ns hns x v (hv.le.trans hy)
  have hupdate (i : Fin s) (u : ℕ) :
      pileXor (Function.update x i u) = pileXor x ^^^ x i ^^^ u := by
    simpa only [Nat.xor_xor_cancel_left, ← Nat.xor_assoc] using foldl_xor_update x i (x i ^^^ u)
  have himage (i : Fin s) :
      {c | ∃ u < x i, c = y ^^^ u} =
      {c | ∃ u < x i, c = min (F (Function.update x i u)) y ^^^ u} :=
    (hns x i).image_xor_eq (by simpa only [Function.update_eq_self] using hy)
  rw [heightChocolateBarGrundy_eq]
  let missing : Set ℕ := {a | (∀ i u, u < x i →
    heightChocolateBarGrundy F (Function.update x i u) (min (F (Function.update x i u)) y) ≠ a) ∧
      ∀ v, v < y → heightChocolateBarGrundy F x v ≠ a}
  change sInf missing = _
  have hmissing : pileXor x ^^^ y ∈ missing := by
    refine ⟨?_, fun v hv h ↦ hv.ne (by simpa only [hheight v hv, Nat.xor_right_inj] using h)⟩
    intro i u hu he
    rw [hcoord i u hu, hupdate, Nat.xor_assoc (pileXor x ^^^ x i) u,
      Nat.xor_assoc (pileXor x) (x i), Nat.xor_right_inj] at he
    have hc : y ^^^ x i ∈ {c | ∃ v < x i, c = min (F (Function.update x i v)) y ^^^ v} := by
      refine ⟨u, hu, ?_⟩
      calc
        y ^^^ x i = x i ^^^ y := Nat.xor_comm ..
        _ = x i ^^^ (x i ^^^ (u ^^^ min (F (Function.update x i u)) y)) :=
          congrArg (fun m : ℕ ↦ x i ^^^ m) he.symm
        _ = _ := by rw [Nat.xor_xor_cancel_left, Nat.xor_comm u]
    rw [← himage i] at hc
    obtain ⟨v, hv, hh⟩ := hc
    exact hv.ne (Nat.xor_right_inj.mp hh).symm
  refine le_antisymm (Nat.sInf_le hmissing) ?_
  by_contra! hlt
  have hmex := Nat.sInf_mem (s := missing) ⟨_, hmissing⟩
  rcases exists_of_lt_foldl_xor (f := fun i _ ↦ x i) (fun i ↦ hasNSProperty_const (x i))
      (fun _ ↦ le_rfl) hlt with ⟨i, u, hu, he⟩ | ⟨v, hv, he⟩
  · have hc : y ^^^ u ∈ {c | ∃ v < x i, c = min (F (Function.update x i v)) y ^^^ v} :=
      himage i ▸ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hh⟩ := hc
    apply hmex.1 i v hv
    rw [hcoord i v hv, he, hupdate i v, hupdate i u]
    have hmove : v ^^^ min (F (Function.update x i v)) y = u ^^^ y := calc
      _ = min (F (Function.update x i v)) y ^^^ v := Nat.xor_comm ..
      _ = y ^^^ u := hh.symm
      _ = u ^^^ y := Nat.xor_comm ..
    simpa only [Nat.xor_assoc] using congrArg (fun a : ℕ ↦ (pileXor x ^^^ x i) ^^^ a) hmove
  · exact hmex.2 v hv (by simpa only [min_self, hheight v hv] using he.symm)
termination_by (∑ t, x t) + y
decreasing_by
  · have hlt : ∑ t, Function.update x i u t < ∑ t, x t := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, by simpa⟩
      by_cases hj : j = i
      · subst hj; simpa using hu.le
      · simp [Function.update_of_ne hj]
    exact Nat.add_lt_add_of_lt_of_le hlt (min_le_right ..)
  · exact Nat.add_lt_add_left hv _

private theorem heightChocolateBarGrundy_ne_cut {s : ℕ} (F : (Fin s → ℕ) → ℕ)
    (x : Fin s → ℕ) (p : ℕ) (i : Fin s) {u : ℕ} (hu : u < x i) :
    heightChocolateBarGrundy F (Function.update x i u) (min (F (Function.update x i u)) p) ≠
      heightChocolateBarGrundy F x p := by
  classical
  let moves := (Finset.univ.biUnion fun j : Fin s ↦ (Finset.range (x j)).image fun v ↦
    heightChocolateBarGrundy F (Function.update x j v) (min (F (Function.update x j v)) p)) ∪
    (Finset.range p).image (heightChocolateBarGrundy F x)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset moves
  have hgaps : {n | (∀ j v, v < x j → heightChocolateBarGrundy F (Function.update x j v)
      (min (F (Function.update x j v)) p) ≠ n) ∧
      ∀ v, v < p → heightChocolateBarGrundy F x v ≠ n}.Nonempty := by
    refine ⟨c, ?_, ?_⟩
    · intro j v hv heq
      exact hc (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, heq⟩⟩))
    · intro v hv heq
      exact hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, heq⟩))
  intro hsame
  conv_rhs at hsame => rw [heightChocolateBarGrundy_eq]
  exact (Nat.sInf_mem hgaps).1 i u hu hsame

-- A capped section inherits injectivity from the fact that a coordinate cut
-- cannot leave the Grundy value unchanged.
private theorem hasNSProperty_of_heightChocolateBarGrundy_eq_xor {s : ℕ}
    {F : (Fin s → ℕ) → ℕ} (hF : Monotone F)
    (hxor : ∀ x y, y ≤ F x → heightChocolateBarGrundy F x y = pileXor x ^^^ y)
    (x : Fin s → ℕ) (i : Fin s) : HasNSProperty fun u ↦ F (Function.update x i u) := by
  let f (u : ℕ) := F (Function.update x i u)
  have hf : Monotone f := by
    intro a b hab
    apply hF
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hab
    · simp only [Function.update_of_ne hj, le_refl]
  have hfold (u : ℕ) :
      pileXor (Function.update x i u) = (pileXor x ^^^ x i) ^^^ u := by
    simpa only [Nat.xor_xor_cancel_left, ← Nat.xor_assoc] using foldl_xor_update x i (x i ^^^ u)
  apply hasNSProperty_of_cut_xor_image hf
  intro y z hy
  let move (u : ℕ) : ℕ := min y (f u) ^^^ u
  have hne {a b : ℕ} (hab : a < b) : move a ≠ move b := by
    let xb := Function.update x i b
    let xa := Function.update x i a
    have hcut : Function.update xb i a = xa := by simp only [xb, xa, Function.update_idem]
    have hmin : min (F xa) (min y (f b)) = min y (f a) := by
      change min (f a) (min y (f b)) = _
      rw [min_comm y (f b), ← min_assoc, min_eq_left (hf hab.le), min_comm]
    have hG := heightChocolateBarGrundy_ne_cut F xb (min y (f b)) i (u := a)
      (by simpa only [xb, Function.update_self] using hab)
    rw [hcut, hmin, hxor xa _ (min_le_right ..), hxor xb _ (min_le_right ..)] at hG
    intro he
    apply hG
    change pileXor (Function.update x i a) ^^^ min y (f a) =
      pileXor (Function.update x i b) ^^^ min y (f b)
    rw [hfold, hfold, Nat.xor_assoc (pileXor x ^^^ x i) a,
      Nat.xor_assoc (pileXor x ^^^ x i) b, Nat.xor_comm a, Nat.xor_comm b]
    exact congrArg (fun u : ℕ ↦ (pileXor x ^^^ x i) ^^^ u) he
  have hinj : Function.Injective move := by
    intro a b he
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (hne hab he).elim
    · exact hab
    · exact (hne hba he.symm).elim
  have hfixed (u : ℕ) (hu : z ≤ u) : move u = y ^^^ u := by
    simp only [move, min_eq_left (hy.trans (hf hu))]
  let perm (u : Fin z) : Fin z := ⟨y ^^^ move u, by
    by_contra! h
    have he : move (y ^^^ move u) = move u := by
      rw [hfixed _ h, Nat.xor_xor_cancel_left]
    exact u.isLt.not_ge ((hinj he) ▸ h)⟩
  have hperm : Function.Injective perm := by
    intro a b hab
    exact Fin.ext (hinj (Nat.xor_right_injective (congrArg Fin.val hab)))
  ext m
  change (∃ u < z, move u = m) ↔ ∃ u < z, y ^^^ u = m
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨perm ⟨u, hu⟩, (perm ⟨u, hu⟩).isLt, by simp only [perm, Nat.xor_xor_cancel_left]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := Finite.surjective_of_injective hperm (⟨u, hu⟩ : Fin z)
    have he : y ^^^ move v = u := congrArg Fin.val hv
    exact ⟨v, v.isLt, by rw [← he, Nat.xor_xor_cancel_left]⟩

/-- **NS property of sections and the three-dimensional chocolate bar.** Let
$F : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ be monotone for the componentwise order. Then
the sections $x \mapsto F(n, x)$ and $w \mapsto F(w, n)$ have the NS property for every
$n \in \mathbb{N}$ if and only if, for all natural numbers $w$, $x$, $y$ with $y \le F(w, x)$,
the Grundy number of the chocolate bar $\mathrm{CB}(F, w, x, y)$, whose column at $(u, v)$
(with $u \le w$, $v \le x$) has height $\min(F(u, v), y) + 1$, equals the nim-sum
$w \oplus x \oplus y$ (bitwise exclusive or).

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Theorem 3 (`integers-2025-G3-thm-3`). -/
public theorem sections_hasNSProperty_iff_heightChocolateBarGrundy_eq_xor
    {F : ℕ → ℕ → ℕ} (hF : Monotone fun p : ℕ × ℕ ↦ F p.1 p.2) :
    ((∀ n, HasNSProperty (F n)) ∧ ∀ n, HasNSProperty fun w ↦ F w n) ↔
      ∀ w x y, y ≤ F w x →
        heightChocolateBarGrundy (fun v ↦ F (v 0) (v 1)) ![w, x] y = w ^^^ x ^^^ y := by
  let f (v : Fin 2 → ℕ) := F (v 0) (v 1)
  have hf : Monotone f := by
    intro a b h
    exact hF (show (a 0, a 1) ≤ (b 0, b 1) from ⟨h 0, h 1⟩)
  have row (v : Fin 2 → ℕ) : (fun u ↦ f (Function.update v 1 u)) = F (v 0) := by
    funext u
    simp only [f, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have col (v : Fin 2 → ℕ) : (fun u ↦ f (Function.update v 0 u)) = fun u ↦ F u (v 1) := by
    funext u
    simp only [f, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have fold (v : Fin 2 → ℕ) : pileXor v = v 0 ^^^ v 1 := by
    simp [List.ofFn_succ]
  constructor
  · rintro ⟨hr, hc⟩ w x y hy
    have hns (v : Fin 2 → ℕ) : ∀ i, HasNSProperty fun u ↦ f (Function.update v i u) :=
      Fin.forall_fin_two.mpr ⟨by rw [col]; exact hc (v 1), by rw [row]; exact hr (v 0)⟩
    exact (heightChocolateBarGrundy_eq_xor_of_ns hns ![w, x] y hy).trans
      (by rw [fold]; rfl)
  · intro h
    have hxor (v : Fin 2 → ℕ) (y : ℕ) (hy : y ≤ f v) :
        heightChocolateBarGrundy f v y = pileXor v ^^^ y := by
      have hv : ![v 0, v 1] = v := by
        funext j
        revert j
        rw [Fin.forall_fin_two]
        exact ⟨rfl, rfl⟩
      rw [fold]
      exact hv ▸ h (v 0) (v 1) y hy
    exact ⟨fun n ↦ by
      have hn := hasNSProperty_of_heightChocolateBarGrundy_eq_xor hf hxor ![n, 0] 1
      rw [row] at hn
      exact hn, fun n ↦ by
      have hn := hasNSProperty_of_heightChocolateBarGrundy_eq_xor hf hxor ![0, n] 0
      rw [col] at hn
      exact hn⟩


/-- **Height-one chocolate bars with nim-sum Grundy numbers.** Let $s \in \mathbb{N}$ and let
$F : \mathbb{N}^s \to \mathbb{N}$ be monotone for the coordinatewise order, with $F(x) \le 1$ for
all $x$. For $x \in \mathbb{N}^s$, $i < s$ and $t \in \mathbb{N}$ write $x[i \mapsto t]$ for $x$
with its $i$-th coordinate replaced by $t$, and suppose that for all $x$ and $i$ there is a $t$
with $F(x[i \mapsto t]) = 1$. Write $\oplus$ for nim-sum. Then the following are equivalent:
(a) for all $x \in \mathbb{N}^s$ and $i < s$ there is an even $m \in \mathbb{N}$ (depending on $x$
and $i$) such that $F(x[i \mapsto t]) = 1$ for $t \ge m$ and $F(x[i \mapsto t]) = 0$ for $t < m$;
(b) for all $x \in \mathbb{N}^s$ and $y \in \mathbb{N}$ with $y \le F(x)$, the Grundy number of the
chocolate bar $\mathrm{CB}(F, x_0, \dots, x_{s-1}, y)$ is
$x_0 \oplus \cdots \oplus x_{s-1} \oplus y$.

The hypothesis that every section takes the value $1$ is that of Lemma 9, from which the
corollary is derived.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Corollary 1 (`integers-2025-G3-cor-1`). -/
public theorem indicator_sections_iff_heightChocolateBarGrundy_eq_xor {s : ℕ}
    {F : (Fin s → ℕ) → ℕ} (hF : Monotone F) (hle : ∀ x, F x ≤ 1)
    (hone : ∀ (x : Fin s → ℕ) i, ∃ t, F (Function.update x i t) = 1) :
    (∀ (x : Fin s → ℕ) i, ∃ m, Even m ∧
        (fun t ↦ F (Function.update x i t)) = (Set.Ici m).indicator 1) ↔
      ∀ x y, y ≤ F x → heightChocolateBarGrundy F x y = (List.ofFn x).foldl (· ^^^ ·) 0 ^^^ y := by
  have hmono (x : Fin s → ℕ) (i : Fin s) : Monotone fun t ↦ F (Function.update x i t) := by
    intro u v huv
    apply hF
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using huv
    · simp only [Function.update_of_ne hj, le_refl]
  constructor
  · intro h x y hy
    exact heightChocolateBarGrundy_eq_xor_of_sections hle (fun z i ↦
      (indicator_Ici_even_iff_hasNSProperty (hmono z i) (fun t ↦ hle _) (hone z i)).mp
        (h z i)) x y hy
  · intro h x i
    let m := Nat.find (hone x i)
    have hm : F (Function.update x i m) = 1 := Nat.find_spec (hone x i)
    have hzero {t : ℕ} (ht : t < m) : F (Function.update x i t) = 0 := by
      have hne := Nat.find_min (hone x i) ht
      have hcap := hle (Function.update x i t)
      omega
    refine ⟨m, ?_, ?_⟩
    · by_contra hEven
      have hOdd := Nat.not_even_iff_odd.mp hEven
      let z := Function.update x i m
      let u := m ^^^ 1
      have hz : z i = m := Function.update_self ..
      have hu : u < z i := by
        rw [hz, show u = m ^^^ 1 from rfl, Nat.xor_one_of_odd hOdd]
        obtain ⟨k, hk⟩ := hOdd
        omega
      have hcut : F (Function.update z i u) = 0 := by
        simpa only [z, Function.update_idem] using hzero (hz ▸ hu)
      have hp : 1 ≤ F z := hm.ge
      apply heightChocolateBarGrundy_ne_cut F z 1 i hu
      rw [hcut, Nat.zero_min, h _ 0 (Nat.zero_le _), h z 1 hp, Nat.xor_zero]
      simpa only [hz] using foldl_xor_update z i 1
    · funext t
      simp only [Set.indicator, Set.mem_Ici, Pi.one_apply]
      split_ifs with ht
      · exact le_antisymm (hle _) (hm ▸ hmono x i ht)
      · exact hzero (Nat.lt_of_not_ge ht)

/-- **Nim with a restricted pass.** Let $s \in \mathbb{N}$ and $m \in \mathbb{N}^s$ with $m_i > 0$
for every $i < s$, and let $F : \mathbb{N}^s \to \mathbb{N}$ be the pass indicator of $m$:
$F(x) = 1$ if $m_j \le x_j$ for some $j$, and $F(x) = 0$ otherwise. Write $\oplus$ for nim-sum.
Then the following are equivalent: (a) for all $x \in \mathbb{N}^s$ and $p \in \mathbb{N}$ with
$p \le F(x)$, the Grundy number of the chocolate bar $\mathrm{CB}(F, x_0, \dots, x_{s-1}, p)$ is
$x_0 \oplus \cdots \oplus x_{s-1} \oplus p$; (b) $m_i$ is even for every $i < s$.

The bar is Nim on $s$ piles with a one-time pass usable only while $F(x) = 1$: removing stones
from a pile, reaching $x'$, replaces $p$ by $\min(F(x'), p)$, and the pass lowers $p$ from $1$
to $0$.

Source: Ryohei Miyadera, Hikaru Manabe and Aditi Singh, *Generalizations of
Two-Dimensional and Three-Dimensional Chocolate Bar Games*, INTEGERS 25 (2025),
Article G3, Corollary 2 (`integers-2025-G3-cor-2`). -/
public theorem nimPassGrundy_eq_xor_iff {s : ℕ} {m : Fin s → ℕ} (hm : ∀ i, 0 < m i) :
    (∀ (x : Fin s → ℕ) p, p ≤ nimPassIndicator m x →
        heightChocolateBarGrundy (nimPassIndicator m) x p =
          (List.ofFn x).foldl (· ^^^ ·) 0 ^^^ p) ↔
      ∀ i, Even (m i) := by
  constructor
  · intro h i
    by_contra hi
    have hodd := Nat.not_even_iff_odd.mp hi
    let x := Function.update (fun _ : Fin s ↦ 0) i (m i)
    let u := x i ^^^ 1
    let F := nimPassIndicator m
    have hx : x i = m i := by simp [x]
    have hu : u < x i := by
      rw [show u = x i ^^^ 1 from rfl, hx, Nat.xor_one_of_odd hodd]
      have := hm i
      omega
    have hp : 1 ≤ F x :=
      (nimPassIndicator_eq_one_iff.mpr ⟨i, hx.ge⟩).ge
    have hcut : F (Function.update x i u) = 0 := by
      apply nimPassIndicator_eq_zero_iff.mpr
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, hx] using hu
      · simpa only [x, Function.update_of_ne hj] using hm j
    have hsame : heightChocolateBarGrundy F (Function.update x i u)
        (min (F (Function.update x i u)) 1) = heightChocolateBarGrundy F x 1 := by
      rw [hcut, Nat.zero_min, h _ _ (Nat.zero_le _), h x 1 hp, Nat.xor_zero]
      exact foldl_xor_update x i 1
    exact heightChocolateBarGrundy_ne_cut F x 1 i hu hsame
  · intro heven x p hp
    exact heightChocolateBarGrundy_eq_xor_of_sections (nimPassIndicator_le_one m)
      ((nimPassIndicator_sections_hasNSProperty_iff hm).mpr heven) x p hp

end

end MetaMathlibExt
