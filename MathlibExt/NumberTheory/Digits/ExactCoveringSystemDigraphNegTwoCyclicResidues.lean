/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Algebra.Order.Ring.Abs
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles

/-!
# Cyclic residues of degree-two digraphs with slope −2

For two integer offsets with odd difference, each residue class modulo the absolute
value of that difference contains a cyclic vertex. For offsets $b, b+d$ with $d>0$,
$x \mapsto 3x-b$ maps the edges to the digraph with offsets $0,3d$. A bounded
representative in that digraph is cyclic by the normalized cycle theorem, and its
walk lifts because the edges preserve the image of the map. The same map sends a closed walk
with offsets $1,a$ to a normalized closed walk. For even $a \equiv 2 \pmod 3$, the normalized
interval then gives the strict bounds on cyclic vertices in both sign cases of Theorem 12.

## References

* Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
  Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, pp. 1–31,
  Theorem 9 (p. 15), Theorem 10(ii) (p. 16), and Theorem 12 (p. 18).
  https://math.colgate.edu/~integers/aa107/aa107.pdf
* The shifted remainder and its bounds and congruence specialize the construction
  of `rep`, `rep_bounds`, and `rep_congr` in
  `MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles`
  to the normalized offset $3d$.
-/

namespace MetaMathlibExt

private def shiftedResidue (d x : ℤ) : ℤ :=
  (x + d) % (3 * d) - d

private lemma shiftedResidue_bounds {d : ℤ} (hd : 0 < d) (x : ℤ) :
    -d ≤ shiftedResidue d x ∧ shiftedResidue d x < 2 * d := by
  have h₀ := Int.emod_nonneg (x + d) (show 3 * d ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos (x + d) (show 0 < 3 * d by omega)
  dsimp [shiftedResidue]
  omega

private lemma shiftedResidue_modEq (d x : ℤ) : shiftedResidue d x ≡ x [ZMOD 3 * d] := by
  simpa [shiftedResidue] using (Int.mod_modEq (x + d) (3 * d)).sub_right d

-- An edge from an affine image lifts to an edge from its preimage.
private lemma lift_normalized_walk (b d : ℤ) {x y : ℤ}
    (h : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * d]) x y) (m : ℤ)
    (hm : x = 3 * m - b) :
    ∃ n : ℤ, y = 3 * n - b ∧ Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + d]) m n := by
  have liftEdge (p v : ℤ) (he : ecsdAdj ![-2, -2] ![0, 3 * d] (3 * p - b) v) :
      ∃ q : ℤ, v = 3 * q - b ∧ ecsdAdj ![-2, -2] ![b, b + d] p q := by
    rcases (ecsdAdj_two _ _ _ _ _ _).mp he with h₀ | h₁
    · exact ⟨-2 * p + b, by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl rfl)⟩
    · exact ⟨-2 * p + (b + d), by omega, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr rfl)⟩
  induction h with
  | single he =>
    rw [hm] at he
    obtain ⟨n, hn, he'⟩ := liftEdge m _ he
    exact ⟨n, hn, .single he'⟩
  | tail _ he ih =>
    obtain ⟨p, hp, hw⟩ := ih
    rw [hp] at he
    obtain ⟨n, hn, he'⟩ := liftEdge p _ he
    exact ⟨n, hn, hw.tail he'⟩

private lemma cyclic_residue_of_ordered_offsets (b : ℤ) (d : ℕ) (hd : Odd d) (c : ℤ) :
    ∃ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![b, b + d]) m m ∧ m ≡ c [ZMOD d] := by
  let z := shiftedResidue d (3 * c - b)
  have hpos : 0 < (d : ℤ) := by exact_mod_cast hd.pos
  have hb := shiftedResidue_bounds hpos (3 * c - b)
  have ho : Odd (3 * d) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).mul hd
  have hz : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * (d : ℤ)]) z z := by
    have hcyclic := (ecsd_neg_two_neg_two_cycles (3 * d) ho).2.1 z
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcyclic
    exact hcyclic.mpr ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
  -- The witness for congruence modulo `3 * d` also identifies the preimage of `z`.
  obtain ⟨k, hk⟩ := (shiftedResidue_modEq d (3 * c - b)).dvd
  rw [mul_assoc] at hk
  let m := c - (d : ℤ) * k
  have hm : z = 3 * m - b := by
    dsimp [z, m]
    omega
  obtain ⟨n, hn, hw⟩ := lift_normalized_walk b d hz m hm
  have hnm : n = m := by omega
  refine ⟨m, hnm ▸ hw, Int.modEq_of_dvd ⟨k, ?_⟩⟩
  dsimp [m]
  omega

/-- **Cyclic vertices in every residue class.** Let $a_1, a_2$ be integers with $a_1 - a_2$
odd. Then every residue class modulo $|a_1 - a_2|$ contains a vertex that lies on a directed
cycle of $G(-2n + a_1, -2n + a_2)$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 9
(`integers-2026-A107-thm-9`). -/
public theorem ecsd_neg_two_cyclic_residues (a₁ a₂ : ℤ) (h : Odd (a₁ - a₂)) (c : ℤ) :
    ∃ m : ℤ, Relation.TransGen (ecsdAdj ![-2, -2] ![a₁, a₂]) m m ∧ m ≡ c [ZMOD |a₁ - a₂|] := by
  let b := min a₁ a₂
  let d := (a₁ - a₂).natAbs
  have hd : (d : ℤ) = |a₁ - a₂| := Int.natCast_natAbs _
  have ho : Odd d := Int.natAbs_odd.mpr h
  obtain ⟨m, hm, hc⟩ := cyclic_residue_of_ordered_offsets b d ho c
  refine ⟨m, Relation.TransGen.mono ?_ m m hm, hd ▸ hc⟩
  intro x y he
  rw [ecsdAdj_two, hd] at he
  rw [ecsdAdj_two]
  dsimp [b] at he
  rcases le_total a₁ a₂ with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)] at he
    exact he.imp id (by intro h'; omega)
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)] at he
    exact he.symm.imp (by intro h'; omega) id

/-- **Bounds on the cyclic vertices of $G(-2n + 1, -2n + a)$ when $a \equiv 2 \pmod 3$.** Let $a$
be an even integer with $a \equiv 2 \pmod 3$, and let $m$ be an integer such that the digraph
$G(-2n + 1, -2n + a)$ on $\mathbb{Z}$, with an edge $x \to -2x + 1$ and an edge $x \to -2x + a$
for every integer $x$, has a directed walk of positive length from $m$ back to $m$. If $a \ge 2$,
then $-(a - 1)/3 < m < 2a/3$; if $a \le -2$, then $-2(|a| + 1)/3 < m < (|a| + 3)/3$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 12
(`integers-2026-A107-thm-12`). -/
public theorem ecsd_type_three_three_cyclic_bounds (a : ℤ) (ha : Even a) (ha3 : a % 3 = 2)
    (m : ℤ) (hm : Relation.TransGen (ecsdAdj ![-2, -2] ![1, a]) m m) :
    (2 ≤ a → -(a - 1) < 3 * m ∧ 3 * m < 2 * a) ∧
      (a ≤ -2 → -2 * (|a| + 1) < 3 * m ∧ 3 * m < |a| + 3) := by
  let b := min 1 a
  let d := (a - 1).natAbs
  have hd : (d : ℤ) = |a - 1| := Int.natCast_natAbs _
  have ho : Odd d := Int.natAbs_odd.mpr (ha.sub_odd odd_one)
  -- The affine map sends the smaller offset to zero and the larger one to `3 * d`.
  have mapEdge (x y : ℤ) (h : ecsdAdj ![-2, -2] ![1, a] x y) :
      ecsdAdj ![-2, -2] ![0, 3 * (d : ℤ)] (3 * x - b) (3 * y - b) := by
    rw [ecsdAdj_two] at h ⊢
    rcases le_total 1 a with hle | hle
    · rw [show b = 1 from min_eq_left hle, hd, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h.imp (by intro h; omega) (by intro h; omega)
    · rw [show b = a from min_eq_right hle, hd, abs_of_nonpos (sub_nonpos.mpr hle)]
      exact h.symm.imp (by intro h; omega) (by intro h; omega)
  have hw : Relation.TransGen (ecsdAdj ![-2, -2] ![0, 3 * (d : ℤ)]) (3 * m - b) (3 * m - b) :=
    Relation.TransGen.lift (fun x => 3 * x - b) mapEdge _ _ hm
  have hodd : Odd (3 * d) := (show Odd (3 : ℕ) from ⟨1, rfl⟩).mul ho
  have hcyclic := (ecsd_neg_two_neg_two_cycles (3 * d) hodd).2.1 (3 * m - b)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcyclic
  have hbounds := hcyclic.mp hw
  rw [hd] at hbounds
  by_cases hab : 1 ≤ a
  · have hb : b = 1 := min_eq_left hab
    rw [hb, abs_of_nonneg (sub_nonneg.mpr hab)] at hbounds
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun han => by omega⟩
  · have hb : b = a := min_eq_right (by omega)
    rw [hb, abs_of_nonpos (by omega : a - 1 ≤ 0)] at hbounds
    have han : a < 0 := by omega
    rw [abs_of_neg han]
    exact ⟨fun hap => by omega, fun _ => ⟨by omega, by omega⟩⟩

end MetaMathlibExt
