/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Two-Selmer groups of two quadratic twists
-/

namespace TwoPrimeTwists
open Finset
private abbrev K :=
  ZMod 2

private abbrev S :=
  K × K × K × K

private abbrev A :=
  S × S

private abbrev L :=
  (K × K × K) × (K × K × K)

private abbrev M :=
  (K × K) × (K × K)

private def q (t : Bool) : ℕ :=
  if t then 89 else 41

private def num (t : Bool) : ℕ :=
  17 * q t

private def val (t : Bool) (s : S) : ℤ :=
  let (a, b, c, d) := s
  (-1) ^ a.val * 2 ^ b.val * 17 ^ c.val * (q t : ℤ) ^ d.val

private def real (s : A) : Prop :=
  s.1.1 = 0

private def dyad (s : S) : K × K × K :=
  (s.2.1, s.1, 0)

private def chi (p : ℕ) (v : ℤ) : K :=
  if v ^ (p / 2) % (p : ℤ) = 1 then 0 else 1

private def odd (t side : Bool) (s : S) : K × K :=
  let (a, b, c, d) := s
  let z : ℤ := (-1) ^ a.val * 2 ^ b.val
  if side then (d, chi (q t) (z * 17 ^ c.val)) else (c, chi 17 (z * (q t : ℤ) ^ d.val))

private def localN (t side : Bool) : K :=
  if side then chi (q t) 17 else chi 17 (q t)

private def dyT : Fin 3 → L :=
  ![((0, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 1, 0)), ((0, 0, 1), (0, 0, 0))]

private def odT (z : K) : Fin 2 → M :=
  ![((1, z), (0, 0)), ((0, 0), (1, z))]

private def sp3 : Finset L :=
  univ.image
    (fun v : K × K × K =>
      let (x, y, z) := v
      x.val • dyT 0 + y.val • dyT 1 + z.val • dyT 2)

private def sp2 (z : K) : Finset M :=
  univ.image
    (fun v : K × K =>
      let (x, y) := v
      x.val • odT z 0 + y.val • odT z 1)

private def predicate (t : Bool) (s : A) : Bool :=
  decide
    (s.1.1 = 0 ∧ s.2.2.1 = 0 ∧ (t = true ∨ s.1.2.2.1 = s.1.2.2.2 ∧ s.2.2.2.1 = s.2.2.2.2))

private lemma cert :
    sp3.card = 8 ∧
      (∀ z : K, (sp2 z).card = 4) ∧
        ∀ t : Bool,
          ∀ s : A,
            (real s ∧
                (dyad s.1, dyad s.2) ∈ sp3 ∧
                  (odd t false s.1, odd t false s.2) ∈ sp2 (localN t false) ∧
                    (odd t true s.1, odd t true s.2) ∈ sp2 (localN t true)) ↔
              predicate t s = true := by
  unfold real; refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro t s
    have tab :
      ∀ s ∈ (univ : Finset A),
        (s.1.1 = 0 ∧
            (dyad s.1, dyad s.2) ∈ sp3 ∧
              (odd t false s.1, odd t false s.2) ∈ sp2 (localN t false) ∧
                (odd t true s.1, odd t true s.2) ∈ sp2 (localN t true)) ↔
          predicate t s = true :=
      by cases t <;> decide +kernel
    exact tab s (mem_univ s)

private lemma squeeze {G : Type*} [AddCommGroup G] [Finite G] (U : AddSubgroup G)
    (W : Finset G) (subset : ∀ w ∈ W, w ∈ U) (c : Nat.card U = W.card) (v : G) :
    v ∈ U ↔ v ∈ W := by
  classical
  let instLocalSquareSpace : Fintype G := Fintype.ofFinite _
  let T : Finset G := univ.filter fun x => x ∈ U
  have card : T.card = W.card := by
    rw [← c, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  have z : W = T :=
    Finset.eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ _, subset x hx⟩)
      card.le
  rw [z]; simp [T]

private lemma force3 (U : AddSubgroup L) (c : Nat.card U = 8) (inU : ∀ i, dyT i ∈ U)
    (v : L) : v ∈ U ↔ v ∈ sp3 := by
  apply squeeze U sp3 _ (c.trans cert.1.symm)
  intro x h; obtain ⟨⟨i, j, k⟩, _, rfl⟩ := mem_image.mp h
  exact
    U.add_mem (U.add_mem (U.nsmul_mem (inU 0) _) (U.nsmul_mem (inU 1) _))
      (U.nsmul_mem (inU 2) _)

private lemma force2 (z : K) (U : AddSubgroup M) (c : Nat.card U = 4)
    (inU : ∀ i, odT z i ∈ U) (v : M) : v ∈ U ↔ v ∈ sp2 z := by
  apply squeeze U (sp2 z) _ (c.trans (cert.2.1 z).symm); intro x h
  obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp h
  exact U.add_mem (U.nsmul_mem (inU 0) _) (U.nsmul_mem (inU 1) _)

private def tors : Fin 2 → A :=
  ![((0, 0, 1, 1), (1, 0, 0, 0)), ((0, 1, 0, 0), (1, 0, 1, 1))]

private lemma torsD : ∀ i : Fin 2, (dyad (tors i).1, dyad (tors i).2) = dyT i.castSucc :=
  by decide +kernel

private lemma torsO :
    ∀ t p : Bool,
      ∀ i : Fin 2, (odd t p (tors i).1, odd t p (tors i).2) = odT (localN t p) i :=
  by decide +kernel

private lemma profile (t : Bool) (Y : AddSubgroup A) (U : AddSubgroup L)
    (V : Bool → AddSubgroup M) (c : Nat.card U = 8) (d : ∀ b, Nat.card (V b) = 4)
    (torsion2 : ∀ i, (dyad (tors i).1, dyad (tors i).2) ∈ U) (point : dyT 2 ∈ U)
    (torsionOdd : ∀ b i, (odd t b (tors i).1, odd t b (tors i).2) ∈ V b)
    (comparison :
      ∀ s : A,
        s ∈ Y ↔
          real s ∧
            (dyad s.1, dyad s.2) ∈ U ∧
              (odd t false s.1, odd t false s.2) ∈ V false ∧
                (odd t true s.1, odd t true s.2) ∈ V true) :
    ∀ s : A, s ∈ Y ↔ predicate t s = true := by
  have du : ∀ i : Fin 3, dyT i ∈ U := by
    intro i; fin_cases i
    · exact torsion2 0
    · exact torsion2 1
    · exact point
  have ov (b : Bool) (i : Fin 2) : odT (localN t b) i ∈ V b := by
    rw [← torsO t b i]
    exact torsionOdd ..
  intro s
  rw [comparison, force3 U c du, force2 _ _ (d false) (ov false),
    force2 _ _ (d true) (ov true)]
  exact cert.2.2 t s

private lemma numSq (z : ℤ) (h : ∃ a : ℤ, z = 1 + 8 * a) : ∃ w : ℤ_[2], w ^ 2 = z := by
  obtain ⟨a, rfl⟩ := h
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (1 + 8 * a)
  have p : Polynomial.aeval (1 : ℤ_[2]) F = -(2 ^ 3 * (a : ℤ_[2])) := by
    norm_num [F, map_ofNat]
  have d : Polynomial.aeval (1 : ℤ_[2]) F.derivative = 2 := by
    norm_num [F, Polynomial.derivative_pow, map_ofNat]
  have n : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p
  obtain ⟨w, e, _, _⟩ :=
    hensels_lemma (F := F) (a := (1 : ℤ_[2]))
      (by
        rw [p, d, norm_neg, norm_mul, norm_pow, n]
        have b := PadicInt.norm_le_one (a : ℤ_[2]); norm_num; linarith)
  exact
    ⟨w, sub_eq_zero.mp (by simpa [F, map_ofNat, Algebra.algebraMap_eq_smul_one] using e)⟩

private lemma point2 (t : Bool) :
    ∃ w : ℚ_[2],
      w ^ 2 = -15 * num t ∧
        let n : ℚ_[2] := num t
        (n * w / 8) ^ 2 = (n / 4) ^ 3 - n ^ 2 * (n / 4) := by
  have h : ∃ a : ℤ, (-15 * (num t : ℤ)) = 1 + 8 * a := by
    cases t
    · exact ⟨-1307, by decide⟩
    · exact ⟨-2837, by decide⟩
  obtain ⟨r, e⟩ := numSq _ h
  have eq : (r : ℚ_[2]) ^ 2 = -15 * num t := by
    have v := congrArg (fun s : ℤ_[2] => (s : ℚ_[2])) e; norm_cast at v ⊢
  refine ⟨r, eq, ?_⟩; dsimp; rw [div_pow, mul_pow, eq]; ring

private def ts : Finset A :=
  {0, tors 0, tors 1, tors 0 + tors 1}

private def Tors : AddSubgroup A
    where
  carrier := {v | v ∈ ts}
  zero_mem' := by decide +kernel
  add_mem' := by
    have e : ∀ x ∈ ts, ∀ y ∈ ts, x + y ∈ ts := by decide +kernel
    intro x y hx hy; exact e x hx y hy
  neg_mem' := by
    have e : ∀ x ∈ ts, -x ∈ ts := by decide +kernel
    intro x hx; exact e x hx

private lemma nt : Nat.card Tors = 4 := by
  change Nat.card (↥ts) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel

private lemma order (t : Bool) (Y : AddSubgroup A)
    (h : ∀ s, s ∈ Y ↔ predicate t s = true) :
    Nat.card Y = (if t then 64 else 16) ∧ Tors.relIndex Y = (if t then 16 else 4) := by
  classical
  have card :
    Nat.card Y = ((univ : Finset A).filter (fun x => predicate t x = true)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; apply filter_congr
    intro x _; exact h x
  have v :
    ((univ : Finset A).filter (fun x => predicate t x = true)).card =
      (if t then 64 else 16) :=
    by cases t <;> decide +kernel
  have sub : Tors ≤ Y := by
    intro x hx; apply (h x).mpr
    have e : ∀ t : Bool, ∀ x ∈ ts, predicate t x = true := by decide +kernel
    exact e t x hx
  have r := Tors.relIndex_mul_card Y; rw [inf_eq_left.mpr sub, nt, card, v] at r
  exact ⟨card.trans v, by cases t <;> simp_all <;> omega⟩

/-- **Two-Selmer groups for two products of seventeen.**
For $E_n:y^2=x^3-n^2x$, use ordered Kummer coordinates $(x+n,x)$ modulo
squares. Use the full rational two-torsion descent comparison: the Selmer
group is the preimage of the local Kummer images. At good odd primes the
local image consists of unramified square classes. At bad odd primes the
local quotient by doubling has four elements, and at two it has eight.
Use the usual local square tests by valuation and odd-unit residue. The
real image requires positive first sign and allows either second sign.

Write $n=17q$, where $q=41$ or $89$. The global candidates have factors
$-1,2,17,q$. The torsion points with $x=0,-n$ give $(n,-1),(2,-n)$.
At either odd divisor of $n$, both $-1$ and $2$ are squares, so these
two images generate $\langle n\rangle^2$ there. At two, $n=1\pmod8$.
The point with $x=n/4$, $y=n\sqrt{-15n}/8$ gives $(5,1)$ locally since
$-15n=1\pmod8$. The local image is consequently
$\langle2,5\rangle\times\langle-1\rangle$. The symbols of $17$ and $q$
at one another are both negative for $q=41$ and both positive for $q=89$.

Thus for $n=697$ the Selmer group is
$\langle2,697\rangle\times\langle-1,697\rangle$, of order $16$.
For $n=1513$ it is $\langle2,17,89\rangle\times\langle-1,17,89\rangle$,
of order $64$. Modulo rational two-torsion the orders are $4$ and $16$.
This computes Selmer groups, not Mordell–Weil ranks.

Source: B. Poonen, [Selmer group heuristics and sieves](https://swc-math.github.io/aws/2014/2014PoonenNotes.pdf#page=12),
§§13–16, pp. 11–15, including Remark 15.2. The local-image definition and
the family of twists come from the notes. The two examples are derived here. -/
public theorem two_selmer_groups_for_the_twists_by_697_and_1513 (t : Bool) :
    let q : ℕ := if t then 89 else 41
    let n := 17 * q
    let K := ZMod 2
    let S := K × K × K × K
    let A := S × S
    let L := (K × K × K) × (K × K × K)
    let M := (K × K) × (K × K)
    let dy (s : S) : K × K × K := (s.2.1, s.1, 0)
    let ch (p : ℕ) (v : ℤ) : K := if v ^ (p / 2) % (p : ℤ) = 1 then 0 else 1
    let loc (b : Bool) (s : S) : K × K :=
      let (e, f, g, h) := s
      let z : ℤ := (-1) ^ e.val * 2 ^ f.val
      if b then (h, ch q (z * 17 ^ g.val)) else (g, ch 17 (z * (q : ℤ) ^ h.val))
    let T : Fin 2 → A := ![((0, 0, 1, 1), (1, 0, 0, 0)), ((0, 1, 0, 0), (1, 0, 1, 1))]
    (∃ w : ℚ_[2],
        w ^ 2 = -15 * n ∧
          let m : ℚ_[2] := n
          (m * w / 8) ^ 2 = (m / 4) ^ 3 - m ^ 2 * (m / 4)) ∧
      ∀ (Y : AddSubgroup A) (U : AddSubgroup L) (V : Bool → AddSubgroup M)
        (H : AddSubgroup A),
        (∀ s : A, s ∈ H ↔ s ∈ ({0, T 0, T 1, T 0 + T 1} : Finset A)) →
          Nat.card U = 8 →
            (∀ b, Nat.card (V b) = 4) →
              (∀ i, (dy (T i).1, dy (T i).2) ∈ U) →
                (((0, 0, 1), (0, 0, 0)) : L) ∈ U →
                  (∀ b i, (loc b (T i).1, loc b (T i).2) ∈ V b) →
                    (∀ s : A,
                        s ∈ Y ↔
                          s.1.1 = 0 ∧
                            (dy s.1, dy s.2) ∈ U ∧
                              (loc false s.1, loc false s.2) ∈ V false ∧
                                (loc true s.1, loc true s.2) ∈ V true) →
                      (∀ s : A,
                          s ∈ Y ↔
                            s.1.1 = 0 ∧
                              s.2.2.1 = 0 ∧
                                (t = true ∨
                                  s.1.2.2.1 = s.1.2.2.2 ∧ s.2.2.2.1 = s.2.2.2.2)) ∧
                        Nat.card Y = (if t then 64 else 16) ∧
                          H.relIndex Y = (if t then 16 else 4) := by
  intro q n K S A L M dy ch loc T; refine ⟨point2 t, ?_⟩
  intro Y U V H he c d dT pt oT cmp
  have h := profile t Y U V c d dT pt oT cmp; have eh : H = Tors := AddSubgroup.ext he
  rw [eh]
  exact ⟨fun s => by simpa only [predicate, decide_eq_true_eq] using h s, order t Y h⟩


end TwoPrimeTwists
