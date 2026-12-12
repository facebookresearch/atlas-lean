/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Pell
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
namespace MetaMathlibExt
open Pell
private noncomputable def shift (x : ℝ) := (x - ⌊x⌋)⁻¹
private abbrev State := ℤ × ℤ × ℤ
private def link (d : ℕ) (s t : State) :=
  0 < s.2.1 ∧ 0 ≤ s.2.2*s.2.1-s.1 ∧ (s.2.2*s.2.1-s.1)^2 < (d:ℤ) ∧
  (d:ℤ) < ((s.2.2+1)*s.2.1-s.1)^2 ∧ t.1=s.2.2*s.2.1-s.1 ∧ s.2.1*t.2.1=(d:ℤ)-t.1^2
private instance tripleLinkDec (d : ℕ) (s t : State) : Decidable (link d s t) := by
  unfold link; infer_instance
private noncomputable def surd (d : ℕ) (s : State) : ℝ := (Real.sqrt d + s.1)/s.2.1
private lemma follow {d : ℕ} {s t : State} (h : link d s t) :
    ⌊surd d s⌋ = s.2.2 ∧ shift (surd d s) = surd d t := by
  rcases h with ⟨hq,hl,hs,hu,he,hf⟩
  have sr := Real.sq_sqrt (Nat.cast_nonneg d); have sn := Real.sqrt_nonneg (d:ℝ)
  have q : (0:ℝ)<s.2.1 := by exact_mod_cast hq
  have l : (0:ℝ)≤(s.2.2:ℝ)*s.2.1-s.1 := by exact_mod_cast hl
  have lo : (s.2.2:ℝ)*s.2.1-s.1 < Real.sqrt d := by
    apply lt_of_not_ge; intro hn; have h' := sq_le_sq' (by linarith) hn
    have hh : ((s.2.2:ℝ)*s.2.1-s.1)^2 < d := by exact_mod_cast hs
    linarith
  have up : Real.sqrt d < ((s.2.2:ℝ)+1)*s.2.1-s.1 := by
    by_contra! hh; have nn : 0 ≤ ((s.2.2:ℝ)+1)*s.2.1-s.1 := by nlinarith
    have h' := sq_le_sq' (by linarith : -Real.sqrt d ≤ ((s.2.2:ℝ)+1)*s.2.1-s.1) hh
    have cu : (d:ℝ)<(((s.2.2:ℝ)+1)*s.2.1-s.1)^2 := by exact_mod_cast hu
    linarith
  have fl : ⌊surd d s⌋=s.2.2 := Int.floor_eq_iff.mpr ⟨(le_div_iff₀ q).mpr (by linarith),
    (div_lt_iff₀ q).mpr (by linarith)⟩
  refine ⟨fl,?_⟩; rw [shift,fl,surd,surd]
  have ht : (t.1:ℝ)=(s.2.2:ℝ)*s.2.1-s.1 := by exact_mod_cast he
  have htq : (s.2.1:ℝ)*t.2.1=(d:ℝ)-(t.1:ℝ)^2 := by exact_mod_cast hf
  have tq : (0:ℝ)<t.2.1 := by
    have sq : (t.1:ℝ)^2 < d := by rw [ht]; exact_mod_cast hs
    by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos q.le hn]
  have hz : (Real.sqrt d + s.1)/s.2.1 - s.2.2 ≠ 0 := by
    apply ne_of_gt; rw [sub_pos,lt_div_iff₀ q]; linarith
  have nz : Real.sqrt d + s.1 - (s.2.1:ℝ)*s.2.2 ≠ 0 := by nlinarith
  field_simp [q.ne',tq.ne',hz,nz]; rw [ht] at *; nlinarith [sr,htq]
private lemma periodicDigits {d L : ℕ} (hL : 0 < L) (a : ℤ) (S : ℕ → State)
    (h₀ : link d (0, 1, a) (S 0))
    (h : ∀ j : Fin L,link d (S j) (S ((j.val+1)%L)))
    (last : ∀ j : Fin L,(S j).2.2=2*a ↔ j.val+1=L) :
    let digit (n : ℕ) := ⌊(shift^[n+1]) (Real.sqrt d)⌋
    (∀ n, digit n=(S (n%L)).2.2) ∧ ∀ k, Function.Periodic digit k ↔ L∣k := by
  let X := Real.sqrt (d:ℝ)
  have orb (n : ℕ) : (shift^[n+1]) X = surd d (S (n%L)) := by
    induction n with
    | zero => simpa [X,surd] using (follow h₀).2
    | succ n ih => rw [Function.iterate_succ_apply',ih,(follow (h ⟨n%L,Nat.mod_lt _ hL⟩)).2]; simp
  have val (n : ℕ) : ⌊(shift^[n+1]) X⌋=(S (n%L)).2.2 := by
    rw [orb]; exact (follow (h ⟨n%L,Nat.mod_lt _ hL⟩)).1
  refine ⟨val,fun k => ⟨fun per => ?_,fun hk n => ?_⟩⟩
  · have atLast (n : ℕ) : ⌊(shift^[n+1]) X⌋=2*a ↔ n%L+1=L := by
      rw [val]; exact last ⟨n%L,Nat.mod_lt _ hL⟩
    have end' : (L-1)%L+1=L := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    have t := (atLast (L-1+k)).mp ((per (L-1)).trans ((atLast _).mpr end'))
    have u : (L-1+k+1)%L=0 := by
      calc _ = (((L-1+k)%L)+1)%L := (Nat.mod_add_mod ..).symm
           _ = L%L := by rw [t]
           _ = 0 := Nat.mod_self _
    rw [show L-1+k+1=L+k by omega,Nat.add_mod_left] at u; exact Nat.dvd_of_mod_eq_zero u
  · change ⌊(shift^[n+k+1]) X⌋=⌊(shift^[n+1]) X⌋
    rw [val,val,Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,add_zero,Nat.mod_mod]
private def divs : List ℕ → List ℕ
  | [] => [1]
  | p::ps => divs ps ++ (divs ps).map (p*·)
private lemma memDivs (ps : List ℕ) (hp : ∀ q ∈ ps, Nat.Prime q) {b : ℕ} (hb : b ∣
    ps.prod) : b ∈ divs ps := by
  induction ps generalizing b with
  | nil => simp [divs,Nat.dvd_one.mp hb]
  | cons p ps ih =>
    have prime := hp p (List.mem_cons_self ..)
    have rest (q : ℕ) (hq : q∈ps) := hp q (List.mem_cons_of_mem _ hq)
    have dv : b ∣ p*ps.prod := hb
    by_cases h : p∣b
    · obtain ⟨z,rfl⟩ := h; exact List.mem_append_right _ (List.mem_map.mpr
        ⟨z,ih rest ((Nat.mul_dvd_mul_iff_left prime.pos).mp dv),rfl⟩)
    · exact List.mem_append_left _ (ih rest ((prime.coprime_iff_not_dvd.mpr
        h).symm.dvd_of_dvd_mul_left dv))
private lemma yDvd {d : ℤ} (u : Solution₁ d) (n : ℕ) : u.y ∣ (u^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Solution₁.y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
private lemma fundamental {d a b : ℕ} (h : (a : ℤ) ^ 2 - (d : ℤ) * (b : ℤ) ^ 2 = 1) (ha :
    1 < a) (hb : 0 < b)
    (ps : List ℕ) (prod : ps.prod = b) (prime : ∀ q ∈ ps, q.Prime)
    (cert : ∀ j ∈ divs ps, Nat.sqrt (1 + d * j ^ 2) ^ 2 = 1 + d * j ^ 2 → j = b) :
    IsFundamental (Solution₁.mk a b h) := by
  let e := Solution₁.mk a b h
  have ea : 1<e.x := by change 1 < (a:ℤ); exact_mod_cast ha
  have eb : 0<e.y := by change 0 < (b:ℤ); exact_mod_cast hb
  obtain ⟨u,fu⟩ := IsFundamental.exists_of_not_isSquare (Solution₁.d_pos_of_one_lt_x ea)
    (Solution₁.d_nonsquare_of_one_lt_x ea)
  obtain ⟨n,en⟩ := fu.eq_pow_of_nonneg (by omega : 0<e.x) eb.le
  have dv : u.y∣(b:ℤ) := by change u.y ∣ e.y; rw [en]; exact yDvd u n
  have dv' : u.y.toNat∣b := by
    exact_mod_cast (show (u.y.toNat:ℤ)∣(b:ℤ) by
      simpa [Int.toNat_of_nonneg fu.2.1.le] using dv)
  have hi : u.y.toNat∈divs ps := memDivs _ prime (prod ▸ dv')
  have ux := fu.x_pos; have uy := fu.2.1
  have sq : u.x.toNat^2 = 1+d*u.y.toNat^2 := by
    exact_mod_cast (show (u.x.toNat:ℤ)^2=1+(d:ℤ)*(u.y.toNat:ℤ)^2 by
      simpa [Int.toNat_of_nonneg ux.le,Int.toNat_of_nonneg uy.le] using u.prop_x)
  have yb := cert u.y.toNat hi (by rw [←sq,Nat.sqrt_eq'])
  have ey : u.y=e.y := by change u.y=(b:ℤ); rw [← Int.toNat_of_nonneg uy.le]; exact_mod_cast yb
  have xx : u.x^2=e.x^2 := by rw [u.prop_x,e.prop_x,ey]
  have ue : u=e := Solution₁.ext ((sq_eq_sq₀ ux.le (by omega)).mp xx) ey
  change IsFundamental e; rwa [← ue]
private lemma noNegative {d : ℕ} (modd : d % 4 = 3 ∨ d % 3 = 0) (x y : ℤ) :
    x^2 - (d:ℤ)*y^2 ≠ -1 := by
  intro e
  rcases modd with h|h
  · have hd : (d:ZMod 4) = 3 := (ZMod.natCast_eq_natCast_iff ..).mpr h
    have z := congrArg (Int.castRingHom (ZMod 4)) e
    change ((x^2-(d:ℤ)*y^2 : ℤ) : ZMod 4)=((-1:ℤ):ZMod 4) at z
    push_cast at z; rw [hd] at z
    exact (by decide : ∀ a b : ZMod 4, a^2-3*b^2 ≠ -1) _ _ z
  · have hd : (d:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero h)
    have z := congrArg (Int.castRingHom (ZMod 3)) e
    change ((x^2-(d:ℤ)*y^2 : ℤ) : ZMod 3)=((-1:ℤ):ZMod 3) at z
    push_cast at z; rw [hd,zero_mul,sub_zero] at z
    exact (by decide : ∀ a : ZMod 3, a^2 ≠ -1) _ z
private lemma toUnitsAll {d : ℕ} {e : Solution₁ (d : ℤ)} (fe : IsFundamental e)
    (hn : ∀ x y : ℤ, x^2-(d:ℤ)*y^2 ≠ -1) :
    ∃ ε : (Zsqrtd (d:ℤ))ˣ, (ε : Zsqrtd (d:ℤ)) = (e : Zsqrtd (d:ℤ)) ∧
      ∀ u : (Zsqrtd (d:ℤ))ˣ, ∃ k : ℤ, u=ε^k ∨ u= -(ε^k) := by
  let φ : Solution₁ (d:ℤ) →* (Zsqrtd (d:ℤ))ˣ := Unitary.toUnits
  refine ⟨φ e,rfl,fun u => ?_⟩
  have h := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit)
  have one : (u : Zsqrtd (d:ℤ)).norm=1 := h.resolve_right (by
    simpa [Zsqrtd.norm_def, pow_two, mul_assoc] using hn u.val.re u.val.im)
  let v : Solution₁ (d:ℤ) := ⟨u,(Zsqrtd.norm_eq_one_iff_mem_unitary.mp one)⟩
  obtain ⟨k, h|h⟩ := fe.eq_zpow_or_neg_zpow v
  · refine ⟨k,Or.inl ?_⟩; apply Units.ext
    have eq : φ v=(φ e)^k := by rw [h,map_zpow]
    calc u.val = (φ v).val := rfl
         _ = _ := congrArg Units.val eq
  · refine ⟨k,Or.inr ?_⟩; apply Units.ext
    change (v : Zsqrtd (d:ℤ)) = -(((φ e)^k).val)
    rw [h,← map_zpow]; rfl
private def states19 : Array State := #[
  (4, 3, 2), (2, 5, 1), (3, 2, 3), (3, 5, 1),
  (2, 3, 2), (4, 1, 8)]
private def s19 (j : ℕ) : State := states19[j]?.getD (0,0,0)
private lemma cf19 :
    let digit (n : ℕ) := ⌊(shift^[n+1]) (Real.sqrt 19)⌋
    (∀ n : ℕ, digit n = ([2, 1, 3, 1, 2, 8] : List ℤ)[n%6]?.getD 0) ∧
      ∀ k, Function.Periodic digit k ↔ 6∣k := by
  obtain ⟨v,p⟩ := periodicDigits (d := 19) (L := 6) (by decide) 4 s19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨fun n => (v n).trans ?_,p⟩
  exact (by decide +kernel : ∀ j : Fin 6,(s19 j).2.2=([2, 1, 3, 1, 2, 8] : List ℤ)[j.val]?.getD 0)
    ⟨n%6,Nat.mod_lt _ (by decide)⟩
private lemma fund19 : IsFundamental (Solution₁.mk 170 39 (d := 19) (by decide)) := by
  apply fundamental (a := 170) (b := 39) (d := 19) (ps := [3, 13])
    (by decide) (by decide) (by decide) (by decide)
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl <;> norm_num
  · have test : (divs [3, 13]).all (fun j => decide (Nat.sqrt (1+19*j^2)^2=1+19*j^2 →
      j=39)) = true := by
      decide +kernel
    exact fun j hj => of_decide_eq_true ((List.all_eq_true.mp test) j hj)
private def states570 : Array State := #[
  (23, 41, 1), (18, 6, 6), (18, 41, 1), (23, 1, 46)]
private def s570 (j : ℕ) : State := states570[j]?.getD (0,0,0)
private lemma cf570 :
    let digit (n : ℕ) := ⌊(shift^[n+1]) (Real.sqrt 570)⌋
    (∀ n : ℕ, digit n = ([1, 6, 1, 46] : List ℤ)[n%4]?.getD 0) ∧
      ∀ k, Function.Periodic digit k ↔ 4∣k := by
  obtain ⟨v,p⟩ := periodicDigits (d := 570) (L := 4) (by decide) 23 s570
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨fun n => (v n).trans ?_,p⟩
  exact (by decide +kernel : ∀ j : Fin 4,(s570 j).2.2=([1, 6, 1, 46] : List ℤ)[j.val]?.getD 0)
    ⟨n%4,Nat.mod_lt _ (by decide)⟩
private lemma fund570 : IsFundamental (Solution₁.mk 191 8 (d := 570) (by decide)) := by
  apply fundamental (a := 191) (b := 8) (d := 570) (ps := [2, 2, 2])
    (by decide) (by decide) (by decide) (by decide)
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> norm_num
  · have test : (divs [2, 2, 2]).all (fun j => decide (Nat.sqrt (1+570*j^2)^2=1+570*j^2 →
      j=8)) = true := by
      decide +kernel
    exact fun j hj => of_decide_eq_true ((List.all_eq_true.mp test) j hj)
private def states571 : Array State := #[
  (23, 42, 1), (19, 5, 8), (21, 26, 1), (5, 21, 1),
  (16, 15, 2), (14, 25, 1), (11, 18, 1), (7, 29, 1),
  (22, 3, 15), (23, 14, 3), (19, 15, 2), (11, 30, 1),
  (19, 7, 6), (23, 6, 7), (19, 35, 1), (16, 9, 4),
  (20, 19, 2), (18, 13, 3), (21, 10, 4), (19, 21, 2),
  (23, 2, 23), (23, 21, 2), (19, 10, 4), (21, 13, 3),
  (18, 19, 2), (20, 9, 4), (16, 35, 1), (19, 6, 7),
  (23, 7, 6), (19, 30, 1), (11, 15, 2), (19, 14, 3),
  (23, 3, 15), (22, 29, 1), (7, 18, 1), (11, 25, 1),
  (14, 15, 2), (16, 21, 1), (5, 26, 1), (21, 5, 8),
  (19, 42, 1), (23, 1, 46)]
private def s571 (j : ℕ) : State := states571[j]?.getD (0,0,0)
private lemma cf571 :
    let digit (n : ℕ) := ⌊(shift^[n+1]) (Real.sqrt 571)⌋
    (∀ n : ℕ, digit n = ([1, 8, 1, 1, 2, 1, 1, 1, 15, 3, 2, 1, 6, 7, 1, 4, 2, 3, 4, 2, 23,
        2, 4, 3, 2, 4, 1, 7, 6, 1, 2, 3, 15, 1, 1, 1, 2, 1, 1, 8, 1, 46] : List ℤ)[n%42]?.getD
        0) ∧
      ∀ k, Function.Periodic digit k ↔ 42∣k := by
  obtain ⟨v,p⟩ := periodicDigits (d := 571) (L := 42) (by decide) 23 s571
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨fun n => (v n).trans ?_,p⟩
  exact (by decide +kernel : ∀ j : Fin 42, (s571 j).2.2=([1, 8, 1, 1, 2, 1, 1, 1, 15, 3,
      2, 1, 6, 7, 1, 4, 2, 3, 4, 2, 23, 2, 4, 3, 2, 4, 1, 7, 6, 1, 2, 3, 15, 1, 1, 1, 2, 1, 1,
      8, 1, 46] : List ℤ)[j.val]?.getD 0)
    ⟨n%42,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 16384 in
-- Two prime certificates and the final square check use large numerals.
private lemma fund571 : IsFundamental (Solution₁.mk 181124355061630786130
    7579818350628982587 (d := 571) (by decide)) := by
  apply fundamental (a := 181124355061630786130) (b := 7579818350628982587) (d := 571) (ps
      := [3, 3, 62578891, 13458244873])
    (by decide) (by decide) (by decide) (by decide)
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · have test : (divs [3, 3, 62578891, 13458244873]).all (fun j => decide (Nat.sqrt
      (1+571*j^2)^2=1+571*j^2 → j=7579818350628982587)) = true := by
      decide +kernel
    exact fun j hj => of_decide_eq_true ((List.all_eq_true.mp test) j hj)
/-- **Least continued-fraction periods and fundamental units for three real quadratic fields.**
After the integer part, the square roots of 19, 570 and 571 have least periods 6, 4 and 42.
Their least positive units above one are respectively $170+39\sqrt{19}$, $191+8\sqrt{570}$
and $181124355061630786130+7579818350628982587\sqrt{571}$. All have norm one; there is
no unit of norm minus one. Every unit is a sign times an integral power of that fundamental unit.
Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 7, Problem 5(f), p. 6,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet7.pdf#page=6>. The period and unit
certificates and the signed-power descriptions are derived here. -/
public theorem three_real_quadratic_periods_and_fundamental_units :
    ∀ (d a b : ℕ) (ds : List ℤ), (d,a,b,ds) ∈ [
      (19,170,39,[2, 1, 3, 1, 2, 8]),
      (570,191,8,[1, 6, 1, 46]),
      (571, 181124355061630786130, 7579818350628982587, [1, 8, 1, 1, 2, 1, 1, 1, 15, 3, 2,
          1, 6, 7, 1, 4, 2, 3, 4, 2, 23, 2, 4, 3, 2, 4, 1, 7, 6, 1, 2, 3, 15, 1, 1, 1, 2, 1,
          1, 8, 1, 46])] →
      let digit (n : ℕ) := ⌊((fun z : ℝ => (z-⌊z⌋)⁻¹)^[n+1]) (Real.sqrt d)⌋
      (∀ n : ℕ, digit n=ds[n%ds.length]?.getD 0) ∧
      (∀ k, Function.Periodic digit k ↔ ds.length∣k) ∧
      (∀ x y : ℤ, x^2-(d:ℤ)*y^2≠-1) ∧
      (∃ e : Solution₁ (d:ℤ), IsFundamental e ∧ e.x=a ∧ e.y=b) ∧
      ∃ ε : (Zsqrtd (d:ℤ))ˣ, (ε : Zsqrtd (d:ℤ))=⟨a,b⟩ ∧
        ∀ u : (Zsqrtd (d:ℤ))ˣ, ∃ k : ℤ, u=ε^k ∨ u= -(ε^k) := by
  intro d a b ds mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · have no := noNegative (d := 19) (by decide)
    exact ⟨cf19.1,cf19.2,no,⟨_,fund19,rfl,rfl⟩,toUnitsAll fund19 no⟩
  · have no := noNegative (d := 570) (by decide)
    exact ⟨cf570.1,cf570.2,no,⟨_,fund570,rfl,rfl⟩,toUnitsAll fund570 no⟩
  · have no := noNegative (d := 571) (by decide)
    exact ⟨cf571.1,cf571.2,no,⟨_,fund571,rfl,rfl⟩,toUnitsAll fund571 no⟩
end MetaMathlibExt
