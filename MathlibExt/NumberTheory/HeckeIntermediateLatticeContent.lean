/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.Index
import MathlibExt.LinearAlgebra.SmithNormalForm
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
# Content and the multiplicity of a two-step Hecke correspondence

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §5, Corollary 5.10 and Example 5.32.
-/
open AddSubgroup Finset
namespace PeriodPair
private abbrev PlaneZ :=
  ℤ × ℤ

private abbrev inc : ℤ →+ PlaneZ :=
  AddMonoidHom.inl ..

private abbrev snd : PlaneZ →+ ℤ :=
  AddMonoidHom.snd ..

private noncomputable def tri (u v r : ℕ) : AddSubgroup PlaneZ
    where
  carrier := {z | ∃ i j : ℤ, z.1 = u * i + r * j ∧ z.2 = v * j}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨i, j, h, k⟩ ⟨i', j', h', k'⟩
    exact
      ⟨i + i', j + j', by change a.1 + b.1 = _; rw [h, h']; ring, by
        change a.2 + b.2 = _
        rw [k, k']; ring⟩
  neg_mem' := by
    rintro a ⟨i, j, h, k⟩
    exact ⟨-i, -j, by change -a.1 = _; rw [h]; ring, by change -a.2 = _; rw [k]; ring⟩

private lemma intSub (S : AddSubgroup ℤ) : S = zmultiples (S.index : ℤ) := by
  let I : Ideal ℤ := S.toIntSubmodule; let a := Submodule.IsPrincipal.generator I
  have e : zmultiples a = S := by
    rw [← Ideal.span_singleton_toAddSubgroup_eq_zmultiples]
    exact
      congrArg Submodule.toAddSubgroup (Submodule.IsPrincipal.span_singleton_generator I)
  have ix := congrArg AddSubgroup.index e; rw [Int.index_zmultiples] at ix
  rw [← ix, Int.zmultiples_natAbs, e]

private lemma horiz (u v r : ℕ) (hv : 0 < v) :
    (tri u v r).comap inc = zmultiples (u : ℤ) := by
  ext x; rw [Int.mem_zmultiples_iff]
  change (∃ i j : ℤ, x = u * i + r * j ∧ 0 = v * j) ↔ _; constructor
  · rintro ⟨i, j, h, k⟩
    have jz := (mul_eq_zero.mp k.symm).resolve_left (by exact_mod_cast hv.ne')
    exact ⟨i, by simpa [jz] using h⟩
  · rintro ⟨i, e⟩; exact ⟨i, 0, by simpa using e, by ring⟩

private lemma vert (u v r : ℕ) : (tri u v r).map snd = zmultiples (v : ℤ) := by
  ext y; rw [Int.mem_zmultiples_iff]; constructor
  · rintro ⟨⟨x, y⟩, ⟨i, j, h, k⟩, rfl⟩; exact ⟨j, k⟩
  · rintro ⟨j, rfl⟩; exact ⟨(r * j, v * j), ⟨0, j, by simp, rfl⟩, rfl⟩

private lemma idx (S : AddSubgroup PlaneZ) :
    S.index = (S.comap inc).index * (S.map snd).index := by
  have sy : Function.Surjective snd := fun y => ⟨(0, y), rfl⟩
  have incEq : inc.range = snd.ker := by
    ext ⟨x, y⟩
    change (∃ t : ℤ, (t, 0) = (x, y)) ↔ y = 0; simp [eq_comm]
  rw [index_comap, incEq, index_map, AddMonoidHom.range_eq_top.mpr sy, index_top, mul_one,
    ← relIndex_sup_left, relIndex_mul_index le_sup_left]

private lemma idxTri (u v r : ℕ) (hv : 0 < v) : (tri u v r).index = u * v := by
  rw [idx, horiz _ _ _ hv, vert, Int.index_zmultiples, Int.index_zmultiples]; simp

private lemma rep (S : AddSubgroup PlaneZ) (hn : 0 < S.index) :
    let u := (S.comap inc).index
    let v := (S.map snd).index
    ∃ r : ℕ, r < u ∧ S = tri u v r := by
  intro u v; have prod : S.index = u * v := idx S
  have hu : 0 < u := Nat.pos_of_ne_zero (fun e => by simp [e] at prod; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e] at prod; omega)
  have hi (x : ℤ) : (x, 0) ∈ S ↔ (u : ℤ) ∣ x := by
    change x ∈ S.comap inc ↔ _
    rw [intSub (S.comap inc), Int.mem_zmultiples_iff]
  have vmem : (v : ℤ) ∈ S.map snd := by rw [intSub (S.map snd)]; exact mem_zmultiples _
  obtain ⟨⟨b, c⟩, bc, eq⟩ := vmem; change c = v at eq; subst c
  let r := (b % (u : ℤ)).toNat
  have pos := Int.emod_nonneg b (by exact_mod_cast hu.ne' : (u : ℤ) ≠ 0)
  have lt := Int.emod_lt_of_pos b (by exact_mod_cast hu : 0 < (u : ℤ))
  have re : (r : ℤ) = b % u := Int.toNat_of_nonneg pos; refine ⟨r, by omega, ?_⟩
  have rv : ((r : ℤ), (v : ℤ)) ∈ S := by
    have h := S.sub_mem bc ((hi _).mpr ⟨b / u, rfl⟩)
    convert h using 1
    ext <;> dsimp <;>
      first
      | omega
      | rw [re, Int.emod_def]
  ext ⟨x, y⟩; constructor
  · intro xy; have ym : y ∈ S.map snd := ⟨(x, y), xy, rfl⟩
    rw [intSub (S.map snd), Int.mem_zmultiples_iff] at ym; obtain ⟨j, hj⟩ := ym
    change y = (v : ℤ) * j at hj; have h0 := S.sub_mem xy (S.zsmul_mem rv j)
    have e : (x, y) - j • ((r : ℤ), (v : ℤ)) = (x - r * j, 0) := by
      ext <;> dsimp <;>
        first
        |
          (solve
            | ring)
        | rw [hj]; ring
    rw [e] at h0; obtain ⟨i, t⟩ := (hi _).mp h0; exact ⟨i, j, by linear_combination t, hj⟩
  · rintro ⟨i, j, h, k⟩
    have e := S.add_mem ((hi _).mpr (dvd_mul_right (u : ℤ) i)) (S.zsmul_mem rv j)
    convert e using 1
    ext <;> dsimp at * <;>
      first
      | linear_combination h
      | linear_combination k

private lemma uniq {u v r u' v' r' : ℕ} (hv : 0 < v) (hv' : 0 < v') (hr : r < u)
    (hr' : r' < u') (e : tri u v r = tri u' v' r') : u = u' ∧ v = v' ∧ r = r' := by
  have x := congrArg (fun S : AddSubgroup PlaneZ => (S.comap inc).index) e
  have y := congrArg (fun S : AddSubgroup PlaneZ => (S.map snd).index) e
  simp only [horiz _ _ _ hv, horiz _ _ _ hv', Int.index_zmultiples,
    Int.natAbs_natCast] at x
  simp only [vert, Int.index_zmultiples, Int.natAbs_natCast] at y; obtain rfl := x
  obtain rfl := y; refine ⟨rfl, rfl, ?_⟩
  have h : ((r : ℤ), (v : ℤ)) ∈ tri u v r := ⟨0, 1, by simp, by simp⟩; rw [e] at h
  obtain ⟨i, j, h, k⟩ := h; change (v : ℤ) = v * j at k
  have one : j = 1 :=
    mul_left_cancel₀ (by exact_mod_cast hv.ne' : (v : ℤ) ≠ 0)
      (by simpa using k.symm : (v : ℤ) * j = v * 1)
  change (r : ℤ) = u * i + r' * j at h; rw [one, mul_one] at h
  have same := congrArg (fun z : ℤ => z % (u : ℤ)) h
  simp only [Int.add_emod, Int.mul_emod_right, zero_add, dvd_refl,
    Int.emod_emod_of_dvd] at same
  exact_mod_cast
    (by
      simpa only [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using
        (show r % u = r' % u by exact_mod_cast same) :
      r = r')

private noncomputable abbrev diag (c d : ℕ) :=
  tri c d 0

private lemma diag_le {c d u v r : ℕ} (hv : 0 < v) :
    diag c d ≤ tri u v r ↔ u ∣ c ∧ v ∣ d ∧ u ∣ r * (d / v) := by
  have vn : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  constructor
  · intro h; have hc := h (show ((c : ℤ), 0) ∈ diag c d from ⟨1, 0, by simp, by simp⟩)
    have hd := h (show (0, (d : ℤ)) ∈ diag c d from ⟨0, 1, by simp, by simp⟩)
    have ux : (u : ℤ) ∣ c :=
      Int.mem_zmultiples_iff.mp
        ((horiz u v r hv) ▸ (show (c : ℤ) ∈ (tri u v r).comap inc from hc))
    obtain ⟨i, j, e, f⟩ := hd; change (d : ℤ) = v * j at f
    change 0 = (u : ℤ) * i + r * j at e
    have vd : v ∣ d := by exact_mod_cast (show (v : ℤ) ∣ d from ⟨j, f⟩)
    have vq := Nat.mul_div_cancel' vd
    have jj : j = ((d / v : ℕ) : ℤ) := by
      apply mul_left_cancel₀ vn; rw [← f]
      exact_mod_cast vq.symm
    refine ⟨by exact_mod_cast ux, vd, ?_⟩; rw [jj] at e
    exact_mod_cast
      (show (u : ℤ) ∣ (r : ℤ) * ((d / v : ℕ) : ℤ) from ⟨-i, by linear_combination -e⟩)
  · rintro ⟨uc, vd, rr⟩ z ⟨i, j, h, k⟩; let C := c / u; let D := d / v
    let R := r * D / u
    have ce : (c : ℤ) = u * (C : ℤ) := by
      dsimp [C]
      exact_mod_cast (Nat.mul_div_cancel' uc).symm
    have de : (d : ℤ) = v * (D : ℤ) := by
      dsimp [D]
      exact_mod_cast (Nat.mul_div_cancel' vd).symm
    have re : (r : ℤ) * (D : ℤ) = u * (R : ℤ) := by
      dsimp [R, D]
      exact_mod_cast (Nat.mul_div_cancel' rr).symm
    refine ⟨(C : ℤ) * i - (R : ℤ) * j, (D : ℤ) * j, ?_, ?_⟩
    · rw [h, ce]; push_cast; linear_combination -j * re
    · rw [k, de]; ring

private abbrev choices (g c : ℕ) :=
  (t : ↥((g.gcd c).divisors)) × Fin t.val

private noncomputable def enumerate {a b g c n : ℕ} (ag : a * g = n) (cg : 0 < g)
    (_ap : 0 < a) (t : choices g c) :
    { S : AddSubgroup PlaneZ // S.index = n ∧ diag (a * c) (b * g) ≤ S } := by
  let d := t.1.val; have q := Nat.mem_divisors.mp t.1.property
  have dg : d ∣ g := dvd_trans q.1 (Nat.gcd_dvd_left ..)
  have dc : d ∣ c := dvd_trans q.1 (Nat.gcd_dvd_right ..); let v := g / d
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dg cg
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd cg dg) dpos
  have vd : v * d = g := Nat.div_mul_cancel dg
  have vd' : v ∣ b * g := ⟨b * d, by rw [← vd]; ring⟩
  refine
    ⟨tri (a * d) v (a * t.2.val), ?_,
      (diag_le vp).mpr ⟨Nat.mul_dvd_mul_left _ dc, vd', ?_⟩⟩
  · rw [idxTri _ _ _ vp, ← ag, ← vd]; ring
  · rw [show b * g / v = b * d by
        rw [← vd, show b * (v * d) = v * (b * d) by
    ring, Nat.mul_div_cancel_left _ vp]]
    exact ⟨t.2.val * b, by ring⟩

private lemma countDiag {a b g c n : ℕ} (ag : a * g = n) (gp : 0 < g) (ap : 0 < a)
    (_bp : 0 < b) (_cp : 0 < c) (ab : a.Coprime b) :
    Nat.card { S : AddSubgroup PlaneZ // S.index = n ∧ diag (a * c) (b * g) ≤ S } =
      ∑ t ∈ (g.gcd c).divisors, t := by
  classical
  let E := enumerate (b := b) (c := c) ag gp ap
  have vp (t : choices g c) : 0 < g / t.1.val := by
    have dt := dvd_trans (Nat.mem_divisors.mp t.1.property).1 (Nat.gcd_dvd_left g c)
    exact Nat.div_pos (Nat.le_of_dvd gp dt) (Nat.pos_of_dvd_of_pos dt gp)
  have inj : Function.Injective E := by
    rintro ⟨⟨d, hd⟩, i⟩ ⟨⟨e, he⟩, j⟩ eq
    have h :=
      uniq (vp ⟨⟨d, hd⟩, i⟩) (vp ⟨⟨e, he⟩, j⟩) (Nat.mul_lt_mul_of_pos_left i.isLt ap)
        (Nat.mul_lt_mul_of_pos_left j.isLt ap) (congrArg Subtype.val eq)
    have ed : d = e := Nat.eq_of_mul_eq_mul_left ap h.1; subst e
    have ij : i = j := Fin.ext (Nat.eq_of_mul_eq_mul_left ap h.2.2); subst j; rfl
  have sur : Function.Surjective E := by
    rintro ⟨S, index, hA⟩; obtain ⟨r, hr, form⟩ := rep S (index ▸ ag ▸ Nat.mul_pos ap gp)
    let u := (S.comap inc).index; let v := (S.map snd).index
    have uv : u * v = a * g := (idx S).symm.trans (index.trans ag.symm); have eq := uv
    have vn : 0 < v :=
      Nat.pos_of_ne_zero fun h => by
        rw [h, mul_zero] at eq
        exact (Nat.mul_pos ap gp).ne' eq.symm
    rw [form] at hA; obtain ⟨uc, vd, ur⟩ := (diag_le vn).mp hA; change u ∣ a * c at uc
    change v ∣ b * g at vd; change u ∣ r * (b * g / v) at ur
    have vg : v ∣ g := by
      have kv : v ∣ a * g := ⟨u, by rw [← uv]; ring⟩
      have both := Nat.dvd_gcd kv vd
      rwa [Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one ab, one_mul] at both
    let t := g / v; have vt : v * t = g := Nat.mul_div_cancel' vg
    have tp : 0 < t := Nat.div_pos (Nat.le_of_dvd gp vg) vn
    have eu : u = a * t := Nat.eq_of_mul_eq_mul_right vn (by rw [uv, ← vt]; ring)
    have dt : t ∣ g := ⟨v, by rw [← vt]; ring⟩
    have tc : t ∣ c := (Nat.dvd_of_mul_dvd_mul_left ap) (eu ▸ uc)
    have qv : b * g / v = b * t := by
      rw [← vt, show b * (v * t) = v * (b * t) by ring, Nat.mul_div_cancel_left _ vn]
    rw [eu, qv, show r * (b * t) = (r * b) * t by
    ring] at ur
    have ar : a ∣ r := (ab.dvd_mul_right).mp (Nat.dvd_of_mul_dvd_mul_right tp ur)
    let j := r / a; have rj : a * j = r := Nat.mul_div_cancel' ar
    have lt : j < t := (Nat.mul_lt_mul_left ap).mp (by rw [rj, ← eu]; exact hr)
    let ch : choices g c :=
      ⟨⟨t, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd dt tc, (Nat.gcd_pos_of_pos_left c gp).ne'⟩⟩,
        ⟨j, lt⟩⟩
    refine ⟨ch, Subtype.ext ?_⟩; change tri (a * t) (g / t) (a * j) = S
    rw [← eu, rj, show g / t = v by rw [← vt, Nat.mul_div_cancel _ tp]]; exact form.symm
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨inj, sur⟩), Nat.card_sigma]
  simp only [Nat.card_fin]; exact Finset.sum_attach _ id

private lemma arithmetic {a b g c : ℕ} (gp : 0 < g) (ab : a.Coprime b)
    (dvd : a * c ∣ b * g) : ((a * g).gcd (a * c)).gcd (b * c) = g.gcd c := by
  let h := g.gcd c; have hp : 0 < h := Nat.gcd_pos_of_pos_left c gp; let G := g / h
  let C := c / h; have eg : h * G = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have ec : h * C = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have rel : G.Coprime C := Nat.coprime_div_gcd_div_gcd hp
  have canc : a * C ∣ b * G := by
    apply (Nat.mul_dvd_mul_iff_left hp).mp
    rw [show h * (a * C) = a * c by rw [← ec]; ring,
      show h * (b * G) = b * g by
    rw [← eg]; ring]
    exact dvd
  have ag := ab.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_right a C) canc)
  have ac : a.Coprime C := rel.of_dvd_left ag
  have e : a.Coprime (b * C) := ab.mul_right ac; rw [Nat.gcd_mul_left]
  change (a * h).gcd (b * c) = h
  rw [← ec, show b * (h * C) = h * (b * C) by ring, mul_comm a h, Nat.gcd_mul_left,
    e.gcd_eq_one, mul_one]

private lemma planeCount {c d m n : ℕ} (cc : 0 < c) (dd : 0 < d) (_mm : 0 < m)
    (nn : 0 < n) (cd : c ∣ d) (size : c * d = m * n) :
    Nat.card { B : AddSubgroup PlaneZ // B.index = n ∧ diag c d ≤ B } =
      ∑ k ∈ ((n.gcd c).gcd m).divisors, k := by
  let g := n.gcd d; let a := n / g; let b := d / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d nn
  have ag : a * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have bg : b * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have ap : 0 < a := Nat.pos_of_ne_zero fun z => nn.ne' (by rw [← ag, z, zero_mul])
  have bp : 0 < b := Nat.pos_of_ne_zero fun z => dd.ne' (by rw [← bg, z, zero_mul])
  have ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
  have eq : c * b = m * a :=
    Nat.eq_of_mul_eq_mul_right gp (by rw [mul_assoc, bg, mul_assoc, ag, size])
  have dv : a ∣ c := ab.dvd_of_dvd_mul_right (eq ▸ dvd_mul_left ..); let C := c / a
  have ac : a * C = c := Nat.mul_div_cancel' dv
  have bc : b * C = m :=
    Nat.eq_of_mul_eq_mul_right ap
      (by rw [← eq, show b * C * a = (a * C) * b by ring, ac])
  have x :=
    countDiag (c := C) (b := b) ag gp ap bp (Nat.div_pos (Nat.le_of_dvd cc dv) ap) ab
  rw [ac, bg] at x; rw [x]
  have gh := arithmetic (a := a) (b := b) (c := C) (g := g) gp ab (ac ▸ bg ▸ cd)
  rw [ac, ag, bc] at gh; rw [gh]

private lemma diagMem {c d : ℕ} (z : PlaneZ) :
    z ∈ diag c d ↔ (c : ℤ) ∣ z.1 ∧ (d : ℤ) ∣ z.2 := by
  constructor
  · rintro ⟨i, j, x, y⟩; exact ⟨⟨i, by simpa using x⟩, ⟨j, y⟩⟩
  · rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩; exact ⟨i, j, by simpa using x, y⟩

private lemma smith (A : AddSubgroup PlaneZ) (non : A.index ≠ 0) :
    ∃ (c d : ℕ) (e : PlaneZ ≃+ PlaneZ), 0 < c ∧ 0 < d ∧ c ∣ d ∧ A.map e = diag c d := by
  classical
  let N := A.toIntSubmodule
  obtain ⟨i, j, h, bM, bN, t, v, n, chain⟩ :=
    Submodule.exists_smith_normal_form_dvd_chain N
  have ix := Module.finrank_eq_card_basis bN; have jx := Module.finrank_eq_card_basis bM
  simp only [Fintype.card_fin] at ix jx
  have rank : Module.finrank ℤ PlaneZ = 2 := by simp [PlaneZ, Module.finrank_prod]
  have ai : A.FiniteIndex := AddSubgroup.finiteIndex_iff.mpr non
  have rankN : Module.finrank ℤ N = 2 :=
    (AddSubgroup.finrank_eq_of_finiteIndex A).trans rank
  have e1 : i = 2 := ix.symm.trans rankN; have e2 : j = 2 := jx.symm.trans rank
  clear ix jx; subst i; subst j
  let e := bM.equivFun.trans (LinearEquiv.finTwoArrow ℤ ℤ); let c := (t 0).natAbs
  let d := (t 1).natAbs
  have v0 : e ((bN 0).val) = (t 0, 0) := by
    rw [v, map_smul]
    change _ • (bM.equivFun (bM _) 0, bM.equivFun (bM _) 1) = _
    simp [Module.Basis.equivFun_self, Fin.castLE]
  have v1 : e ((bN 1).val) = (0, t 1) := by
    rw [v, map_smul]
    change _ • (bM.equivFun (bM _) 0, bM.equivFun (bM _) 1) = _
    simp [Module.Basis.equivFun_self, Fin.castLE]
  refine
    ⟨c, d, e.toAddEquiv, Int.natAbs_pos.mpr (n 0), Int.natAbs_pos.mpr (n 1),
      Int.natAbs_dvd_natAbs.mpr (chain 0 (by decide) (by decide)), ?_⟩
  ext z; rw [diagMem, Int.natAbs_dvd, Int.natAbs_dvd]; constructor
  · rintro ⟨x, hx, rfl⟩; let y : N := ⟨x, hx⟩; have s := bN.sum_repr y
    rw [Fin.sum_univ_two] at s; have t' := congrArg (fun v : N => e v.val) s
    change e (((bN.repr y 0) • bN 0 + (bN.repr y 1) • bN 1 : N).val) = e x at t'
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul, v0,
      v1] at t'
    exact
      ⟨⟨bN.repr y 0, by simpa [mul_comm] using (congrArg Prod.fst t').symm⟩,
        ⟨bN.repr y 1, by simpa [mul_comm] using (congrArg Prod.snd t').symm⟩⟩
  · rintro ⟨⟨u, x⟩, ⟨w, y⟩⟩; let v : N := u • bN 0 + w • bN 1
    refine ⟨v.val, v.property, ?_⟩; change e v.val = z
    dsimp only [v, Submodule.coe_add, Submodule.coe_smul_of_tower]
    rw [map_add, map_smul, map_smul, v0, v1]
    exact Prod.ext (by simp [x, mul_comm]) (by simp [y, mul_comm])

private noncomputable def transport {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (A : AddSubgroup G) (m n : ℕ) (hn : 0 < n) (sz : A.index = m * n) :
    { S : AddSubgroup G // A ≤ S ∧ S.index = n ∧ A.relIndex S = m } ≃
      { S : AddSubgroup H // S.index = n ∧ A.map e ≤ S } := by
  let E := e.mapAddSubgroup
  have idx (B : AddSubgroup G) : (E B).index = B.index := B.index_map_equiv e
  let F :
    { S : AddSubgroup G // A ≤ S ∧ S.index = n ∧ A.relIndex S = m } →
      { S : AddSubgroup H // S.index = n ∧ A.map e ≤ S } :=
    fun B => ⟨E B.val, (idx _).trans B.property.2.1, E.monotone B.property.1⟩
  refine
    Equiv.ofBijective F
      ⟨fun x y h => Subtype.ext (E.injective (congrArg Subtype.val h)), ?_⟩
  rintro ⟨S, i, h⟩; let B := E.symm S; have eB : E B = S := E.apply_symm_apply _
  have sub : A ≤ B := E.le_iff_le.mp (by rw [eB]; exact h)
  have nB : B.index = n := (idx B).symm.trans (eB ▸ i)
  have r := AddSubgroup.relIndex_mul_index sub; rw [nB, sz] at r
  exact ⟨⟨B, sub, nB, Nat.eq_of_mul_eq_mul_right hn r⟩, Subtype.ext eB⟩

private lemma multiple {G : Type*} [AddCommGroup G] (k : ℕ) (A : AddSubgroup G)
    (e : G ≃+ PlaneZ) (c d : ℕ) (img : A.map e = diag c d) (cd : c ∣ d) :
    A ≤ (nsmulAddMonoidHom (α := G) k).range ↔ k ∣ c := by
  constructor
  · intro h
    have mem : ((c : ℤ), (0 : ℤ)) ∈ A.map e.toAddMonoidHom :=
      img ▸ (diagMem _).mpr ⟨dvd_rfl, dvd_zero _⟩
    obtain ⟨x, hx, ex⟩ := mem; obtain ⟨y, ey⟩ := h hx; change k • y = x at ey
    rw [← ey, map_nsmul] at ex; have exp := congrArg Prod.fst ex
    exact_mod_cast
      (show (k : ℤ) ∣ c from ⟨(e y).1, by simpa [nsmul_eq_mul] using exp.symm⟩)
  · intro kc x hx
    have mem : e x ∈ diag c d := img ▸ (show e x ∈ A.map e from mem_map_of_mem _ hx)
    obtain ⟨cx, dy⟩ := (diagMem _).mp mem
    obtain ⟨u, hu⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr kc) cx
    obtain ⟨v, hv⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans kc cd)) dy
    refine ⟨e.symm (u, v), ?_⟩; apply e.injective; change e (k • e.symm (u, v)) = e x
    rw [map_nsmul, e.apply_symm_apply]
    exact
      Prod.ext (by simpa [nsmul_eq_mul] using hu.symm)
        (by simpa [nsmul_eq_mul] using hv.symm)

/-- **Intermediate lattices with prescribed indices and fixed final lattice.**
For a finite-index sublattice of a complex period lattice, let its content be the largest
positive integer by which every vector of the sublattice is divisible in the ambient
lattice. When the two prescribed step indices multiply to the total index, the number of
intermediate lattices is the sum of the divisors common to the two indices and the
content. In particular interchanging the step indices does not change the count, even when
they are not coprime.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §5, Corollary 5.10 and its
prime-power calculation on p. 71; Example 5.32, pp. 82–83, formula (8). The fixed-lattice
count is derived by enumerating its intermediate subgroups.
-/
public theorem hecke_intermediate_lattice_count_by_content_and_indices (L : PeriodPair)
    (A : AddSubgroup L.lattice) (hA : 0 < A.index) :
    ∃ c d : ℕ,
      0 < c ∧
        0 < d ∧
          c ∣ d ∧
            c * d = A.index ∧
              (∀ k : ℕ, A ≤ (nsmulAddMonoidHom (α := L.lattice) k).range ↔ k ∣ c) ∧
                ∀ m n : ℕ,
                  0 < m →
                    0 < n →
                      m * n = A.index →
                        let count (u v : ℕ) :=
                          Nat.card
                            { B : AddSubgroup L.lattice //
                              A ≤ B ∧ B.index = v ∧ A.relIndex B = u }
                        count m n = ∑ t ∈ ((n.gcd c).gcd m).divisors, t ∧
                          count m n = count n m := by
  classical
  let g := L.latticeEquivProd.toAddEquiv; let S := A.map g.toAddMonoidHom
  have si : S.index = A.index := A.index_map_equiv g
  obtain ⟨c, d, v, cp, dp, cd, ev⟩ := smith S (si.trans_ne hA.ne'); let e := g.trans v
  have im : A.map e = diag c d := by
    change A.map (v.toAddMonoidHom.comp g.toAddMonoidHom) = _; rw [← AddSubgroup.map_map]
    exact ev
  have sz : c * d = A.index :=
    (idxTri c d 0 dp).symm.trans
      (show (diag c d).index = A.index by rw [← im, A.index_map_equiv e])
  refine ⟨c, d, cp, dp, cd, sz, fun k => multiple k A e c d im cd, ?_⟩
  have cnt (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m * n = A.index) :
    Nat.card { B : AddSubgroup L.lattice // A ≤ B ∧ B.index = n ∧ A.relIndex B = m } =
      ∑ t ∈ ((n.gcd c).gcd m).divisors, t := by
    rw [Nat.card_congr (transport e A m n hn h.symm), im]
    exact planeCount cp dp hm hn cd (sz.trans h.symm)
  intro m n hm hn h count; have a := cnt m n hm hn h
  have b := cnt n m hn hm ((Nat.mul_comm ..).trans h)
  have eq : (n.gcd c).gcd m = (m.gcd c).gcd n := by ac_rfl
  rw [eq] at a; exact ⟨by rwa [eq], a.trans b.symm⟩


end PeriodPair
