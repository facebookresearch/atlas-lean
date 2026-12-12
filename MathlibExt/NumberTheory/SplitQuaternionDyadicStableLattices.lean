/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# The dyadic integral order of the split quaternion presentation
-/

namespace Matrix
private instance splitLatticeTwoPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private abbrev A :=
  ℤ_[2]

private abbrev K :=
  ℚ_[2]

private abbrev M :=
  Matrix (Fin 2) (Fin 2) A

private abbrev V :=
  A × A

private abbrev W :=
  K × K

private noncomputable abbrev res : A →+* ZMod 2 :=
  PadicInt.toZMod

private noncomputable def sw : M :=
  !![0, 1; 1, 0]

private noncomputable def sg : M :=
  !![1, 0; 0, -1]

private noncomputable def O :=
  Algebra.adjoin A ({ sw, sg } : Set M)

private lemma twoDiv (x : A) : res x = 0 ↔ (2 : A) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  rfl

private def parity (X : M) : Prop :=
  res (X 0 0) = res (X 1 1) ∧ res (X 0 1) = res (X 1 0)

private noncomputable def closed : Subalgebra A M
    where
  carrier := {X | parity X}
  mul_mem' := by
    rintro x y ⟨ha, hb⟩ ⟨hc, hd⟩
    constructor <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ha, hb, hc, hd,
        add_comm]
  add_mem' := by
    rintro x y ⟨ha, hb⟩ ⟨hc, hd⟩
    constructor <;> simp only [Matrix.add_apply, map_add, ha, hb, hc, hd]
  algebraMap_mem' r := by constructor <;> simp [Algebra.algebraMap_eq_smul_one]

private lemma order (x : M) : x ∈ O ↔ parity x := by
  have hs : sw ∈ O := Algebra.subset_adjoin (Set.mem_insert ..)
  have ht : sg ∈ O := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  refine
    ⟨fun h =>
      (show O ≤ closed from
          Algebra.adjoin_le
            (by
              rintro _ (rfl | rfl)
              all_goals
                constructor <;> norm_num [sw, sg, show (-1 : ZMod 2) = 1 by decide]))
        h,
      ?_⟩
  rintro ⟨ha, hb⟩
  obtain ⟨a, h⟩ :=
    (twoDiv _).mp (by rw [map_sub, ha, sub_self] : res (x 0 0 - x 1 1) = 0)
  obtain ⟨b, k⟩ := (twoDiv _).mp (by rw [map_sub, hb, sub_self] : res (x 0 1 - x 1 0) = 0)
  let Y : M := (x 1 1 + a) • 1 + a • sg + (x 1 0 + b) • sw + b • (sg * sw)
  have mem : Y ∈ O :=
    O.add_mem
      (O.add_mem (O.add_mem (O.smul_mem O.one_mem _) (O.smul_mem ht _)) (O.smul_mem hs _))
      (O.smul_mem (O.mul_mem ht hs) _)
  have eq : x = Y := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · suffices x 0 0 = x 1 1 + a + a by simpa [Y, sg, sw] using this
      linear_combination h
    · suffices x 0 1 = x 1 0 + b + b by simpa [Y, sg, sw] using this
      linear_combination k
    · simp [Y, sg, sw]
    · simp [Y, sg, sw]
  exact eq ▸ mem

private noncomputable def entry (i j : Fin 2) : M →+ ZMod 2 :=
  res.toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 => A) j).comp
      (Pi.evalAddMonoidHom (fun _ : Fin 2 => Fin 2 → A) i))

private noncomputable def defects : M →+ ZMod 2 × ZMod 2 :=
  (entry 0 0 - entry 1 1).prod (entry 0 1 - entry 1 0)

private lemma defectsVal (X : M) :
    defects X = (res (X 0 0) - res (X 1 1), res (X 0 1) - res (X 1 0)) :=
  rfl

private lemma idx : O.toSubring.toAddSubgroup.index = 4 := by
  have eq : O.toSubring.toAddSubgroup = defects.ker := by
    ext x
    change x ∈ O ↔ defects x = 0; rw [order, defectsVal, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_eq_zero]; rfl
  have sur : Function.Surjective defects := by
    rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := ZMod.ringHom_surjective res a
    obtain ⟨d, hd⟩ := ZMod.ringHom_surjective res b
    exact ⟨!![c, d; 0, 0], by rw [defectsVal]; simp [hc, hd]⟩
  rw [eq, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_prod, Nat.card_zmod]

private noncomputable def act (X : M) (v : V) : V :=
  (X 0 0 * v.1 + X 0 1 * v.2, X 1 0 * v.1 + X 1 1 * v.2)

private noncomputable def evenLine : Submodule A V
    where
  carrier := {x | res x.1 = res x.2}
  zero_mem' := rfl
  add_mem' := fun {x y} hx hy => by
    change res (x.1 + y.1) = res (x.2 + y.2)
    rw [map_add, map_add, hx, hy]
  smul_mem' := fun c x h => by
    change res (c * x.1) = res (c * x.2)
    rw [map_mul, map_mul, h]

private noncomputable def bit : M →+ ZMod 2 :=
  entry 0 0 + entry 0 1 - entry 1 0 - entry 1 1

private lemma bitVal (X : M) :
    bit X = res (X 0 0) + res (X 0 1) - res (X 1 0) - res (X 1 1) :=
  rfl

private lemma stab (X : M) : (∀ v ∈ evenLine, act X v ∈ evenLine) ↔ X ∈ bit.ker := by
  rw [AddMonoidHom.mem_ker, bitVal]; constructor
  · intro h; have e := h (1, 1) rfl
    change res (_ * 1 + _ * 1) = res (_ * 1 + _ * 1) at e
    simp only [mul_one, map_add] at e; linear_combination e
  · intro eq v hv; change res v.1 = res v.2 at hv
    change res (_ * _ + _ * _) = res (_ * _ + _ * _); simp only [map_add, map_mul, hv]
    linear_combination (res v.2) * eq

private lemma intersectionIdx :
    O.toSubring.toAddSubgroup ≤ bit.ker ∧
      O.toSubring.toAddSubgroup.relIndex bit.ker = 2 := by
  have le : O.toSubring.toAddSubgroup ≤ bit.ker := by
    intro x h
    obtain ⟨u, v⟩ := (order x).mp h; change bit x = 0; rw [bitVal, u, v]; ring
  have sur : Function.Surjective bit := by
    intro z
    obtain ⟨a, e⟩ := ZMod.ringHom_surjective res z
    exact ⟨!![a, 0; 0, 0], by rw [bitVal]; simp [e]⟩
  have k : bit.ker.index = 2 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
  have n := AddSubgroup.relIndex_mul_index le; rw [idx, k] at n; exact ⟨le, by omega⟩

private lemma normalized (N : Submodule A V) (stable : ∀ X ∈ O, ∀ x ∈ N, act X x ∈ N)
    (unit : ∃ x ∈ N, IsUnit x.1 ∨ IsUnit x.2) : N = ⊤ ∨ N = evenLine := by
  have mat (a b c d : A) (h : res a = res d) (k : res b = res c) : !![a, b; c, d] ∈ O :=
    (order _).mpr ⟨h, k⟩
  have swap (x : V) (hx : x ∈ N) : (x.2, x.1) ∈ N := by
    have e := stable sw (Algebra.subset_adjoin (Set.mem_insert ..)) x hx
    simpa [sw, act] using e
  obtain ⟨u, hu, unit⟩ := unit
  obtain ⟨v, hv, un⟩ : ∃ v ∈ N, IsUnit v.1 := by
    rcases unit with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨(u.2, u.1), swap u hu, h⟩
  have hm : !![2, 0; 0, 0] ∈ O := mat _ _ _ _ (by rw [map_zero, map_ofNat]; decide) rfl
  have two (x : A) : (2 * x, 0) ∈ N := by
    have e := N.smul_mem (x * (un.unit⁻¹ : Aˣ).val) (stable _ hm v hv)
    change
      ((x * (un.unit⁻¹ : Aˣ).val) * (2 * v.1 + 0 * v.2),
          (x * (un.unit⁻¹ : Aˣ).val) * (0 * v.1 + 0 * v.2)) ∈
        N at e
    simp only [zero_mul, add_zero, mul_zero] at e; convert e using 1; congr 1
    have pair : (↑(un.unit⁻¹) : A) * v.1 = 1 :=
      (congrArg (fun a : A => (↑(un.unit⁻¹) : A) * a) un.unit_spec).symm.trans
        un.unit.inv_mul
    linear_combination -2 * x * pair
  have doubles (a b : A) : (2 * a, 2 * b) ∈ N := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      N.add_mem (two a) (swap _ (two b))
  have same (x y : V) (h : y ∈ N) (a : res x.1 = res y.1) (b : res x.2 = res y.2) :
    x ∈ N := by
    obtain ⟨c, hc⟩ := (twoDiv _).mp (by rw [map_sub, a, sub_self] : res (x.1 - y.1) = 0)
    obtain ⟨d, hd⟩ := (twoDiv _).mp (by rw [map_sub, b, sub_self] : res (x.2 - y.2) = 0)
    have eq : x - y = (2 * c, 2 * d) := Prod.ext hc hd
    exact (sub_add_cancel x y) ▸ N.add_mem (eq ▸ doubles c d) h
  have nz : res v.1 ≠ 0 := (un.map res).ne_zero
  have bitone (z : ZMod 2) (h : z ≠ 0) : z = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) z h
  by_cases line : N ≤ evenLine
  · right; apply le_antisymm line; intro x hx; change res x.1 = res x.2 at hx
    have hv' : res v.1 = res v.2 := line hv; by_cases z : res x.1 = 0
    · exact
        same x 0 N.zero_mem (z.trans (map_zero _).symm)
          (hx.symm.trans (z.trans (map_zero _).symm))
    · exact
        same x v hv ((bitone _ z).trans (bitone _ nz).symm)
          (hx.symm.trans (((bitone _ z).trans (bitone _ nz).symm).trans hv'))
  · left; obtain ⟨x, hx, ne⟩ := IsConcreteLE.not_le_iff_exists.mp line
    change res x.1 ≠ res x.2 at ne
    have one : ((1, 0) : V) ∈ N := by
      have h : (res x.1 = 1 ∧ res x.2 = 0) ∨ (res x.1 = 0 ∧ res x.2 = 1) :=
        (show ∀ a b : ZMod 2, a ≠ b → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by decide) _ _ ne
      rcases h with ⟨h, k⟩ | ⟨h, k⟩
      · exact same _ x hx ((map_one _).trans h.symm) ((map_zero _).trans k.symm)
      · exact
          same _ (x.2, x.1) (swap x hx) ((map_one _).trans k.symm)
            ((map_zero _).trans h.symm)
    apply top_unique; intro z _
    have h := N.add_mem (N.smul_mem z.1 one) (N.smul_mem z.2 (swap _ one)); simpa using h

private noncomputable def embed (c : K) : V →ₗ[A] W
    where
  toFun v := (c * (v.1 : K), c * (v.2 : K))
  map_add' v w := by apply Prod.ext <;> change _ * (_ + _) = _ * _ + _ * _ <;> ring
  map_smul' a v := by apply Prod.ext <;> change c * ((a : K) * _) = a * (c * _) <;> ring

private noncomputable def actK (X : M) (v : W) : W :=
  ((X 0 0 : K) * v.1 + (X 0 1 : K) * v.2, (X 1 0 : K) * v.1 + (X 1 1 : K) * v.2)

private lemma intertwine (c : K) (X : M) (v : V) :
    embed c (act X v) = actK X (embed c v) := by
  apply Prod.ext <;> change c * (_ * _ + _ * _) = _ * (_ * _) + _ * (_ * _) <;> ring

private noncomputable def bounded (c : K) : Submodule A W
    where
  carrier := {v | ‖v.1‖ ≤ ‖c‖ ∧ ‖v.2‖ ≤ ‖c‖}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy =>
    ⟨(IsUltrametricDist.norm_add_le_max x.1 y.1).trans (max_le hx.1 hy.1),
      (IsUltrametricDist.norm_add_le_max x.2 y.2).trans (max_le hx.2 hy.2)⟩
  smul_mem' := fun a x hx => by
    change ‖(a : K) * x.1‖ ≤ _ ∧ ‖(a : K) * x.2‖ ≤ _
    rw [norm_mul, norm_mul]
    exact
      ⟨(mul_le_of_le_one_left (norm_nonneg _) a.property).trans hx.1,
        (mul_le_of_le_one_left (norm_nonneg _) a.property).trans hx.2⟩

private lemma scale (N : Submodule A W) (fg : N.FG) (nt : N ≠ ⊥)
    (stable : ∀ X ∈ O, ∀ v ∈ N, actK X v ∈ N) :
    ∃ c : K,
      c ≠ 0 ∧ (N = (⊤ : Submodule A V).map (embed c) ∨ N = evenLine.map (embed c)) := by
  classical
  obtain ⟨S, hS⟩ := fg
  have pos : S.Nonempty := by
    by_contra! he
    rw [he, Finset.coe_empty, Submodule.span_empty] at hS; exact nt hS.symm
  let size (v : W) := max ‖v.1‖ ‖v.2‖; obtain ⟨u, hu, all⟩ := S.exists_max_image size pos
  let c := if ‖u.1‖ ≤ ‖u.2‖ then u.2 else u.1
  have cm : ‖c‖ = size u := by
    dsimp only [c, size]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have bound : N ≤ bounded c := by
    rw [← hS, Submodule.span_le]; intro x hx
    have e := all x hx
    exact
      ⟨(le_max_left ..).trans (e.trans cm.ge), (le_max_right ..).trans (e.trans cm.ge)⟩
  have cn : c ≠ 0 := by
    intro z; apply nt; apply le_antisymm _ bot_le; intro x hx
    have e := bound hx; change ‖x.1‖ ≤ ‖c‖ ∧ ‖x.2‖ ≤ ‖c‖ at e; rw [z, norm_zero] at e
    exact Prod.ext (norm_le_zero_iff.mp e.1) (norm_le_zero_iff.mp e.2)
  let divv (x : W) (hx : x ∈ N) : V :=
    (⟨x.1 / c, by
        change ‖x.1 / c‖ ≤ 1; rw [norm_div, div_le_one (norm_pos_iff.mpr cn)]
        exact (bound hx).1⟩,
      ⟨x.2 / c, by
        change ‖x.2 / c‖ ≤ 1; rw [norm_div, div_le_one (norm_pos_iff.mpr cn)]
        exact (bound hx).2⟩)
  have undo (x : W) (hx : x ∈ N) : embed c (divv x hx) = x :=
    Prod.ext (by change c * (x.1 / c) = x.1; field_simp)
      (by change c * (x.2 / c) = x.2; field_simp)
  let M := N.comap (embed c)
  have est : ∀ X ∈ O, ∀ v ∈ M, act X v ∈ M := by
    intro X mem v hv
    change embed c (act X v) ∈ N; rw [intertwine]; exact stable _ mem _ hv
  have um : u ∈ N := hS ▸ Submodule.subset_span hu
  have someUnit : IsUnit (divv u um).1 ∨ IsUnit (divv u um).2 := by
    by_cases le : ‖u.1‖ ≤ ‖u.2‖
    · right; apply PadicInt.isUnit_iff.mpr; rw [← PadicInt.norm_coe]
      change ‖u.2 / c‖ = 1; have h : c = u.2 := ite_eq_left le
      rw [← h, div_self cn, norm_one]
    · left; apply PadicInt.isUnit_iff.mpr; rw [← PadicInt.norm_coe]; change ‖u.1 / c‖ = 1
      have h : c = u.1 := ite_eq_right le; rw [← h, div_self cn, norm_one]
  have eq : M.map (embed c) = N := by
    ext x
    exact
      ⟨fun ⟨_, hy, he⟩ => he ▸ hy, fun hx =>
        ⟨divv x hx, show embed c (divv x hx) ∈ N from (undo x hx).symm ▸ hx, undo x hx⟩⟩
  rcases
      normalized M est
        ⟨divv u um, show embed c (divv u um) ∈ N from (undo u um).symm ▸ um,
          someUnit⟩ with
      h | h <;>
    exact ⟨c, cn, by rw [← eq, h]; simp⟩

private lemma distinct {c d : K} (_cn : c ≠ 0) (dn : d ≠ 0) :
    (⊤ : Submodule A V).map (embed c) ≠ evenLine.map (embed d) := by
  intro eq
  have m : embed c (1, 0) ∈ evenLine.map (embed d) :=
    eq ▸ ⟨(1, 0), Submodule.mem_top, rfl⟩
  obtain ⟨v, hv, he⟩ := m
  have n : embed d (1, 1) ∈ (⊤ : Submodule A V).map (embed c) :=
    eq.symm ▸ ⟨(1, 1), rfl, rfl⟩
  obtain ⟨w, _, hf⟩ := n
  have u := congrArg Prod.fst he; have t := congrArg Prod.snd he
  have b := congrArg Prod.fst hf; change d * (v.1 : K) = c * 1 at u
  change d * (v.2 : K) = c * 0 at t; change c * (w.1 : K) = d * 1 at b
  rw [mul_one] at u b; rw [mul_zero] at t
  have vz : v.2 = 0 := PadicInt.coe_inj.mp ((mul_eq_zero.mp t).resolve_left dn)
  have e : v.1 * w.1 = 1 := by
    apply PadicInt.coe_inj.mp
    change (v.1 : K) * (w.1 : K) = 1; apply mul_left_cancel₀ dn
    rw [← mul_assoc, u, b, mul_one]
  change res v.1 = res v.2 at hv; have z := congrArg res e
  rw [map_mul, map_one, hv, vz, map_zero, zero_mul] at z; exact zero_ne_one z

private lemma stableMapped (c : K) (S : Submodule A V)
    (h : ∀ X ∈ O, ∀ v ∈ S, act X v ∈ S) :
    ∀ X ∈ O, ∀ w ∈ S.map (embed c), actK X w ∈ S.map (embed c) := by
  rintro X hx _ ⟨v, hv, rfl⟩; exact ⟨_, h _ hx _ hv, intertwine ..⟩

private lemma basisLine : evenLine = Submodule.span A ({((1, 1) : V), (1, -1)} : Set V) := by
  apply le_antisymm _ (Submodule.span_le.mpr ?_)
  · intro x hx; change res x.1 = res x.2 at hx
    obtain ⟨b, hb⟩ := (twoDiv _).mp (by rw [map_sub, hx, sub_self] : res (x.1 - x.2) = 0)
    let L := Submodule.span A ({((1, 1) : V), (1, -1)} : Set V)
    have h1 : ((1, 1) : V) ∈ L := Submodule.subset_span (Set.mem_insert ..)
    have h2 : ((1, -1) : V) ∈ L := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have m := L.add_mem (L.smul_mem (x.1 - b) h1) (L.smul_mem b h2); convert m using 1
    apply Prod.ext
    · change x.1 = (x.1 - b) * 1 + b * 1; ring
    · change x.2 = (x.1 - b) * 1 + b * (-1); linear_combination -hb
  · rintro _ (rfl | rfl)
    · rfl
    · change res 1 = res (-1); rw [map_neg, map_one]; decide

/-- **Two stable lattices for a split dyadic quaternion order.**
Over the dyadic integers, take the two-by-two matrix order generated by the swap matrix
and the diagonal involution with entries one and minus one. Its entries agree in pairs
modulo two: the two diagonal entries agree, as do the two off-diagonal entries. Its index
in the full matrix ring is four. Up to multiplication by a nonzero dyadic scalar, the only
stable full lattices are the standard lattice and the equal-parity lattice. The latter has
generators (1,1) and (1,−1). In fact the classification needs only finite generation and
nonvanishing. The endomorphism orders of the two representatives intersect in an order of
index two over the given order, so that intersection is strictly larger. No classification
of maximal orders or of vertices in a tree is assumed.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter IV, Exercise 5.7(c), p. 144, and Example 1.12, p. 123. The exercise gives
the splitting matrices over the field; the integral order and its lattices are computed here.
-/
public theorem split_quaternion_dyadic_stable_lattices :
    let _splitQuaternionPrime : Fact (Nat.Prime 2) := ⟨by decide⟩
    let A := ℤ_[2]
    let K := ℚ_[2]
    let V := A × A
    let W := K × K
    let M := Matrix (Fin 2) (Fin 2) A
    let π : A →+* ZMod 2 := PadicInt.toZMod
    let O := Algebra.adjoin A ({(!![0, 1; 1, 0] : M), !![1, 0; 0, -1]} : Set M)
    let action (X : M) (v : W) : W :=
      ((X 0 0 : K) * v.1 + (X 0 1 : K) * v.2, (X 1 0 : K) * v.1 + (X 1 1 : K) * v.2)
    (∀ X : M, X ∈ O ↔ π (X 0 0) = π (X 1 1) ∧ π (X 0 1) = π (X 1 0)) ∧
      O.toSubring.toAddSubgroup.index = 4 ∧
        ∃ (E : Submodule A V) (f : K → V →ₗ[A] W) (J : AddSubgroup M),
          (∀ v : V, v ∈ E ↔ π v.1 = π v.2) ∧
            E = Submodule.span A ({((1, 1) : V), (1, -1)} : Set V) ∧
              (∀ c v, f c v = (c * (v.1 : K), c * (v.2 : K))) ∧
                (∀ X : M,
                    X ∈ J ↔
                      ∀ v ∈ E,
                        (X 0 0 * v.1 + X 0 1 * v.2, X 1 0 * v.1 + X 1 1 * v.2) ∈ E) ∧
                  O.toSubring.toAddSubgroup ≤ J ∧
                    O.toSubring.toAddSubgroup.relIndex J = 2 ∧
                      (∀ c d : K,
                          c ≠ 0 → d ≠ 0 → (⊤ : Submodule A V).map (f c) ≠ E.map (f d)) ∧
                        ∀ N : Submodule A W,
                          N.FG →
                            N ≠ ⊥ →
                              ((∀ X ∈ O, ∀ v ∈ N, action X v ∈ N) ↔
                                ∃ c : K,
                                  c ≠ 0 ∧
                                    (N = (⊤ : Submodule A V).map (f c) ∨
                                      N = E.map (f c))) := by
  intro _splitQuaternionPrime A₀ K₀ V₀ W₀ M₀ π₀ O₀ action
  refine
    ⟨order, idx, evenLine, embed, bit.ker, fun _ => Iff.rfl, basisLine, fun _ _ => rfl,
      fun X => (stab X).symm, intersectionIdx.1, intersectionIdx.2, fun c d => distinct,
      ?_⟩
  intro N fg nt; refine ⟨scale N fg nt, ?_⟩; rintro ⟨c, _, rfl | rfl⟩
  · exact stableMapped c ⊤ (by intros; exact Submodule.mem_top)
  · exact stableMapped c evenLine (fun X h => (stab X).mpr (intersectionIdx.1 h))


end Matrix
