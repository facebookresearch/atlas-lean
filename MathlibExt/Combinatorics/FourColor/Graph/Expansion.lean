/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.LiftMap
public import MathlibExt.Combinatorics.FourColor.Graph.Necklace

/-!
# Expanding a contracted edge in a rotation system

Let `R'` be a planar rotation system of `G / xy`, let `t₀, t₁, …` be the darts leaving the merged
vertex in rotation order, and suppose that the first `L` of them lift to darts at `x`, the others
to darts at `y`, where only the first and the `L`-th may point to common neighbours of `x` and
`y`. Starting from the lifts of the reversal and of `R'`, we

1. insert, next to the lift of `t_{L-1}` and next to the lift of `t₀`, the darts `y → w` and
   `w → y` for the common neighbours `w` there (`ExpState.insert`, a face split each), and
2. split the cycle around the merged vertex into the darts at `x` and at `y`, joined by the
   edge `x y` (`ExpState.finish`).

Every step keeps the Euler inequality tight, so the result is a planar rotation system of `G`.
The bookkeeping between the steps is the structure `ExpState`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} (hxy : G.Adj x y) [DecidableRel (contractEdge G x y).Adj]

namespace Expansion

/-- The Euler sum $\#e + \#n + \#(e n)$ of two permutations. -/
noncomputable def eulerSum {α : Type*} (e n : Perm α) : ℕ :=
  numOrbits e + numOrbits n + numOrbits (e * n)

/-- The tail of a dart of `G`, contracted to `G / xy`. -/
noncomputable def lam (δ : G.Dart) : {v // v ≠ y} := contractMap (G.ne_of_adj hxy) δ.fst

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel (contractEdge G x y).Adj] in
/-- If $\lambda(u) = \lambda(v)$, then the transposition $(u\,v)$ preserves $\lambda$. -/
theorem lam_swap {u v : G.Dart} (h : lam hxy u = lam hxy v) (δ : G.Dart) :
    lam hxy (swap u v δ) = lam hxy δ := by
  classical
  by_cases hu : δ = u
  · rw [hu, swap_apply_left, h]
  by_cases hv : δ = v
  · rw [hv, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hu hv]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel (contractEdge G x y).Adj] in
/-- The contracted tail of the lift of $t$ is the tail of $t$: $\lambda(\hat t) = t_0$. -/
theorem lam_liftDart (t : (contractEdge G x y).Dart) : lam hxy (liftDart hxy t) = t.fst :=
  contractMap_liftDart_fst hxy t

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel (contractEdge G x y).Adj] in
/-- The contracted tail of $x \to y$ is the merged vertex. -/
theorem lam_dartXY : lam hxy (dartXY hxy) = ⟨x, G.ne_of_adj hxy⟩ :=
  contractMap_of_ne _ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel (contractEdge G x y).Adj] in
/-- The contracted tail of $y \to x$ is the merged vertex. -/
theorem lam_dartYX : lam hxy (dartYX hxy) = ⟨x, G.ne_of_adj hxy⟩ :=
  contractMap_y _

end Expansion

open Expansion

omit [DecidableRel G.Adj] in
/-- Lifting preserves cycles: if $u, v$ lie in one cycle of $\sigma$, then $\hat u, \hat v$ lie in
one cycle of $\hat\sigma$. -/
theorem sameCycle_liftPerm (σ : Perm (contractEdge G x y).Dart) {u v : (contractEdge G x y).Dart}
    (h : σ.SameCycle u v) : (liftPerm hxy σ).SameCycle (liftDart hxy u) (liftDart hxy v) := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  refine ⟨k, ?_⟩
  rw [zpow_natCast]
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, liftPerm_liftDart]

variable (R' : RotationSystem (contractEdge G x y)) (t₀ : (contractEdge G x y).Dart) (L : ℕ)

/-- The lift of the dart at position `r` around the merged vertex. -/
noncomputable def Expansion.posDart (r : ℕ) : G.Dart := liftDart hxy (R'.rot^[r] t₀)

/-- **State of the expansion.** Permutations `e`, `n` of the darts of `G`, obtained from the
lifted reversal and rotation by inserting `k` new edges whose darts form `ins`, together with
the invariants used by the later steps. -/
structure ExpState where
  /-- The edge permutation. -/
  e : Perm G.Dart
  /-- The node permutation. -/
  n : Perm G.Dart
  /-- The inserted darts. -/
  ins : Finset G.Dart
  /-- The number of inserted edges. -/
  k : ℕ
  /-- Each inserted edge contributes two darts. -/
  card_ins : ins.card = 2 * k
  /-- Inserted darts are neither lifts nor the darts of `xy`. -/
  ins_nonlift : ∀ d ∈ ins, d ∉ Set.range (liftDart hxy) ∧ d ≠ dartXY hxy ∧ d ≠ dartYX hxy
  /-- The Euler sum dropped by at most `4` per inserted edge. -/
  euler : eulerSum (liftPerm hxy (dartSymm _)) (liftPerm hxy R'.rot) ≤ eulerSum e n + 4 * k
  /-- Each inserted edge merged two node cycles. -/
  count : numOrbits n + 2 * k = numOrbits (liftPerm hxy R'.rot)
  /-- The node permutation keeps contracted tails. -/
  lam_n : ∀ d, lam hxy (n d) = lam hxy d
  /-- On lifts and inserted darts the edge permutation is reversal. -/
  e_symm : ∀ d, (d ∈ Set.range (liftDart hxy) ∨ d ∈ ins) → e d = d.symm
  /-- The remaining darts are fixed. -/
  fixed : ∀ d, d ∉ Set.range (liftDart hxy) → d ∉ ins → e d = d ∧ n d = d
  /-- The first `L` lifts around the merged vertex stay consecutive. -/
  succ : ∀ r, r + 1 < L → n (posDart hxy R' t₀ r) = posDart hxy R' t₀ (r + 1)
  /-- The lifts of `t₀` and `t_{L-1}` lie in one node cycle. -/
  cyc : n.SameCycle (posDart hxy R' t₀ 0) (posDart hxy R' t₀ (L - 1))

namespace ExpState

/-- The initial state: the lifts of the reversal and of the rotation. -/
noncomputable def init : ExpState hxy R' t₀ L where
  e := liftPerm hxy (dartSymm _)
  n := liftPerm hxy R'.rot
  ins := ∅
  k := 0
  card_ins := rfl
  ins_nonlift := by simp
  euler := le_refl _
  count := rfl
  lam_n d := by
    by_cases hd : d ∈ Set.range (liftDart hxy)
    · obtain ⟨t, rfl⟩ := hd
      rw [liftPerm_liftDart, lam_liftDart, lam_liftDart, R'.fst_rot]
    · rw [liftPerm_of_notMem hxy _ hd]
  e_symm d hd := by
    rcases hd with ⟨t, rfl⟩ | hd
    · rw [liftPerm_liftDart, dartSymm_apply, liftDart_symm]
    · simp at hd
  fixed d hd _ := ⟨liftPerm_of_notMem hxy _ hd, liftPerm_of_notMem hxy _ hd⟩
  succ r _ := by
    simp only [posDart, liftPerm_liftDart, iterate_succ_apply']
  cyc := sameCycle_liftPerm hxy _ ⟨(L - 1 : ℕ), by rw [zpow_natCast, coe_pow]; rfl⟩

variable {hxy R' t₀ L}

/-- **Adding an edge inside a face.** Insert the new darts `p` (after `a`) and `q = p̄` (after
`b`), where `a` and `b` lie in one face. -/
noncomputable def insert (S : ExpState hxy R' t₀ L) {p q a b : G.Dart}
    (hp : p ∉ Set.range (liftDart hxy)) (hpXY : p ≠ dartXY hxy) (hpYX : p ≠ dartYX hxy)
    (hpS : p ∉ S.ins) (hqp : q = p.symm) (hq : q ∉ Set.range (liftDart hxy))
    (hqXY : q ≠ dartXY hxy) (hqYX : q ≠ dartYX hxy) (hqS : q ∉ S.ins)
    (ha : a ∈ Set.range (liftDart hxy) ∨ a ∈ S.ins)
    (hb : b ∈ Set.range (liftDart hxy) ∨ b ∈ S.ins) (hab : (S.e * S.n).SameCycle a b)
    (hla : lam hxy a = lam hxy p) (hlb : lam hxy b = lam hxy q)
    (hsucc : ∀ r, r + 1 < L → posDart hxy R' t₀ r ≠ a ∧ posDart hxy R' t₀ r ≠ b) :
    ExpState hxy R' t₀ L :=
  have hpq : p ≠ q := by rw [hqp]; exact fun h => p.fst_ne_snd (congrArg (·.fst) h)
  have hap : a ≠ p := fun h => by rcases ha with ha | ha <;> [exact hp (h ▸ ha); exact hpS (h ▸ ha)]
  have haq : a ≠ q := fun h => by rcases ha with ha | ha <;> [exact hq (h ▸ ha); exact hqS (h ▸ ha)]
  have hbp : b ≠ p := fun h => by rcases hb with hb | hb <;> [exact hp (h ▸ hb); exact hpS (h ▸ hb)]
  have hbq : b ≠ q := fun h => by rcases hb with hb | hb <;> [exact hq (h ▸ hb); exact hqS (h ▸ hb)]
  have hfp := S.fixed p hp hpS
  have hfq := S.fixed q hq hqS
  have hnap : ¬ S.n.SameCycle a p := fun h => not_sameCycle_of_fixed hfp.2 hap h.symm
  have hn₁q : (S.n * swap a p) q = q := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm haq) (Ne.symm hpq), hfq.2]
  have hnbq : ¬ (S.n * swap a p).SameCycle b q := fun h =>
    not_sameCycle_of_fixed hn₁q hbq h.symm
  { e := S.e * swap p q
    n := S.n * swap a p * swap b q
    ins := Insert.insert p (Insert.insert q S.ins)
    k := S.k + 1
    card_ins := by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpS]),
        Finset.card_insert_of_notMem hqS, S.card_ins]
      omega
    ins_nonlift := by
      intro d hd
      simp only [Finset.mem_insert] at hd
      rcases hd with rfl | rfl | hd
      · exact ⟨hp, hpXY, hpYX⟩
      · exact ⟨hq, hqXY, hqYX⟩
      · exact S.ins_nonlift d hd
    euler := by
      have h := eulerRhs_addEdge S.e S.n hfp.1 hfp.2 hfq.1 hfq.2 hpq hap haq hbq hab
      have h' := S.euler
      unfold eulerSum at h' ⊢
      omega
    count := by
      have h₁ : numOrbits (S.n * swap a p) + 1 = numOrbits S.n :=
        numOrbits_mul_swap_of_not_sameCycle hnap
      have h₂ : numOrbits (S.n * swap a p * swap b q) + 1 = numOrbits (S.n * swap a p) :=
        numOrbits_mul_swap_of_not_sameCycle hnbq
      have := S.count
      omega
    lam_n := by
      intro d
      rw [Perm.mul_apply, Perm.mul_apply, S.lam_n, lam_swap hxy hla, lam_swap hxy hlb]
    e_symm := by
      intro d hd
      simp only [Finset.mem_insert] at hd
      rw [Perm.mul_apply]
      rcases hd with hd | rfl | rfl | hd
      · have hdp : d ≠ p := fun h => hp (h ▸ hd)
        have hdq : d ≠ q := fun h => hq (h ▸ hd)
        rw [swap_apply_of_ne_of_ne hdp hdq]
        exact S.e_symm d (Or.inl hd)
      · rw [swap_apply_left, hfq.1, hqp]
      · rw [swap_apply_right, hfp.1, hqp, Dart.symm_symm]
      · have hdp : d ≠ p := fun h => hpS (h ▸ hd)
        have hdq : d ≠ q := fun h => hqS (h ▸ hd)
        rw [swap_apply_of_ne_of_ne hdp hdq]
        exact S.e_symm d (Or.inr hd)
    fixed := by
      intro d hd hdS
      simp only [Finset.mem_insert, not_or] at hdS
      obtain ⟨hdp, hdq, hdS⟩ := hdS
      have hda : d ≠ a := fun h => by
        rcases ha with ha | ha <;> [exact hd (h ▸ ha); exact hdS (h ▸ ha)]
      have hdb : d ≠ b := fun h => by
        rcases hb with hb | hb <;> [exact hd (h ▸ hb); exact hdS (h ▸ hb)]
      refine ⟨?_, ?_⟩
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hdp hdq]
        exact (S.fixed d hd hdS).1
      · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hdb hdq,
          swap_apply_of_ne_of_ne hda hdp]
        exact (S.fixed d hd hdS).2
    succ := by
      intro r hr
      obtain ⟨hra, hrb⟩ := hsucc r hr
      have hrp : posDart hxy R' t₀ r ≠ p := fun h => hp (h ▸ ⟨_, rfl⟩)
      have hrq : posDart hxy R' t₀ r ≠ q := fun h => hq (h ▸ ⟨_, rfl⟩)
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hrb hrq,
        swap_apply_of_ne_of_ne hra hrp]
      exact S.succ r hr
    cyc := sameCycle_mul_swap_of_not_sameCycle hnbq
      (sameCycle_mul_swap_of_not_sameCycle hnap S.cyc) }

/-- **Finishing the expansion.** Let `S` be a state of the expansion of a planar rotation
system `R'` of `G / xy` at the dart `t₀` leaving the merged vertex, with `1 ≤ L`. Suppose that

* every dart of `G` that is not a lift is `x → y`, `y → x` or an inserted dart (`hall`);
* the node permutation of `S` does not send the lift of `t_{L-1}` to the lift of `t₀` (`hab`);
* the darts at `x` are `x → y` and the lifts of `t_r`, `r < L`, which are pairwise distinct
  and leave `x` (`hxdarts`, `hinj`, `hxfst`);
* the rotation of `R'` has one cycle per vertex of `G / xy` (`hcount'`);
* `G` is connected and has no isolated vertex (`hconn`, `hiso`).

Then splitting the cycle around the merged vertex after the lift of `t_{L-1}` and before the
lift of `t₀`, and joining the two parts by the edge `x y`, gives a planar rotation system of
`G`. -/
theorem finish (S : ExpState hxy R' t₀ L) (hp : R'.toHypermap.Planar)
    (ht₀ : t₀.fst = ⟨x, G.ne_of_adj hxy⟩) (hL : 1 ≤ L)
    (hall : ∀ d, d ∉ Set.range (liftDart hxy) → d = dartXY hxy ∨ d = dartYX hxy ∨ d ∈ S.ins)
    (hab : S.n (posDart hxy R' t₀ (L - 1)) ≠ posDart hxy R' t₀ 0)
    (hxfst : ∀ r < L, (posDart hxy R' t₀ r).fst = x)
    (hxdarts : ∀ δ : G.Dart, δ.fst = x → δ = dartXY hxy ∨ ∃ r < L, δ = posDart hxy R' t₀ r)
    (hinj : ∀ r < L, ∀ r' < L, posDart hxy R' t₀ r = posDart hxy R' t₀ r' → r = r')
    (hcount' : numOrbits R'.rot = Fintype.card {v // v ≠ y})
    (hiso : ∀ v, ∃ w, G.Adj v w) (hconn : G.Connected) :
    ∃ R : RotationSystem G, R.toHypermap.Planar := by
  have hne : x ≠ y := G.ne_of_adj hxy
  set P := posDart hxy R' t₀ with hP
  set a := P (L - 1) with ha
  set b := S.n.symm (P 0) with hb
  set d := dartXY hxy with hd
  set d' := dartYX hxy with hd'
  have hd_nr : d ∉ Set.range (liftDart hxy) := dartXY_notMem_range hxy
  have hd'_nr : d' ∉ Set.range (liftDart hxy) := dartYX_notMem_range hxy
  have hd_ins : d ∉ S.ins := fun h => (S.ins_nonlift d h).2.1 rfl
  have hd'_ins : d' ∉ S.ins := fun h => (S.ins_nonlift d' h).2.2 rfl
  have hfd := S.fixed d hd_nr hd_ins
  have hfd' := S.fixed d' hd'_nr hd'_ins
  have hdd' : d ≠ d' := fun h => hne (congrArg (fun δ : G.Dart => δ.fst) h)
  have hPr : ∀ r, P r ∈ Set.range (liftDart hxy) := fun r => ⟨_, rfl⟩
  have had : a ≠ d := fun h => hd_nr (h ▸ hPr _)
  have had' : a ≠ d' := fun h => hd'_nr (h ▸ hPr _)
  have hnb : S.n b = P 0 := S.n.apply_symm_apply _
  have hbd : b ≠ d := fun h => hd_nr (by rw [← hfd.2, ← h, hnb]; exact hPr 0)
  have hbd' : b ≠ d' := fun h => hd'_nr (by rw [← hfd'.2, ← h, hnb]; exact hPr 0)
  have habne : a ≠ b := fun h => hab (by rw [h]; exact hnb)
  have hcyc : S.n.SameCycle (P 0) a := S.cyc
  have hbP : S.n.SameCycle b (P 0) := by
    have h := (SameCycle.refl S.n b).apply_right
    rwa [hnb] at h
  have hsame : S.n.SameCycle a b := hcyc.symm.trans hbP.symm
  -- the new permutations
  set nf := S.n * swap a d * swap b d' * swap d d' with hnf
  have hef : S.e * swap d d' = dartSymm G := by
    refine Equiv.ext fun δ => ?_
    rw [Perm.mul_apply, dartSymm_apply]
    by_cases hδd : δ = d
    · rw [hδd, swap_apply_left, hfd'.1]
      rfl
    by_cases hδd' : δ = d'
    · rw [hδd', swap_apply_right, hfd.1]
      rfl
    rw [swap_apply_of_ne_of_ne hδd hδd']
    refine S.e_symm δ ?_
    by_cases hδ : δ ∈ Set.range (liftDart hxy)
    · exact Or.inl hδ
    · rcases hall δ hδ with h | h | h
      exacts [absurd h hδd, absurd h hδd', Or.inr h]
  -- tails are kept
  have hlamz : ∀ r, lam hxy (P r) = ⟨x, hne⟩ := fun r => by
    rw [hP, posDart, lam_liftDart, R'.fst_rot_iterate, ht₀]
  have hlamb : lam hxy b = ⟨x, hne⟩ := by
    have := S.lam_n b
    rw [hnb, hlamz] at this
    exact this.symm
  have hlam : ∀ δ, lam hxy (nf δ) = lam hxy δ := by
    intro δ
    rw [hnf, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, S.lam_n,
      lam_swap hxy (by rw [hlamz, lam_dartXY]), lam_swap hxy (by rw [hlamb, lam_dartYX]),
      lam_swap hxy (by rw [lam_dartXY, lam_dartYX])]
  have hX : ∀ δ : G.Dart, δ.fst = x → (nf δ).fst = x := by
    intro δ hδ
    rcases hxdarts δ hδ with rfl | ⟨r, hr, rfl⟩
    · rw [hnf, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
        swap_apply_right, swap_apply_of_ne_of_ne habne.symm hbd, hnb]
      exact hxfst 0 hL
    by_cases hrL : r = L - 1
    · rw [hrL, ← ha, hnf, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply,
        swap_apply_of_ne_of_ne had had', swap_apply_of_ne_of_ne habne had', swap_apply_left,
        hfd.2]
      rfl
    · have hr1 : r + 1 < L := by omega
      have hra : P r ≠ a := fun h => hrL (hinj r hr (L - 1) (by omega) h)
      have hsucc : S.n (P r) = P (r + 1) := S.succ r hr1
      have hrb : P r ≠ b := fun h => by
        have h1 := hsucc
        rw [h, hnb] at h1
        exact absurd (hinj (r + 1) hr1 0 hL h1.symm) (by omega)
      have hrd : P r ≠ d := fun h => hd_nr (h ▸ hPr r)
      have hrd' : P r ≠ d' := fun h => hd'_nr (h ▸ hPr r)
      rw [hnf, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hrd hrd',
        swap_apply_of_ne_of_ne hrb hrd', swap_apply_of_ne_of_ne hra hrd, hsucc]
      exact hxfst (r + 1) hr1
  have hXsurj : ∀ δ : G.Dart, (nf δ).fst = x → δ.fst = x := by
    intro δ hδ
    let Xf : Finset G.Dart := Finset.univ.filter (fun δ : G.Dart => δ.fst = x)
    have hsub : Xf.image nf ⊆ Xf := by
      intro u hu
      simp only [Xf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨v, hv, rfl⟩ := hu
      exact hX v hv
    have heq : Xf.image nf = Xf :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ nf.injective])
    have hmem : nf δ ∈ Xf.image nf := by
      rw [heq]
      simpa [Xf] using hδ
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hmem
    rw [nf.injective hu'] at hu
    simpa [Xf] using hu
  have hfst : ∀ δ, (nf δ).fst = δ.fst := by
    intro δ
    have hl := hlam δ
    by_cases hδx : δ.fst = x
    · rw [hX δ hδx, hδx]
    by_cases hδy : δ.fst = y
    · rw [hδy]
      have hl' : contractMap hne (nf δ).fst = ⟨x, hne⟩ := by
        rw [show contractMap hne (nf δ).fst = lam hxy (nf δ) from rfl, hl]
        change contractMap hne δ.fst = _
        rw [hδy, contractMap_y]
      rcases contractMap_eq_merged hne hl' with h | h
      · exact absurd (hXsurj δ h) hδx
      · exact h
    · have hny : (nf δ).fst ≠ y := by
        intro h
        have : contractMap hne δ.fst = ⟨x, hne⟩ := by
          rw [show contractMap hne δ.fst = lam hxy δ from rfl, ← hl]
          change contractMap hne (nf δ).fst = _
          rw [h, contractMap_y]
        rcases contractMap_eq_merged hne this with h' | h'
        exacts [hδx h', hδy h']
      exact eq_of_contractMap_eq hne hny hδy hl
  -- counting the cycles
  have hcardNL : Fintype.card (NonLift hxy) = 2 + 2 * S.k := by
    have hF : ∀ δ : G.Dart, δ ∈ Insert.insert d (Insert.insert d' S.ins) ↔
        δ ∈ (Set.range (liftDart hxy))ᶜ := by
      intro δ
      simp only [Finset.mem_insert, Set.mem_compl_iff]
      constructor
      · rintro (rfl | rfl | h)
        exacts [hd_nr, hd'_nr, (S.ins_nonlift δ h).1]
      · intro h
        rcases hall δ h with h | h | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    rw [Fintype.card_of_subtype _ hF, Finset.card_insert_of_notMem (by simp [hdd', hd_ins]),
      Finset.card_insert_of_notMem hd'_ins, S.card_ins]
    omega
  have hnode := numOrbits_expand S.n hfd.2 hfd'.2 hdd' had had' hbd' hsame
  have hcount := S.count
  rw [numOrbits_liftPerm, hcount', hcardNL, card_ne_eq] at hcount
  have hcardV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hnf_count : numOrbits nf ≤ Fintype.card V := by
    rw [hnf]
    omega
  let R : RotationSystem G := RotationSystem.ofCount nf hfst hiso hnf_count
  refine ⟨R, ?_⟩
  -- the Euler inequality
  have hR : R.toHypermap = Hypermap.ofPerms (S.e * swap d d') nf := by
    rw [hef]
    rfl
  have hcomp : R.toHypermap.numComponents ≤ 1 := by
    refine numComponents_ofPerms_le_one nf ∅ (fun δ δ' _ h => R.sameCycle δ δ' h) ?_
      (fun δ h => absurd h (Set.notMem_empty _))
    have h := hconn.preconnected
    rw [← (G.induceUnivIso).preconnected_iff] at h
    rw [Set.compl_empty]
    exact h
  have hcomp' := Hypermap.one_le_numComponents R'.toHypermap t₀
  have hexp : numOrbits S.e + numOrbits S.n + numOrbits (S.e * S.n) ≤
      numOrbits (S.e * swap d d') + numOrbits nf + numOrbits (S.e * swap d d' * nf) + 4 :=
    eulerRhs_expand S.e S.n hfd.1 hfd.2 hfd'.1 hfd'.2 hdd' had had' hbd' hsame
  have hlift := eulerRhs_lift hxy R' hp
  have heul : numOrbits (liftPerm hxy (dartSymm _)) + numOrbits (liftPerm hxy R'.rot) +
      numOrbits (liftPerm hxy (dartSymm _) * liftPerm hxy R'.rot) ≤
      numOrbits S.e + numOrbits S.n + numOrbits (S.e * S.n) + 4 * S.k := S.euler
  rw [hcardNL] at hlift
  have hgenus := R.toHypermap.even_genus.1
  rw [Hypermap.planar_iff_eulerLhs_eq]
  rw [hR, Hypermap.eulerLhs_ofPerms, Hypermap.eulerRhs_ofPerms] at hgenus ⊢
  rw [hR, Hypermap.ofPerms] at hcomp
  change (Hypermap.ofPerms (S.e * swap d d') nf).numComponents ≤ 1 at hcomp
  omega

end ExpState

end MetaMathlibExt.FourColor
