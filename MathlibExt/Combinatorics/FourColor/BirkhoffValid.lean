/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/birkhoff.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/
module

public import MathlibExt.Combinatorics.FourColor.KempeTree
public import MathlibExt.Combinatorics.FourColor.CfColor
public import MathlibExt.Combinatorics.FourColor.RevSnip
public import MathlibExt.Combinatorics.FourColor.ColoringCubic
public import MathlibExt.Combinatorics.FourColor.CfMapLemmas
public import MathlibExt.Combinatorics.FourColor.Sew
public import MathlibExt.Combinatorics.FourColor.Combinatorial4ct

/-!
# Birkhoff's theorem: the computational check

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`birkhoff.v`).

A minimal counterexample to the four colour theorem has no nontrivial ring of at most five faces
(Birkhoff's theorem). The proof checks, by computation on colour trees, that both sides of such a
ring would have Kempe closed sets of ring colourings that are disjoint and each meet the colourings
of one of a few small configurations: the colourings of the two sides could then be glued.

## Main definitions

* `MetaMathlibExt.FourColor.cpcard`: the number of darts of `cpmap cp`.
* `MetaMathlibExt.FourColor.birkhoffCheck1`, `MetaMathlibExt.FourColor.doBirkhoffCheck2`,
  `MetaMathlibExt.FourColor.birkhoffCheck2`: the two parts of the Birkhoff check.

## Main results

* `MetaMathlibExt.FourColor.birkhoff2`, ..., `MetaMathlibExt.FourColor.birkhoff5`: the Birkhoff
  check succeeds for rings of two to five faces (kernel-checked by `decide +kernel`).
* `MetaMathlibExt.FourColor.Hypermap.birkhoff_valid`: a successful check rules out nontrivial
  rings of the corresponding length in a minimal counterexample.
* `MetaMathlibExt.FourColor.Hypermap.MinimalCounterExample.birkhoffProperty`: Birkhoff's
  theorem, a minimal counterexample has no `0`-nontrivial ring of at most four darts and no
  `1`-nontrivial ring of five darts.

## References

* math-comp/fourcolor, `theories/proof/birkhoff.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

/-! ### Sizes of configuration maps -/

/-- **The number of darts of a configuration map** (Gonthier's `cpcard`): `2` for the base map,
unchanged by `r n`, `r'` and `a` steps, `2` more for `u` and `k` steps, `4` more for `y` steps
and `6` more for `h` steps. -/
def cpcard : Cprog → ℕ
  | [] => 2
  | .r _ :: cp => cpcard cp
  | .r' :: cp => cpcard cp
  | .a :: cp => cpcard cp
  | .u :: cp => cpcard cp + 2
  | .k :: cp => cpcard cp + 2
  | .y :: cp => cpcard cp + 4
  | .h :: cp => cpcard cp + 6

/-- Gonthier's `card_cpmap`: `cpmap cp` has `cpcard cp` darts. -/
theorem card_cpmap : ∀ cp : Cprog, Fintype.card (cpmap cp).map.Dart = cpcard cp
  | [] => rfl
  | .r _ :: cp => card_cpmap cp
  | .r' :: cp => card_cpmap cp
  | .a :: cp => card_cpmap cp
  | .u :: cp => by
    change Fintype.card (EcpDart (cpmap cp).map.Dart) = _
    rw [card_ecpDart, card_cpmap cp]; rfl
  | .k :: cp => by
    change Fintype.card (EcpDart (cpmap cp).map.Dart) = _
    rw [card_ecpDart, card_cpmap cp]; rfl
  | .y :: cp => by
    change Fintype.card (EcpDart (EcpDart (cpmap cp).map.Dart)) = _
    rw [card_ecpDart, card_ecpDart, card_cpmap cp]; rfl
  | .h :: cp => by
    change Fintype.card (EcpDart (EcpDart (EcpDart (cpmap cp).map.Dart))) = _
    rw [card_ecpDart, card_ecpDart, card_ecpDart, card_cpmap cp]; rfl

/-! ### The Birkhoff check -/

/-- **The first Birkhoff condition** (Gonthier's `Birkhoff_check1 h m`): `cp` is a cubic
program whose map has fewer than `6 m + 4 h - 1` darts and a ring of `h + 1` darts. -/
def birkhoffCheck1 (h m : ℕ) (cp : Cprog) : Bool :=
  cubicProg cp && decide (cpcard cp + 1 < 6 * m + 4 * h) && (cprsize cp == h + 1)

/-- One half-step of the second Birkhoff condition (Gonthier's `do_Birkhoff_check2`): the trace
`et` must be proper; the Kempe closure of `ctu` and `gtu` with its even form removed must remove
every chromogram, and either meet the complement of a basis tree (`checkBasis`) or pass the
continuation `chk`. -/
def doBirkhoffCheck2 (h : ℕ) (checkBasis : Ctree → Bool) (et : Colseq) (ctu : Ctree) (gtu : Gtree)
    (chk : Ctree → Gtree → Bool) : Bool :=
  let ctr := ctreeOfTtail (etrace et)
  if c0 ∈ et then false else
  match kempeTreeClosure (h - 1) h ctu ctr gtu with
  | (ctu', ⟨gtr, gtu'⟩) => gtreeEmpty gtr && (checkBasis ctu' || chk ctu' gtu')

/-- **The second Birkhoff condition** (Gonthier's `Birkhoff_check2`): up to `n` times, pick a
common trace of the two sides with `ctreePickRev`, and check that removing it (and its Kempe
closure) from either side succeeds. -/
def birkhoffCheck2 (h : ℕ) (checkBasis : Ctree → Bool) :
    Ctree → Gtree → ℕ → Ctree → Gtree → Bool
  | _, _, 0, _, _ => false
  | ctu1, gtu1, n + 1, ctu2, gtu2 =>
    match ctreePickRev ctu1 ctu2 with
    | [] => false
    | e :: et =>
      doBirkhoffCheck2 h checkBasis (belast e et) ctu1 gtu1
          (birkhoffCheck2 h checkBasis ctu2 gtu2 n) &&
        doBirkhoffCheck2 h checkBasis et.reverse ctu2 gtu2
          (birkhoffCheck2 h checkBasis ctu1 gtu1 n)

/-- **The Birkhoff check** (Gonthier's `Birkhoff_check h m`): all configurations with a ring of
`h + 1` darts and more than `m` kernel faces are locally reducible. The evidence is a list `cps`
of cubic programs passing `birkhoffCheck1 h m` (the basis) and an iteration count `niter` such that
`birkhoffCheck2` succeeds from the initial colour and chromogram trees for traces of length `h`,
the basis check accepting a tree disjoint from the colouring tree of some basis program. -/
def BirkhoffCheck (h m : ℕ) : Prop :=
  ∃ (niter : ℕ) (cps : List Cprog), cps.all (birkhoffCheck1 h m) = true ∧
    birkhoffCheck2 h (fun t => (cps.map cpcolor).any (ctreeDisjoint t)) (ctreeInitTree h)
      (gtreeInitTree h) niter (ctreeInitTree h) (gtreeInitTree h) = true

/-- Gonthier's `Birkhoff2`. -/
theorem birkhoff2 : BirkhoffCheck 1 0 := ⟨1, [[]], by decide +kernel⟩

/-- Gonthier's `Birkhoff3`. -/
theorem birkhoff3 : BirkhoffCheck 2 0 := ⟨1, [[.y]], by decide +kernel⟩

/-- Gonthier's `Birkhoff4`. -/
theorem birkhoff4 : BirkhoffCheck 3 0 := ⟨4, [[.u], [.r 1, .u]], by decide +kernel⟩

/-- Gonthier's `Birkhoff5`. -/
theorem birkhoff5 : BirkhoffCheck 4 1 :=
  ⟨10, [[.u, .y], [.r 1, .u, .y], [.r 2, .u, .y], [.r 3, .u, .y], [.r 4, .u, .y],
    [.h, .r 4, .y, .y, .y]], by decide +kernel⟩

/-! ### Traces -/

lemma ctrace_belast {e : Color} {et : Colseq} (h : sumt (e :: et) = c0) :
    ctrace (belast e et) = e :: et := by
  have hb := belast_append_getLast e et
  set l := (e :: et).getLast (List.cons_ne_nil _ _)
  have hs : sumt (belast e et) + l = c0 := by
    rw [← h, ← hb, sumt_append]; simp
  unfold ctrace
  rw [(add_eq_zero_iff_eq _ _).mp hs]
  exact hb

lemma ctrace_reverse {e : Color} {et : Colseq} (h : sumt (e :: et) = c0) :
    ctrace et.reverse = (e :: et).reverse := by
  have hs : sumt et.reverse = e := by
    rw [sumt_eq_sum, List.sum_reverse, ← sumt_eq_sum]
    rw [sumt_cons] at h
    exact ((add_eq_zero_iff_eq _ _).mp h).symm
  unfold ctrace
  rw [hs, List.reverse_cons]

lemma length_belast {α : Type*} : ∀ (x : α) (s : List α), (belast x s).length = s.length
  | _, [] => rfl
  | _, y :: s => by simp [belast, length_belast y s]

namespace Hypermap

variable {G : Hypermap}

/-- A Kempe closed set of traces contains a trace exactly when it contains its permutations. -/
lemma kempeClosed_permt_iff {P : Colseq → Prop} (hP : KempeClosed P) (g : EdgePerm)
    (et : Colseq) : P (permt g et) ↔ P et := by
  refine ⟨fun h => ?_, fun h => (hP _ h).1 g⟩
  have := (hP _ h).1 g.inv
  rwa [permt_permt, show (fun c => g.inv (g c)) = id from funext (inv_permc g),
    List.map_id] at this

/-- The ring traces of the disk map of a ring only depend on the ring. -/
lemma ringTrace_snipd_congr (hpl : G.Planar) {r r' : List G.Dart} (e : r = r')
    (hr : G.SCycle G.rlink r) (hr' : G.SCycle G.rlink r') (et : Colseq) :
    (G.snipDisk hpl hr).RingTrace (G.snipdRing hpl hr) et ↔
      (G.snipDisk hpl hr').RingTrace (G.snipdRing hpl hr') et := by
  subst e; rfl

lemma length_of_ringTrace_snipd (hpl : G.Planar) {r : List G.Dart} (hr : G.SCycle G.rlink r)
    {et : Colseq} (h : (G.snipDisk hpl hr).RingTrace (G.snipdRing hpl hr) et) :
    et.length = r.length := by
  obtain ⟨k, -, rfl⟩ := h
  have := congrArg List.length (map_snipdRing G hpl hr)
  simp only [List.length_map] at this
  rw [length_trace, List.length_map, this]

/-- The second Birkhoff condition, given that every basis check produces a ring trace of the
disk missing from the tree it accepts, shows that a ring of `n' + 2` darts of a minimal
counterexample is not `m`-nontrivial (the induction of Gonthier's `Birkhoff_valid`). -/
theorem birkhoff_iter (hG : G.MinimalCounterExample) (n' m : ℕ) (chkb : Ctree → Bool)
    (hchkb : ∀ (r : List G.Dart) (hr : G.SCycle G.rlink r), r.length = n' + 2 →
      G.nontrivialRing m r → ∀ ctu, chkb ctu = true →
        ∃ et, (G.snipDisk hG.planar hr).RingTrace (G.snipdRing hG.planar hr) (ctrace et) ∧
          ctreeMem ctu (etrace et) = false) :
    ∀ (nm : ℕ) (r : List G.Dart) (hr : G.SCycle G.rlink r) (ctu1 : Ctree) (gtu1 : Gtree)
      (ctu2 : Ctree) (gtu2 : Gtree), r.length = n' + 2 → G.nontrivialRing m r →
      KempeValid n' (fun et => ¬ (G.snipDisk hG.planar hr).RingTrace (G.snipdRing hG.planar hr)
        et) ctu1 .empty .empty gtu1 →
      KempeValid n' (fun et => ¬ (G.snipDisk hG.planar (scycle_revRing hG.plain hr)).RingTrace
        (G.snipdRing hG.planar (scycle_revRing hG.plain hr)) et) ctu2 .empty .empty gtu2 →
      birkhoffCheck2 (n' + 1) chkb ctu1 gtu1 nm ctu2 gtu2 = true → False := by
  have geo := hG.toPlanarBridgelessPlainConnected
  have hpl := hG.planar
  intro nm
  induction nm with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hc; cases hc
  | succ nm ih =>
    intro r1 hr1 ctu1 gtu1 ctu2 gtu2 hlen1 hnt1 hv1 hv2 hcheck
    set hr2 := scycle_revRing hG.plain hr1
    set r2 := G.revRing r1
    have hlen2 : r2.length = n' + 2 := by simp [r2, revRing, hlen1]
    have hnt2 : G.nontrivialRing m r2 := nontrivial_revRing geo hr1 hnt1
    have hp1 := nontrivialRing_proper geo hr1 hnt1
    have hp2 := nontrivialRing_proper geo hr2 hnt2
    have closed1 := ring_disk_closed geo hpl hr1 hp1 hG.cubic
    have closed2 := ring_disk_closed geo hpl hr2 hp2 hG.cubic
    simp only [birkhoffCheck2] at hcheck
    split at hcheck
    · simp at hcheck
    next e et hpick =>
    have hsum : sumt (e :: et) = c0 := hpick ▸ sumt_ctree_pick_rev ctu1 ctu2
    have hlen : et.length = n' + 1 := by
      have := size_ctree_pick_rev ctu1 ctu2 hv2.proper
      rw [hpick] at this
      simpa using this
    rw [Bool.and_eq_true] at hcheck
    obtain ⟨hc1, hc2⟩ := hcheck
    apply hG.noncolorable
    refine colorable_from_ring geo hpl hr1 hp1 (e :: et) ?_ ?_
    · -- the disk side
      by_contra hT
      unfold doBirkhoffCheck2 at hc1
      by_cases h0 : c0 ∈ belast e et
      · simp only [h0, ↓reduceIte, Bool.false_eq_true] at hc1
      simp only [h0, ite_false] at hc1
      have h0' : c0 ∉ etrace (belast e et) := by
        unfold etrace; rw [mem_c0_permt]; exact h0
      have hv1' : KempeValid n' (fun et => ¬ (G.snipDisk hpl hr1).RingTrace
          (G.snipdRing hpl hr1) et) ctu1 (ctreeOfTtail (etrace (belast e et))) .empty gtu1 := by
        refine kempe_valid_restrict (fun et1 hm => ?_) hv1
        rw [ctree_of_ttail_mem h0'] at hm
        subst hm
        refine ⟨fun hRT => hT ?_, ?_⟩
        · unfold etrace at hRT
          rw [ctrace_permt, kempeClosed_permt_iff closed1, ctrace_belast hsum] at hRT
          exact hRT
        · unfold etrace permt; rw [List.length_map, length_belast, hlen]
      obtain ⟨hv3, -⟩ := kempeTreeClosure_correct n' _ (n' + 1) ctu1 _ gtu1 hv1'
      rw [show n' + 1 - 1 = n' from rfl] at hc1
      generalize kempeTreeClosure n' (n' + 1) ctu1 (ctreeOfTtail (etrace (belast e et))) gtu1 = res
        at hv3 hc1
      obtain ⟨ctu3, ⟨gtr3, gtu3⟩⟩ := res
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc1
      obtain ⟨hg, hc1 | hc1⟩ := hc1
      · obtain ⟨et1, hRT, hnm⟩ := hchkb r1 hr1 hlen1 hnt1 ctu3 hc1
        have hl1 : et1.length = n' + 1 := by
          have := length_of_ringTrace_snipd hpl hr1 hRT
          simpa [ctrace, hlen1] using this
        obtain ⟨et', hP, hP'⟩ := kempe_validP hv3 et1 hl1 hnm _ closed1 hRT
        exact hP hP'
      · rw [gtree_emptyP] at hg
        subst hg
        refine ih r2 hr2 ctu2 gtu2 ctu3 gtu3 hlen2 hnt2 hv2 ?_ hc1
        have e2 : G.revRing r2 = r1 := revRing_revRing hG.plain r1
        simpa only [ringTrace_snipd_congr hpl e2 _ hr1] using hv3
    · -- the remainder side, through the reversed ring
      by_contra hT
      unfold doBirkhoffCheck2 at hc2
      by_cases h0 : c0 ∈ et.reverse
      · simp only [h0, ↓reduceIte, Bool.false_eq_true] at hc2
      simp only [h0, ite_false] at hc2
      have h0' : c0 ∉ etrace et.reverse := by
        unfold etrace; rw [mem_c0_permt]; exact h0
      have hv2' : KempeValid n' (fun et => ¬ (G.snipDisk hpl hr2).RingTrace
          (G.snipdRing hpl hr2) et) ctu2 (ctreeOfTtail (etrace et.reverse)) .empty gtu2 := by
        refine kempe_valid_restrict (fun et1 hm => ?_) hv2
        rw [ctree_of_ttail_mem h0'] at hm
        subst hm
        refine ⟨fun hRT => hT ?_, ?_⟩
        · unfold etrace at hRT
          rw [ctrace_permt, kempeClosed_permt_iff closed2, ctrace_reverse hsum] at hRT
          exact hRT
        · unfold etrace permt; rw [List.length_map, List.length_reverse, hlen]
      obtain ⟨hv3, -⟩ := kempeTreeClosure_correct n' _ (n' + 1) ctu2 _ gtu2 hv2'
      rw [show n' + 1 - 1 = n' from rfl] at hc2
      generalize kempeTreeClosure n' (n' + 1) ctu2 (ctreeOfTtail (etrace et.reverse)) gtu2 = res
        at hv3 hc2
      obtain ⟨ctu3, ⟨gtr3, gtu3⟩⟩ := res
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc2
      obtain ⟨hg, hc2 | hc2⟩ := hc2
      · obtain ⟨et1, hRT, hnm⟩ := hchkb r2 hr2 hlen2 hnt2 ctu3 hc2
        have hl1 : et1.length = n' + 1 := by
          have := length_of_ringTrace_snipd hpl hr2 hRT
          simpa [ctrace, hlen2] using this
        obtain ⟨et', hP, hP'⟩ := kempe_validP hv3 et1 hl1 hnm _ closed2 hRT
        exact hP hP'
      · rw [gtree_emptyP] at hg
        subst hg
        exact ih r1 hr1 ctu1 gtu1 ctu3 gtu3 hlen1 hnt1 hv1 hv3 hc2

/-! ### The basis configurations -/

/-- Classes of the equivalence generated by `r` meeting one of two disjoint closed sets. -/
lemma nComp_or {α : Type*} [Finite α] {r : α → α → Prop} {A B : α → Prop}
    (hB : RelClosed r B) (hdisj : ∀ x, A x → ¬ B x) :
    nComp r (fun x => A x ∨ B x) = nComp r A + nComp r B := by
  classical
  let PA : Quotient (Relation.EqvGen.setoid r) → Prop := fun q => ∃ x, A x ∧ Quotient.mk _ x = q
  let PB : Quotient (Relation.EqvGen.setoid r) → Prop := fun q => ∃ x, B x ∧ Quotient.mk _ x = q
  have hd : Disjoint PA PB := by
    rw [Pi.disjoint_iff]
    intro q
    rw [Prop.disjoint_iff]
    rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    exact hdisj x hx ((hB.eqvGen (Quotient.exact hxy)).1 hy)
  let _ : Fintype (Quotient (Relation.EqvGen.setoid r)) := Fintype.ofFinite _
  unfold nComp
  have e : Nat.card {q // ∃ x, (A x ∨ B x) ∧ Quotient.mk (Relation.EqvGen.setoid r) x = q} =
      Nat.card {q // PA q ∨ PB q} := Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  · rw [e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_or_disjoint _ _ hd]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

/-- The faces of `G` meeting the remainder map of a ring are those of the ring and those outside
its disk. -/
lemma mem_outer_snipr_iff (hpl : G.Planar) {r : List G.Dart} (hr : G.SCycle G.rlink r)
    (x : G.Dart) : x ∈ G.outer (G.snipr hpl hr) ↔ G.fband r x ∨ G.diskFC r x := by
  constructor
  · rintro ⟨y, ⟨yr, rfl⟩, hxy⟩
    by_cases hF : G.fband r x
    · exact Or.inl hF
    refine Or.inr ⟨fun hN => ?_, hF⟩
    have hdF : G.diskF r x := ⟨hN, hF⟩
    have hdFy : G.diskF r (G.snipr hpl hr yr) := by
      obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
      rw [← hn]
      clear hn
      induction n with
      | zero => exact hdF
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (diskF_face _).mpr ih
    exact yr.2 ⟨hdFy.1, fun hm => hdFy.2 ⟨_, hm, Equiv.Perm.SameCycle.refl _ _⟩⟩
  · rintro (⟨y, hy, hxy⟩ | hFC)
    · exact ⟨y, ⟨⟨y, fun h => h.2 hy⟩, rfl⟩, hxy⟩
    · exact ⟨x, ⟨⟨x, fun h => hFC.1 h.1⟩, rfl⟩, Equiv.Perm.SameCycle.refl _ _⟩

/-- Gluing a small configuration with a ring of `h + 1` darts to the disk of a nontrivial ring of
a minimal counterexample gives a smaller map, hence a colouring: some ring trace of the disk is,
reversed and rotated, a ring trace of the configuration (the colouring argument of Gonthier's
`Birkhoff_valid`). -/
theorem exists_ringTrace_sew (hG : G.MinimalCounterExample) (n m : ℕ)
    (hlt : ∀ r' : List G.Dart, G.SCycle G.rlink r' → r'.length ≤ n → ¬ G.nontrivialRing 0 r')
    {r : List G.Dart} (hr : G.SCycle G.rlink r) (hlen : r.length = n + 1)
    (hnt : G.nontrivialRing m r) {Gr : Hypermap} {bGr : List Gr.Dart}
    (hcyc : UCycle (fun x y => Gr.node x = y) bGr) (hplain : Gr.Plain) (hqc : Gr.Quasicubic bGr)
    (hplanar : Gr.Planar) (hbr : Gr.Bridgeless) (hsz : bGr.length = n + 1)
    (hcard : Fintype.card Gr.Dart + 1 < 6 * m + 4 * n) :
    ∃ et, (G.snipDisk hG.planar hr).RingTrace (G.snipdRing hG.planar hr) et ∧
      Gr.RingTrace bGr (et.reverse.rotate 1) := by
  have hpl := hG.planar
  have geo := hG.toPlanarBridgelessPlainConnected
  have hcycd := scycle_snipdRing G hpl hr
  have hlend : (G.snipdRing hpl hr).length = r.length := by
    have := congrArg List.length (map_snipdRing G hpl hr)
    simpa using this
  have hszd : (G.snipdRing hpl hr).length = bGr.length := by rw [hlend, hlen, hsz]
  have ppG2 := sew_map_patch hcycd hcyc hszd
  have ppGd := snip_patch G hpl hr
  obtain ⟨plainGd, plainGrr⟩ := (plain_patch ppGd).mp hG.plain
  obtain ⟨cubicGd, cubicGrr⟩ := (cubic_patch ppGd).mp hG.cubic
  have plainG2 := (plain_patch ppG2).mpr ⟨plainGd, hplain⟩
  have cubicG2 := (cubic_patch ppG2).mpr ⟨cubicGd, hqc⟩
  have planarG2 := (planar_patch ppG2).mpr ⟨planar_snipd G hpl hr, hplanar⟩
  have bridgelessG2 : (sewMap hcycd hcyc hszd).Bridgeless := by
    refine bridgeless_patch ppG2 (patch_bridgeless ppGd hG.bridgeless).1 hbr ?_
    by_contra hc
    obtain ⟨r1, hr1, hnt1, hlt1⟩ := ring_disk_chord geo hpl hr hnt hc
    exact hlt r1 hr1 (by omega) hnt1
  -- the remainder map of `r` is larger than the configuration
  have hcardlt : Fintype.card Gr.Dart < @Fintype.card _ (G.snipRem hpl hr).instFintype := by
    have hlenr : (G.sniprRing hpl hr).length = n + 1 := by
      have := congrArg List.length (map_sniprRing G hpl hr)
      simpa [hlen] using this
    have hne : Nonempty (G.snipRem hpl hr).Dart := by
      cases h : G.sniprRing hpl hr with
      | nil => rw [h] at hlenr; simp at hlenr
      | cons y _ => exact ⟨y⟩
    have hq : (G.snipRem hpl hr).UcyclePlainQuasicubicConnected (G.sniprRing hpl hr) :=
      { plain := plainGrr
        quasicubic := cubicGrr
        ucycle := ucycle_sniprRing G hpl hr
        connected := patch_connected_r ppGd geo.connected hne }
    have heul := (quasicubic_Euler hq).mp (planar_snipr G hpl hr)
    have hne' : G.sniprRing hpl hr ≠ [] := by
      intro h; rw [h] at hlenr; simp at hlenr
    rw [show (if G.sniprRing hpl hr = [] then 0 else 1) = 1 from by simp [hne'], hlenr,
      numOrbits_facePerm_eq] at heul
    have hF : (G.snipRem hpl hr).fcard (fun _ => True) = r.length + G.fcard (G.diskFC r) := by
      rw [patch_fcard_face_r ppGd, ← fcard_fband_of_simple hr.2]
      unfold fcard
      rw [← nComp_or]
      · exact nComp_congr fun x => mem_outer_snipr_iff hpl hr x
      · intro x y hxy; subst hxy; exact (diskFC_face x).symm
      · exact fun x h1 h2 => h2.2 h1
    have hF' : (G.snipRem hpl hr).fcard (fun _ => True) =
        nComp (fun u v => (G.snipRem hpl hr).face u = v) fun _ => True := rfl
    have hm := hnt.2
    omega
  have hcardG2 : @Fintype.card _ (sewMap hcycd hcyc hszd).instFintype < Fintype.card G.Dart := by
    have c1 := card_patch ppG2
    have c2 := card_patch ppGd
    omega
  have colG2 := hG.minimal _
    { planar := planarG2, bridgeless := bridgelessG2, plain := plainG2,
      precubic := precubic_of_cubic cubicG2 } hcardG2
  exact (colorable_patch ppG2).mp colG2

lemma evenTrace_etrace (et : Colseq) : evenTrace (etrace et) = true := by
  rw [evenTrace, ttail_etrace]; exact even_etail et

/-- A basis program whose colouring tree is disjoint from `ctu` yields a ring trace of the disk
of a nontrivial ring whose even form is missing from `ctu` (Gonthier's `chkbP`, in the proof of
`Birkhoff_valid`), given the ring-trace membership of the colouring tree of the program. -/
theorem exists_ringTrace_basis (hG : G.MinimalCounterExample) (n m : ℕ)
    (hlt : ∀ r' : List G.Dart, G.SCycle G.rlink r' → r'.length ≤ n → ¬ G.nontrivialRing 0 r')
    {r : List G.Dart} (hr : G.SCycle G.rlink r) (hlen : r.length = n + 1)
    (hnt : G.nontrivialRing m r) (cp : Cprog) (hcp : birkhoffCheck1 n m cp = true)
    (hcol : ∀ et, evenTrace et = true →
      (cpmap cp).map.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) (sumt et :: et) →
      ctreeMem (cpcolor cp) et = true)
    (ctu : Ctree) (hd : ctreeDisjoint ctu (cpcolor cp) = true) :
    ∃ et, (G.snipDisk hG.planar hr).RingTrace (G.snipdRing hG.planar hr) (ctrace et) ∧
      ctreeMem ctu (etrace et) = false := by
  simp only [birkhoffCheck1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcp
  obtain ⟨⟨hcub, hcard⟩, hsz⟩ := hcp
  set c := (cpmap cp).map.cpring (cpmap cp).pt with hc
  have hL : c.length = n + 1 := by rw [hc, size_ring_cpmap_of_cubic hcub, hsz]
  set bGr := c.reverse.rotate (c.length - 1) with hbGr
  have hcyc : UCycle (fun x y => (cpmap cp).map.node x = y) bGr :=
    (uCycle_rotate _ _ _).mpr ((cpmap cp).map.ucycle_rev_cpring (cpmap cp).pt)
  have hqc : (cpmap cp).map.Quasicubic bGr := fun x hx =>
    cpmap_cubic hcub x (fun h => hx (List.mem_rotate.mpr h))
  obtain ⟨et, hdisk, hrem⟩ := exists_ringTrace_sew hG n m hlt hr hlen hnt hcyc
    (cpmap_plain hcub) hqc (cpmap_planar hcub) (cpmap_bridgeless hcub)
    (by rw [hbGr, List.length_rotate, List.length_reverse, hL])
    (by rw [card_cpmap]; omega)
  obtain ⟨k, hk, hX⟩ := hrem
  set T := trace (c.map k) with hT
  have hTlen : T.length = c.length := by rw [hT, length_trace, List.length_map]
  have hX' : et.reverse.rotate 1 = T.reverse := by
    rw [hX, hbGr, List.map_rotate, List.map_reverse, trace_rot, trace_rev, List.rotate_rotate,
      show 1 + (c.length - 1) = (trace (c.map k)).reverse.length by
        rw [List.length_reverse, length_trace, List.length_map]; omega,
      List.rotate_length]
  have hetlen : et.length = n + 1 := by
    have := congrArg List.length hX'
    rw [List.length_rotate, List.length_reverse, List.length_reverse, hTlen, hL] at this
    exact this
  obtain ⟨et', e, rfl⟩ : ∃ et' e, et = et' ++ [e] := by
    rcases List.eq_nil_or_concat et with h | ⟨L, b, h⟩
    · rw [h] at hetlen; simp at hetlen
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  have hTe : T = e :: et' := by
    have h1 : (et' ++ [e]).reverse.rotate 1 = (e :: et').reverse := by
      simp [List.rotate_cons_succ]
    rw [h1] at hX'
    exact List.reverse_injective hX'.symm
  have hsum : sumt et' = e := by
    have h := sumt_trace (c.map k)
    rw [← hT, hTe, sumt_cons] at h
    exact ((add_eq_zero_iff_eq _ _).mp h).symm
  refine ⟨et', ?_, ?_⟩
  · unfold ctrace; rw [hsum]; exact hdisk
  · refine ctree_mem_disjoint hd (hcol _ (evenTrace_etrace et') ⟨_, hk.comp
      (permc_injective (etracePerm et')), ?_⟩)
    have hm : c.map (⇑(etracePerm et') ∘ k) = permt (etracePerm et') (c.map k) := by
      simp [permt, List.map_map]
    rw [hm, trace_permt, ← hT, hTe, etrace, sumt_permt, hsum]
    rfl

/-- The ring-trace membership of the colouring trees of cubic programs (the direction of
Gonthier's `ctree_mem_cpcolor` used by the Birkhoff check). -/
def CpcolorComplete : Prop :=
  ∀ (cp : Cprog) (et : Colseq), cubicProg cp = true → evenTrace et = true →
    (cpmap cp).map.RingTrace ((cpmap cp).map.cpring (cpmap cp).pt) (sumt et :: et) →
      ctreeMem (cpcolor cp) et = true

/-- Gonthier's `Birkhoff_valid`: if a minimal counterexample has no `0`-nontrivial ring of at
most `n' + 1` darts and the Birkhoff check holds for `n' + 1` and `m`, then it has no
`m`-nontrivial ring of `n' + 2` darts. -/
theorem birkhoff_valid (hcol : CpcolorComplete) (hG : G.MinimalCounterExample) (n' m : ℕ)
    (hlt : ∀ r : List G.Dart, G.SCycle G.rlink r → r.length ≤ n' + 1 → ¬ G.nontrivialRing 0 r)
    (hbk : BirkhoffCheck (n' + 1) m) {r : List G.Dart} (hr : G.SCycle G.rlink r)
    (hlen : r.length = n' + 2) : ¬ G.nontrivialRing m r := by
  obtain ⟨niter, cps, h1, h2⟩ := hbk
  intro hnt
  refine birkhoff_iter hG n' m _ ?_ niter r hr _ _ _ _ hlen hnt (kempe_valid_init n' _)
    (kempe_valid_init n' _) h2
  intro r' hr' hlen' hnt' ctu hchk
  rw [List.any_eq_true] at hchk
  obtain ⟨t, ht, hd⟩ := hchk
  obtain ⟨cp, hcp, rfl⟩ := List.mem_map.mp ht
  have hcp1 : birkhoffCheck1 (n' + 1) m cp = true := List.all_eq_true.mp h1 cp hcp
  have hcub : cubicProg cp = true := by
    simp only [birkhoffCheck1, Bool.and_eq_true] at hcp1; exact hcp1.1.1
  exact exists_ringTrace_basis hG (n' + 1) m hlt hr' hlen' hnt' cp hcp1
    (fun et he hRT => hcol cp et hcub he hRT) ctu hd

/-- **Birkhoff's theorem** (Gonthier's `Birkhoff`), given the ring-trace membership of the
colouring trees of cubic programs. -/
theorem birkhoffProperty_of (hcol : CpcolorComplete) (hG : G.MinimalCounterExample) :
    ∀ r : List G.Dart, r.length ≤ 5 → G.SCycle G.rlink r →
      ¬ G.nontrivialRing (if r.length = 5 then 1 else 0) r := by
  have geo := hG.toPlanarBridgelessPlainConnected
  suffices H : ∀ n ≤ 5, ∀ r : List G.Dart, r.length ≤ n → G.SCycle G.rlink r →
      ¬ G.nontrivialRing (if r.length = 5 then 1 else 0) r from
    fun r hr => H 5 le_rfl r hr
  intro n
  induction n with
  | zero =>
    intro _ r hr _ hnt
    have := nontrivialRing_proper geo ‹_› hnt
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hr)] at this
    exact this
  | succ n ih =>
    intro hn r hr hcyc
    rcases Nat.lt_or_ge r.length (n + 1) with h | h
    · exact ih (by omega) r (by omega) hcyc
    have hlen : r.length = n + 1 := by omega
    have hlt : ∀ r' : List G.Dart, G.SCycle G.rlink r' → r'.length ≤ n →
        ¬ G.nontrivialRing 0 r' := by
      intro r' hr' hl'
      have := ih (by omega) r' hl' hr'
      have h5 : r'.length ≠ 5 := by omega
      simpa only [h5, ↓reduceIte] using this
    match n, hn, hlen, hlt with
    | 0, _, hlen, _ =>
      intro hnt
      have := nontrivialRing_proper geo hcyc hnt
      match r, hlen, this with
      | [_], _, hp => exact hp
    | 1, _, hlen, hlt =>
      rw [show (if r.length = 5 then 1 else 0) = 0 by simp [hlen]]
      exact birkhoff_valid hcol hG 0 0 hlt birkhoff2 hcyc hlen
    | 2, _, hlen, hlt =>
      rw [show (if r.length = 5 then 1 else 0) = 0 by simp [hlen]]
      exact birkhoff_valid hcol hG 1 0 hlt birkhoff3 hcyc hlen
    | 3, _, hlen, hlt =>
      rw [show (if r.length = 5 then 1 else 0) = 0 by simp [hlen]]
      exact birkhoff_valid hcol hG 2 0 hlt birkhoff4 hcyc hlen
    | 4, _, hlen, hlt =>
      rw [show (if r.length = 5 then 1 else 0) = 1 by simp [hlen]]
      exact birkhoff_valid hcol hG 3 1 hlt birkhoff5 hcyc hlen

/-- The colouring trees of cubic programs contain the traces of their ring colourings. -/
theorem cpcolorComplete : CpcolorComplete := fun _ _ hcp he hr =>
  ctree_mem_cpcolor_of_ringTrace hcp he hr

/-- **Birkhoff's theorem** (Gonthier's `Birkhoff`): a minimal counterexample has no
`0`-nontrivial ring of at most four darts and no `1`-nontrivial ring of five darts. -/
theorem MinimalCounterExample.birkhoffProperty (hG : G.MinimalCounterExample) :
    ∀ r : List G.Dart, r.length ≤ 5 → G.SCycle G.rlink r →
      ¬ G.nontrivialRing (if r.length = 5 then 1 else 0) r :=
  birkhoffProperty_of cpcolorComplete hG

end Hypermap

end MetaMathlibExt.FourColor
