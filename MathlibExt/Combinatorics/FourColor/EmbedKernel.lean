/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/embed.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.EmbedPatch
public import MathlibExt.Combinatorics.FourColor.Birkhoff

/-!
# Preembeddings of kernels into minimal counterexamples

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`embed.v`).

For an embeddable configuration `Gc` with ring `rc` and a preembedding `h` of the kernel of `rc`
into a minimal counterexample `Gm`, this file contains the first half of `embed.v`:

* `embed_functor`: `h` commutes with `edge` on the darts `x` of the kernel with `edge x` in the
  kernel, by an induction on the size of the disk of a face-simple `rlink` cycle of the kernel;
* `chordless_perimeter`, `adj_kernel_min`, `adj_kernel_max`: the perimeter of the kernel;
* `trivial_homRing`, `rlink_of_homRing`: rings of the kernel whose image bounds no face, or at
  most five darts (by Birkhoff's theorem), are images of `rlink` cycles;
* `embed_full`: `h` maps edges of the kernel to edges only.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

/-! ### Lists -/

/-- A chain ending with `b` stays a chain when `b` is replaced by a `b'` with the same
predecessors. -/
theorem isChain_snoc_congr {α : Type*} {R : α → α → Prop} {a b b' : α}
    (hb : ∀ c, R c b → R c b') : ∀ l : List α, List.IsChain R (a :: (l ++ [b])) →
      List.IsChain R (a :: (l ++ [b']))
  | [], h => by
    rw [List.nil_append, List.isChain_pair] at h ⊢
    exact hb _ h
  | c :: l, h => by
    rw [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, isChain_snoc_congr hb l h.2⟩

/-- Any list splits at its first entry satisfying `P`. -/
theorem exists_split_first {α : Type*} (P : α → Prop) :
    ∀ l : List α, ∃ s t, l = s ++ t ∧ (∀ z ∈ s, ¬ P z) ∧ ∀ c t', t = c :: t' → P c
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | a :: l => by
    by_cases ha : P a
    · exact ⟨[], a :: l, rfl, by simp, fun c t' e => by cases e; exact ha⟩
    · obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_first P l
      refine ⟨a :: s, t, rfl, fun z hz => ?_, ht⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ha
      · exact hs z hz

/-- If `s ++ c :: t = l₁ ++ a :: l₂` and `a ∉ s`, then `s` is contained in `l₁` and `c` in
`l₁ ++ [a]`. -/
theorem split_prefix {α : Type*} {s t l₁ l₂ : List α} {a c : α}
    (h : s ++ c :: t = l₁ ++ a :: l₂) (ha : a ∉ s) :
    (∀ z ∈ s, z ∈ l₁) ∧ c ∈ l₁ ++ [a] := by
  rcases List.append_eq_append_iff.1 h with ⟨a', rfl, e⟩ | ⟨c', rfl, e⟩
  · refine ⟨fun z hz => List.mem_append_left _ hz, ?_⟩
    rcases a' with _ | ⟨d, a'⟩
    · cases e
      simp
    · cases e
      simp
  · rcases c' with _ | ⟨d, c'⟩
    · cases e
      simp
    · cases e
      simp at ha

section Disks

variable {G : Hypermap} {r : List G.Dart}

theorem diskF_of_cface {x y : G.Dart} (hx : G.diskF r x) (h : G.cface x y) : G.diskF r y :=
  mem_of_cface_of_face_closed (A := {z | G.diskF r z}) (fun z => diskF_face z) h hx

theorem diskN_of_cnode {x y : G.Dart} (hx : G.diskN r x) (h : G.cnode x y) : G.diskN r y :=
  cast (Equiv.Perm.SameCycle.eq_of_invariant (σ := G.nodePerm) (fun z => G.diskN r z)
    (fun z => propext (diskN_node z)) h) hx

theorem kernel_of_cface {p : List G.Dart} {x y : G.Dart} (hx : G.kernel p x) (h : G.cface x y) :
    G.kernel p y :=
  mem_of_cface_of_face_closed (A := {z | G.kernel p z}) (fun z => G.kernel_face p z) h hx

/-- One `rlink` step from the disk of `r` to a dart off the face band of `r` stays in the face
interior of the disk. -/
theorem diskF_of_rlink {y z : G.Dart} (hy : G.diskN r y) (h : G.rlink y z)
    (hz : ¬ G.fband r z) : G.diskF r z := by
  have h1 : G.cface (G.face (G.edge y)) z := cface_face_left.2 h
  refine diskF_of_cface ⟨?_, fun hf => hz ((fband_of_cface h1).1 hf)⟩ h1
  rw [← diskN_node, G.node_face_edge]
  exact hy

theorem diskN_of_rlink_diskF {w z : G.Dart} (h : G.rlink w z) (hz : G.diskF r z) :
    G.diskN r w := by
  have h1 : G.cface z (G.face (G.edge w)) := cface_symm (cface_face_left.2 h)
  have := (diskF_of_cface hz h1).1
  rwa [← diskN_node, G.node_face_edge] at this

/-- An `rlink` path out of the disk of `r` that avoids the face band of `r` stays in the face
interior of the disk. -/
theorem diskF_of_chain : ∀ (y : G.Dart) (l : List G.Dart), G.diskN r y →
    List.IsChain G.rlink (y :: l) → (∀ z ∈ l, ¬ G.fband r z) → ∀ z ∈ l, G.diskF r z
  | _, [], _, _, _ => by simp
  | y, z :: l, hy, hc, hl => by
    rw [List.isChain_cons_cons] at hc
    have hz := diskF_of_rlink hy hc.1 (hl z List.mem_cons_self)
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hz
    · exact diskF_of_chain z l hz.1 hc.2 (fun w hw => hl w (List.mem_cons_of_mem _ hw)) t ht

/-- An `rlink` path into the disk of `r` whose darts after the first avoid the face band of `r`
starts in the disk. -/
theorem diskN_head_of_chain : ∀ (w a : G.Dart) (l : List G.Dart),
    List.IsChain G.rlink (w :: (l ++ [a])) → (∀ z ∈ l ++ [a], ¬ G.fband r z) → G.diskN r a →
      G.diskN r w
  | w, a, [], hc, hl, ha => by
    rw [List.nil_append, List.isChain_pair] at hc
    exact diskN_of_rlink_diskF hc ⟨ha, hl a (by simp)⟩
  | w, a, b :: l, hc, hl, ha => by
    rw [List.cons_append, List.isChain_cons_cons] at hc
    have hb := diskN_head_of_chain b a l hc.2 (fun z hz => hl z (List.mem_cons_of_mem _ hz)) ha
    exact diskN_of_rlink_diskF hc.1 ⟨hb, hl b List.mem_cons_self⟩

/-- The disk of a ring `q` is contained in the disk of a ring `r` when the darts of `q` are in
the disk of `r`, and every dart of both disks that lies on `r` lies on `q`. -/
theorem diskN_subset_of {q : List G.Dart} (hpl : G.Planar) (hq : G.SCycle G.rlink q)
    (hr : G.SCycle G.rlink r) (h1 : ∀ z ∈ q, G.diskN r z)
    (h2 : ∀ a, G.diskN r a → G.diskN q a → a ∉ q → a ∉ r) :
    ∀ t, G.diskN q t → G.diskN r t := by
  rintro t ⟨z, hz, hzt⟩
  have e : G.node (G.nodePerm.symm z) = z := by
    rw [nodePerm_symm_apply, G.node_face_edge]
  suffices ∀ a, Relation.ReflTransGen (G.dlink q) (G.nodePerm.symm z) a →
      G.diskN r a ∧ G.diskN q a from (this t hzt).1
  intro a ha
  induction ha with
  | refl =>
    refine ⟨?_, ?_⟩
    · rw [← diskN_node, e]
      exact h1 z hz
    · rw [← diskN_node, e]
      exact mem_diskN_of_mem hz
  | @tail b c _ hbc ih =>
    obtain ⟨hrb, hqb⟩ := ih
    obtain ⟨hbq, hcl⟩ := hbc
    rcases hcl with e' | e'
    · subst e'
      exact ⟨(diskN_node _).1 hrb, (diskN_node _).1 hqb⟩
    · subst e'
      have key : ∀ s : List G.Dart, G.SCycle G.rlink s → G.diskN s b → b ∉ s →
          G.diskN s (G.face b) := by
        intro s hs hsb hbs
        have hE : G.diskE s (G.node (G.face b)) := by
          rw [← diskE_edge hpl hs, G.edge_node_face]
          exact ⟨hsb, hbs⟩
        rw [← diskN_node]
        exact hE.1
      exact ⟨key r hr hrb (h2 _ hrb hqb hbq), key q hq hqb hbq⟩

open Classical in
theorem card_diskN_lt {q : List G.Dart} (hsub : ∀ t, G.diskN q t → G.diskN r t) {x : G.Dart}
    (hx : G.diskN r x) (hx' : ¬ G.diskN q x) :
    (Finset.univ.filter (G.diskN q)).card < (Finset.univ.filter (G.diskN r)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun e => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact hsub t ht
  · have : x ∈ Finset.univ.filter (G.diskN r) := by simpa using hx
    rw [← e] at this
    exact hx' (by simpa using this)

theorem scycle_rotate {e : G.Dart → G.Dart → Prop} {p : List G.Dart} (n : ℕ) :
    G.SCycle e (p.rotate n) ↔ G.SCycle e p := by
  have he : ((p.rotate n : List G.Dart) : Cycle G.Dart) = (p : Cycle G.Dart) :=
    Cycle.coe_eq_coe.mpr (List.IsRotated.forall p n)
  unfold SCycle
  rw [simple_rotate, cyclePath_iff_cycle_chain, cyclePath_iff_cycle_chain, he]

theorem simple_concat_iff {x : G.Dart} {p : List G.Dart} :
    G.Simple (p ++ [x]) ↔ G.Simple (x :: p) := by
  rw [← simple_rotate (x :: p) 1, List.rotate_cons_succ, List.rotate_zero]

end Disks

theorem properRing_of_scycle {G : Hypermap} (hb : G.Bridgeless) {a : G.Dart} :
    ∀ {s : List G.Dart}, G.SCycle G.rlink (a :: s) → (∀ b, s = [b] → G.edge a ≠ b) →
      G.properRing (a :: s)
  | [], hs, _ => by
    have := hs.1
    simp only [CyclePath, List.cons_append, List.nil_append, List.isChain_pair] at this
    exact absurd (cface_symm this) (hb a)
  | [b], _, h2 => h2 b rfl
  | _ :: _ :: _, _, _ => trivial

/-- The geometry of an embeddable configuration. -/
theorem Embeddable.geo {G : Hypermap} {r : List G.Dart} (he : G.Embeddable r) :
    G.PlanarBridgelessPlainConnected :=
  { planar := he.planar, bridgeless := he.bridgeless, plain := he.plain,
    connected := he.connected }

/-! ### `embed_functor` -/

section EmbedFunctor

variable {Gm Gc : Hypermap} {rc : List Gc.Dart} {h : Gc.Dart → Gm.Dart}

open Classical in
/-- The disk induction of Gonthier's `embed_functor`: there is no face-simple `rlink` cycle
`x :: p` of the kernel with `x` off `edgeCentral h`, `p` in `edgeCentral h`, and its disk in the
kernel. -/
theorem embed_functor_disk (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
    (hpre : Preembedding {x | Gc.kernel rc x} h) :
    ∀ n : ℕ, ∀ x p, (Finset.univ.filter (Gc.diskN (x :: p))).card < n →
      x ∉ edgeCentral h → Gc.SCycle Gc.rlink (x :: p) → (∀ y ∈ p, y ∈ edgeCentral h) →
      (∀ y, Gc.diskN (x :: p) y → Gc.kernel rc y) → False := by
  intro n
  induction n with
  | zero => intro x p hn; omega
  | succ n ih =>
  intro x p hn hcx hsc hp hac
  have e2c := he.plain.edge_edge
  have hcE := edgeCentral_edge h he.plain hm.plain
  have hF : ∀ y, Gc.kernel rc y → h (Gc.face y) = Gm.face (h y) := fun y hy => hpre.face y hy
  have hpl : Gc.Planar := he.planar
  have dNx : Gc.diskN (x :: p) x := mem_diskN_of_mem List.mem_cons_self
  have dNnx : Gc.diskN (x :: p) (Gc.node x) := (diskN_node x).2 dNx
  have dNnnx : Gc.diskN (x :: p) (Gc.node (Gc.node x)) := (diskN_node _).2 dNnx
  have hcyc : List.IsChain Gc.rlink (x :: (p ++ [x])) := hsc.1
  have hsimp : Gc.Simple (x :: p) := hsc.2
  have hxk : Gc.kernel rc x := hac x dNx
  have hxbc : x ∉ rc := not_mem_of_kernel hxk
  obtain ⟨n3x, x'nx⟩ := he.quasicubic x hxbc
  have hxF : ¬ Gc.fband p x := ((simple_cons x p).1 hsimp).1
  set enx := Gc.edge (Gc.node x) with henx
  have enxFx : Gc.cface enx x := by
    have := Gc.cface_face enx
    rwa [henx, Gc.face_edge_node] at this
  set p1 := p ++ [enx] with hp1
  have xRp1 : List.IsChain Gc.rlink (x :: p1) :=
    isChain_snoc_congr (fun c hc => (rlink_of_cface_right (cface_symm enxFx)).1 hc) p hcyc
  have Up1 : Gc.Simple p1 := by
    rw [hp1, Simple, List.pairwise_append]
    refine ⟨((simple_cons x p).1 hsimp).2, List.pairwise_singleton _ _, fun a ha b hb hab => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hxF ⟨a, ha, cface_symm (cface_trans hab enxFx)⟩
  have enx_np : enx ∉ p := fun h' => hxF ⟨enx, h', cface_symm enxFx⟩
  by_cases hcnx : Gc.node x ∈ edgeCentral h
  · have hcnx' : h (Gc.edge (Gc.node x)) = Gm.edge (h (Gc.node x)) := hcnx
    by_cases hcnnx : Gc.node (Gc.node x) ∈ edgeCentral h
    · -- all three darts of the node of `x` commute with `edge`: so does `x`
      have hcnnx' : h (Gc.edge (Gc.node (Gc.node x))) = Gm.edge (h (Gc.node (Gc.node x))) :=
        hcnnx
      apply hcx
      have hk : ∀ y, Gc.kernel rc y → h y = Gm.face (h (Gc.edge (Gc.node y))) := by
        intro y hy
        have hk' : Gc.kernel rc (Gc.edge (Gc.node y)) := by
          rw [← kernel_face, Gc.face_edge_node]
          exact hy
        rw [← hF _ hk', Gc.face_edge_node]
      have hxe : h x = Gm.face (Gm.edge (h (Gc.node x))) := by rw [hk x hxk, ← hcnx']
      have hae : h (Gc.node x) = Gm.face (Gm.edge (h (Gc.node (Gc.node x)))) := by
        rw [hk _ (hac _ dNnx), ← hcnnx']
      have hbe : h (Gc.node (Gc.node x)) = Gm.face (h (Gc.edge x)) := by
        rw [hk _ (hac _ dNnnx), n3x]
      have e1 : Gm.node (Gm.node (Gm.node (h x))) = Gm.edge (h (Gc.edge x)) := by
        rw [hxe, Gm.node_face_edge, hae, Gm.node_face_edge, hbe, hm.plain.node_face]
      rw [hm.cubic.node_node_node] at e1
      change h (Gc.edge x) = Gm.edge (h x)
      rw [e1, hm.plain.edge_edge]
    · -- cut along the chord `edge (node (node x))`
      set ennx := Gc.edge (Gc.node (Gc.node x)) with hennx
      have ennxF : Gc.cface ennx (Gc.node x) := by
        have := Gc.cface_face ennx
        rwa [hennx, Gc.face_edge_node] at this
      have e_ennx : Gc.edge ennx = Gc.node (Gc.node x) := e2c _
      have hnnx : Gc.node (Gc.node x) = Gc.face (Gc.edge x) := by
        apply Gc.node_injective
        rw [n3x, Gc.node_face_edge]
      obtain ⟨s, t, hst, hs, ht⟩ := exists_split_first (fun z => Gc.cface ennx z) p1
      have hsub_s : s.Sublist p1 := by
        rw [hst]
        exact List.sublist_append_left s t
      have ennxRp1 : List.IsChain Gc.rlink (ennx :: p1) := by
        refine List.IsChain.imp_head (fun {z} hz => ?_) xRp1
        change Gc.cface (Gc.edge ennx) z
        rw [e_ennx, hnnx]
        exact cface_face_left.2 hz
      have URq : Gc.SCycle Gc.rlink (ennx :: s) := by
        refine ⟨?_, (simple_cons _ _).2 ⟨fun ⟨z, hz, hz'⟩ => hs z hz hz',
          List.Pairwise.sublist hsub_s Up1⟩⟩
        change List.IsChain Gc.rlink (ennx :: (s ++ [ennx]))
        rcases t with _ | ⟨c, t'⟩
        · rw [List.append_nil] at hst
          rw [← hst]
          have e : ennx :: (p1 ++ [ennx]) = (ennx :: p) ++ enx :: [ennx] := by simp [hp1]
          rw [e, List.isChain_split]
          refine ⟨by simpa [hp1] using ennxRp1, ?_⟩
          rw [List.isChain_pair]
          change Gc.cface (Gc.edge enx) ennx
          rw [henx, e2c]
          exact cface_symm ennxF
        · have hc := ht c t' rfl
          have h' := ennxRp1
          rw [hst, List.isChain_cons_split] at h'
          exact isChain_snoc_congr (fun d hd => (rlink_of_cface_right (cface_symm hc)).1 hd)
            s h'.1
      have p1_hc : ∀ z ∈ p1, z ∈ edgeCentral h := by
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hp z hz
        · rw [List.mem_singleton.1 hz]
          exact (hcE _).2 hcnx
      have hpq : Gc.properRing (ennx :: s) := properRing_of_scycle he.bridgeless URq
        fun b hb e => hcnnx (by
          rw [← e_ennx, e]
          exact p1_hc b (hsub_s.subset (by rw [hb]; exact List.mem_singleton_self b)))
      have dNq'x : ¬ Gc.diskN (ennx :: s) x := by
        have := diskN_edge_ring he.geo URq hpq List.mem_cons_self
        rwa [e_ennx, diskN_node, diskN_node] at this
      have hnnx_ne : Gc.node (Gc.node x) ≠ x := fun e => x'nx (by
        have := n3x
        rw [e] at this
        exact this)
      have dE_nnx : Gc.diskE (x :: p) (Gc.node (Gc.node x)) := by
        refine ⟨dNnnx, fun hm' => ?_⟩
        rcases List.mem_cons.1 hm' with e | e
        · exact hnnx_ne e
        · exact hcnnx (hp _ e)
      have dN_ennx : Gc.diskN (x :: p) ennx := ((diskE_edge hpl hsc _).2 dE_nnx).1
      have h1 : ∀ z ∈ ennx :: s, Gc.diskN (x :: p) z := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact dN_ennx
        · rcases List.mem_append.1 (hsub_s.subset hz) with hzp | hze
          · exact mem_diskN_of_mem (List.mem_cons_of_mem _ hzp)
          · rw [List.mem_singleton.1 hze] at hz ⊢
            have ht0 : t = [] := by
              rcases List.append_eq_append_iff.1 hst.symm with ⟨a', hpa, -⟩ | ⟨c', hsc', hct⟩
              · exact absurd (by rw [hpa]; exact List.mem_append_left _ hz) enx_np
              · rcases c' with _ | ⟨d, c''⟩
                · rw [hsc', List.append_nil] at hz
                  exact absurd hz enx_np
                · have := congrArg List.length hct
                  simp only [List.length_cons, List.length_append, List.length_nil] at this
                  exact List.eq_nil_of_length_eq_zero (by omega)
            have hnxp : Gc.node x ∉ p := fun hnp => by
              rw [ht0, List.append_nil] at hst
              exact hs _ (by rw [← hst]; exact List.mem_append_left _ hnp) ennxF
            have dE_nx : Gc.diskE (x :: p) (Gc.node x) := ⟨dNnx, fun hm' => by
              rcases List.mem_cons.1 hm' with e | e
              · exact x'nx e
              · exact hnxp e⟩
            exact ((diskE_edge hpl hsc _).2 dE_nx).1
      have h2 : ∀ a, Gc.diskN (x :: p) a → Gc.diskN (ennx :: s) a → a ∉ ennx :: s →
          a ∉ x :: p := by
        intro a _ hqa haq haxp
        rcases List.mem_cons.1 haxp with rfl | hap
        · exact dNq'x hqa
        obtain ⟨pa, pb, hpab⟩ := List.append_of_mem hap
        have has : a ∉ s := fun h' => haq (List.mem_cons_of_mem _ h')
        have hp1' : s ++ t = pa ++ a :: (pb ++ [enx]) := by
          rw [← hst, hp1, hpab]
          simp
        rcases t with _ | ⟨c, t'⟩
        · exact has (by rw [List.append_nil] at hp1'; rw [hp1']; simp)
        obtain ⟨hs_pa, hc_pa⟩ := split_prefix hp1' has
        have hqF : ∀ w ∈ ennx :: s, ∃ u ∈ pa ++ [a], Gc.cface w u := by
          intro w hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact ⟨c, hc_pa, ht c t' rfl⟩
          · exact ⟨w, List.mem_append_left _ (hs_pa w hw), Gc.cface_refl w⟩
        have hsim : Gc.Simple ((pa ++ [a]) ++ (pb ++ [x])) := by
          have := simple_concat_iff.2 hsimp
          rw [hpab] at this
          simpa using this
        have hnb : ∀ z ∈ pb ++ [x], ¬ Gc.fband (ennx :: s) z := by
          rintro z hz ⟨w, hw, hzw⟩
          obtain ⟨u, hu, hwu⟩ := hqF w hw
          exact (List.pairwise_append.1 hsim).2.2 u hu z hz (cface_symm (cface_trans hzw hwu))
        have hch : List.IsChain Gc.rlink (a :: (pb ++ [x])) := by
          refine hcyc.suffix ⟨x :: pa, ?_⟩
          rw [hpab]
          simp
        exact dNq'x (diskF_of_chain a (pb ++ [x]) hqa hch hnb x (by simp)).1
      have hsub := diskN_subset_of hpl URq hsc h1 h2
      have hlt := card_diskN_lt hsub dNx dNq'x
      exact ih ennx s (by omega) (fun hc => hcnnx ((hcE _).1 hc)) URq
        (fun y hy => p1_hc y (hsub_s.subset hy)) (fun y hy => hac y (hsub y hy))
  · -- cut along the edge path from `edge (node x)` given by the preembedding
    have hnxp : Gc.node x ∉ x :: p := fun hm' => by
      rcases List.mem_cons.1 hm' with e | e
      · exact x'nx e
      · exact hcnx (hp _ e)
    have dNenx : Gc.diskN (x :: p) enx := ((diskE_edge hpl hsc _).2 ⟨dNnx, hnxp⟩).1
    have keenx : Gc.kernel rc (Gc.edge enx) := by
      rw [henx, e2c]
      exact hac _ dNnx
    obtain ⟨q1, ⟨enxRq1, Lq1, ntq1⟩, Uq1, q1_ac⟩ :=
      hpre.simple_path (fun y => Gc.kernel_face rc y) enx enx keenx (hac _ dNenx)
    obtain ⟨s, t, hst, hs, ht⟩ := exists_split_first (fun z => Gc.fband p1 z) q1
    rcases t with _ | ⟨b, t'⟩
    · exfalso
      rw [List.append_nil] at hst
      have hlast : (enx :: q1).getLast (List.cons_ne_nil _ _) ∈ q1 := by
        rw [List.getLast_cons ntq1]
        exact List.getLast_mem _
      exact hs _ (hst ▸ hlast) ⟨enx, by simp [hp1], Lq1⟩
    obtain ⟨y, hy, hby⟩ := ht b t' rfl
    obtain ⟨p2, p3, hp23⟩ := List.append_of_mem hy
    have Upq2 : ∀ z ∈ p1, ∀ w ∈ s, ¬ Gc.cface z w := fun z hz w hw hzw =>
      hs w hw ⟨z, hz, cface_symm hzw⟩
    have hl3 : (y :: p3).getLast? = some enx := by
      have : (p2 ++ y :: p3).getLast? = (p ++ [enx]).getLast? := by rw [← hp23, hp1]
      simpa [List.getLast?_append_cons] using this
    have hd3 : (y :: p3).dropLast ++ [enx] = y :: p3 := List.dropLast_append_getLast? enx hl3
    have hp_dec : p = p2 ++ (y :: p3).dropLast := by
      have := congrArg List.dropLast hp23
      rw [hp1, List.dropLast_concat, List.dropLast_append_cons] at this
      exact this
    have hq1 : List.IsChain Gc.rlink (enx :: (s ++ b :: t')) := by
      rw [← hst]
      exact enxRq1
    have hsq1 : s.Sublist q1 := by
      rw [hst]
      exact List.sublist_append_left _ _
    have hyp1 : (y :: p3).Sublist p1 := by
      rw [hp23]
      exact List.sublist_append_right _ _
    have hq3x : (s ++ (y :: p3).dropLast) ++ [enx] = s ++ y :: p3 := by
      rw [List.append_assoc, hd3]
    have URq : Gc.SCycle Gc.rlink (enx :: (s ++ (y :: p3).dropLast)) := by
      refine ⟨?_, ?_⟩
      · change List.IsChain Gc.rlink (enx :: ((s ++ (y :: p3).dropLast) ++ [enx]))
        rw [hq3x, List.isChain_cons_split]
        refine ⟨?_, ?_⟩
        · have h' := hq1
          rw [List.isChain_cons_split] at h'
          exact isChain_snoc_congr (fun d hd => (rlink_of_cface_right hby).1 hd) s h'.1
        · exact xRp1.suffix ⟨x :: p2, by rw [hp23]; simp⟩
      · rw [← simple_concat_iff, hq3x, Simple, List.pairwise_append]
        exact ⟨List.Pairwise.sublist hsq1 Uq1, List.Pairwise.sublist hyp1 Up1,
          fun z hz w hw hzw => Upq2 w (hyp1.subset hw) z hz (cface_symm hzw)⟩
    have q3_hc : ∀ z ∈ s ++ (y :: p3).dropLast, z ∈ edgeCentral h := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (q1_ac z (hsq1.subset hz)).2
      · exact hp z (by rw [hp_dec]; exact List.mem_append_right _ hz)
    have hpq : Gc.properRing (enx :: (s ++ (y :: p3).dropLast)) :=
      properRing_of_scycle he.bridgeless URq fun b hb e => hcnx (by
        rw [← e2c (Gc.node x), ← henx, e]
        exact q3_hc b (by rw [hb]; exact List.mem_singleton_self b))
    have dNq'x : ¬ Gc.diskN (enx :: (s ++ (y :: p3).dropLast)) x := by
      have := diskN_edge_ring he.geo URq hpq List.mem_cons_self
      rwa [henx, e2c, diskN_node] at this
    have hsF : ∀ w ∈ s, ¬ Gc.fband (x :: p) w := by
      rintro w hw ⟨u, hu, hwu⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs w hw ⟨enx, by simp [hp1], cface_trans hwu (cface_symm enxFx)⟩
      · exact hs w hw ⟨u, List.mem_append_left _ hu, hwu⟩
    have h1 : ∀ z ∈ enx :: (s ++ (y :: p3).dropLast), Gc.diskN (x :: p) z := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact dNenx
      rcases List.mem_append.1 hz with hz | hz
      · exact (diskF_of_chain enx s dNenx (hq1.prefix ⟨b :: t', rfl⟩) hsF z hz).1
      · refine mem_diskN_of_mem (List.mem_cons_of_mem _ ?_)
        rw [hp_dec]
        exact List.mem_append_right _ hz
    have h2 : ∀ a, Gc.diskN (x :: p) a → Gc.diskN (enx :: (s ++ (y :: p3).dropLast)) a →
        a ∉ enx :: (s ++ (y :: p3).dropLast) → a ∉ x :: p := by
      intro a _ hqa haq haxp
      rcases List.mem_cons.1 haxp with rfl | hap
      · exact dNq'x hqa
      rw [hp_dec] at hap
      rcases List.mem_append.1 hap with hap | hap
      swap
      · exact haq (List.mem_cons_of_mem _ (List.mem_append_right _ hap))
      obtain ⟨pa, pb, hpab⟩ := List.append_of_mem hap
      have Uqp2 : ∀ z ∈ p2, ¬ Gc.fband (enx :: (s ++ (y :: p3).dropLast)) z := by
        have hcross : ∀ z ∈ p2, ∀ u ∈ y :: p3, ¬ Gc.cface z u := by
          have := Up1
          rw [hp23, Simple, List.pairwise_append] at this
          exact this.2.2
        rintro z hz ⟨u, hu, hzu⟩
        have hzp1 : z ∈ p1 := by rw [hp23]; exact List.mem_append_left _ hz
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hcross z hz _ (by rw [← hd3]; simp) hzu
        rcases List.mem_append.1 hu with hu | hu
        · exact Upq2 z hzp1 u hu hzu
        · exact hcross z hz u (List.dropLast_subset _ hu) hzu
      have hch : List.IsChain Gc.rlink (x :: (pa ++ [a])) := by
        refine xRp1.prefix ⟨pb ++ y :: p3, ?_⟩
        rw [hp23, hpab]
        simp
      exact dNq'x (diskN_head_of_chain x a pa hch (fun z hz => Uqp2 z (by
        rw [hpab]
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ hz
        · rw [List.mem_singleton.1 hz]
          simp)) hqa)
    have hsub := diskN_subset_of hpl URq hsc h1 h2
    have hlt := card_diskN_lt hsub dNx dNq'x
    exact ih enx _ (by omega) (fun hc => hcnx ((hcE _).1 hc)) URq q3_hc
      (fun y hy => hac y (hsub y hy))

/-- The ring step of Gonthier's `embed_functor`: there is no face-simple `rlink` cycle `x :: p`
of the kernel with `x` off `edgeCentral h` and `p` in `edgeCentral h`. -/
theorem embed_functor_ring (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
    (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart} {p : List Gc.Dart}
    (hx : Gc.kernel rc x) (hcx : x ∉ edgeCentral h) (hsc : Gc.SCycle Gc.rlink (x :: p))
    (hp : ∀ y ∈ p, Gc.kernel rc y ∧ y ∈ edgeCentral h) : False := by
  classical
  have hcE := edgeCentral_edge h he.plain hm.plain
  have hxp_ac : ∀ y ∈ x :: p, Gc.kernel rc y := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact (hp y hy).1
  have hrcF : ∀ z ∈ rc, ¬ Gc.fband (x :: p) z := by
    rintro z hz ⟨t, ht, hzt⟩
    exact hxp_ac t ht ⟨z, hz, cface_symm hzt⟩
  by_cases hdF : ∀ z ∈ rc, ¬ Gc.diskF (x :: p) z
  · refine embed_functor_disk hm he hpre _ x p (Nat.lt_succ_self _) hcx hsc
      (fun y hy => (hp y hy).2) fun y hy => ?_
    by_cases hyF : Gc.fband (x :: p) y
    · obtain ⟨z, hz, hyz⟩ := hyF
      exact kernel_of_cface (hxp_ac z hz) (cface_symm hyz)
    · rintro ⟨z, hz, hyz⟩
      exact hdF z hz (diskF_of_cface ⟨hy, hyF⟩ hyz)
  · push Not at hdF
    obtain ⟨z0, hz0, hdz0⟩ := hdF
    have e_rr : Gc.revRing ((x :: p).rotate 1) = Gc.edge x :: Gc.revRing p := by
      simp [revRing, List.rotate_cons_succ]
    have hsc1 : Gc.SCycle Gc.rlink ((x :: p).rotate 1) := (scycle_rotate 1).2 hsc
    have hscr : Gc.SCycle Gc.rlink (Gc.edge x :: Gc.revRing p) := by
      rw [← e_rr]
      exact scycle_revRing he.plain hsc1
    have hprop : Gc.properRing ((x :: p).rotate 1) := by
      rw [properRing_rotate he.plain]
      refine properRing_of_scycle he.bridgeless hsc fun b hb e => hcx ((hcE x).1 ?_)
      rw [e]
      exact (hp b (by rw [hb]; exact List.mem_singleton_self b)).2
    refine embed_functor_disk hm he hpre _ (Gc.edge x) (Gc.revRing p) (Nat.lt_succ_self _)
      (fun hc => hcx ((hcE x).1 hc)) hscr ?_ ?_
    · intro y hy
      rw [mem_revRing he.plain] at hy
      exact (hcE y).1 (hp _ hy).2
    · intro y hy
      rw [← e_rr, diskN_revRing he.geo hsc1 hprop, diskN_rotate] at hy
      rintro ⟨z, hz, hyz⟩
      have hzF : Gc.diskF (x :: p) z :=
        ⟨diskN_of_cnode hdz0.1
          ((sameCycle_iff_mem_of_cyclePath (σ := Gc.nodePerm) he.ucycle.1 hz0 z).2 hz),
          hrcF z hz⟩
      exact hy (diskF_of_cface hzF (cface_symm hyz)).1

/-- Gonthier's `embed_functor`: a preembedding of the kernel of an embeddable configuration into
a minimal counterexample commutes with `edge` on the darts `x` of the kernel with `edge x` in the
kernel. -/
theorem embed_functor (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
    (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart} (hx : Gc.kernel rc x)
    (hex : Gc.kernel rc (Gc.edge x)) : h (Gc.edge x) = Gm.edge (h x) := by
  by_contra hcx
  obtain ⟨p, ⟨xRp, Lp, ntp⟩, Up, p_ac⟩ :=
    hpre.simple_path (fun y => Gc.kernel_face rc y) x x hex hx
  obtain ⟨p', y, rfl⟩ : ∃ p' y, p = p' ++ [y] :=
    ⟨p.dropLast, p.getLast ntp, (List.dropLast_append_getLast ntp).symm⟩
  have hyx : Gc.cface y x := by simpa using Lp
  rw [Simple, List.pairwise_append] at Up
  refine embed_functor_ring hm he hpre hx hcx
    ⟨isChain_snoc_congr (fun c hc => (rlink_of_cface_right hyx).1 hc) p' xRp,
      (simple_cons x p').2 ⟨fun ⟨t, ht, hxt⟩ => Up.2.2 t ht y (List.mem_singleton_self y)
        (cface_trans (cface_symm hxt) (cface_symm hyx)), Up.1⟩⟩
    fun z hz => p_ac z (List.mem_append_left _ hz)

end EmbedFunctor

/-! ### Faces of the preembedding -/

section Faces

variable {Gm Gc : Hypermap} {rc : List Gc.Dart} {h : Gc.Dart → Gm.Dart}
  (hpre : Preembedding {x | Gc.kernel rc x} h)
include hpre

theorem preembedding_iterate_face (n : ℕ) {x : Gc.Dart} (hx : Gc.kernel rc x) :
    h (Gc.face^[n] x) = Gm.face^[n] (h x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih ((Gc.kernel_face rc x).2 hx), hpre.face x hx]

/-- Gonthier's `cface_ac_h`. -/
theorem cface_preembedding {x y : Gc.Dart} (hx : Gc.kernel rc x) (hxy : Gc.cface x y) :
    Gm.cface (h x) (h y) := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 hxy
  rw [preembedding_iterate_face hpre n hx]
  exact Gm.cface_face_iterate _ n

/-- Gonthier's `cface_h_ac`. -/
theorem exists_cface_preembedding {x : Gc.Dart} {u : Gm.Dart} (hx : Gc.kernel rc x)
    (hxu : Gm.cface (h x) u) : ∃ y, Gc.cface x y ∧ h y = u := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 hxu
  exact ⟨_, Gc.cface_face_iterate x n, preembedding_iterate_face hpre n hx⟩

/-- Gonthier's `cface_inj_embed`: the preembedding is injective on each face of the kernel. -/
theorem cface_inj_preembedding {x y : Gc.Dart} (hx : Gc.kernel rc x) (hxy : Gc.cface x y)
    (e : h x = h y) : x = y := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 hxy
  rw [preembedding_iterate_face hpre n hx] at e
  have hdvd : Gc.arity x ∣ n := by
    rw [← hpre.arity x hx]
    exact Function.IsPeriodicPt.minimalPeriod_dvd e.symm
  obtain ⟨k, rfl⟩ := hdvd
  exact ((Function.isPeriodicPt_minimalPeriod Gc.face x).mul_const k).eq.symm

end Faces

/-! ### The ring of an embeddable configuration -/

section Ring

variable {Gc : Hypermap} {rc : List Gc.Dart} (he : Gc.Embeddable rc)
include he

theorem ring_node_mem_iff (x : Gc.Dart) : Gc.node x ∈ rc ↔ x ∈ rc :=
  apply_mem_iff_of_closed Gc.nodePerm (P := (· ∈ rc)) (fun _ h => he.ucycle.1.apply_mem h) x

theorem ring_face_mem_iff (x : Gc.Dart) : Gc.face x ∈ rc ↔ Gc.edge x ∈ rc := by
  rw [← ring_node_mem_iff he, he.plain.node_face]

/-- Gonthier's `edge_perimeter`: no edge has both ends on the ring. -/
theorem edge_perimeter (x : Gc.Dart) : x ∉ rc ∨ Gc.edge x ∉ rc := by
  by_contra hc
  push Not at hc
  obtain ⟨hx, hex⟩ := hc
  have hfx : Gc.face x ∈ rc := (ring_face_mem_iff he x).2 hex
  have e : Gc.face x = x := he.simple.eq_of_cface hfx hx (cface_symm (Gc.cface_face x))
  have h1 : Gc.arity x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.2 e
  have := (he.ring_arity x hx).1
  omega

theorem edge_not_mem_ring {x : Gc.Dart} (hx : x ∈ rc) : Gc.edge x ∉ rc :=
  (edge_perimeter he x).resolve_left (not_not.2 hx)

end Ring

theorem card_cface (G : Hypermap) (x : G.Dart) : Nat.card {y // G.cface x y} = G.arity x := by
  classical
  unfold cface
  rw [card_sameCycle_eq G.facePerm x (G.faceOrbit x).toFinset
    (List.mem_toFinset.2 (mem_faceOrbit.2 (G.cface_refl x)))
    (fun a => by
      simp only [List.mem_toFinset, mem_faceOrbit, facePerm_apply]
      exact cface_face_right)
    (fun a ha => mem_faceOrbit.1 (List.mem_toFinset.1 ha)),
    List.toFinset_card_of_nodup (nodup_faceOrbit x), length_faceOrbit]

theorem card_split {α : Type*} [Finite α] (A B : α → Prop) :
    Nat.card {z // A z} = Nat.card {z // A z ∧ B z} + Nat.card {z // A z ∧ ¬ B z} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_filter_add_card_filter_not (p := B) (s := Finset.univ.filter A),
    Finset.filter_filter, Finset.filter_filter]

/-! ### The perimeter of the kernel is chordless -/

section Chordless

variable {Gc : Hypermap} {rc : List Gc.Dart} (he : Gc.Embeddable rc)

/-- A disk of a node-closed list `r` is contained in `r`. -/
theorem mem_of_diskN_of_node_closed {G : Hypermap} {r : List G.Dart}
    (hr : ∀ y, G.node y ∈ r ↔ y ∈ r) {z : G.Dart} (hz : G.diskN r z) : z ∈ r := by
  obtain ⟨y, hy, hpath⟩ := hz
  have hy' : G.nodePerm.symm y ∈ r := by
    rw [← hr, nodePerm_symm_apply, G.node_face_edge]
    exact hy
  rcases Relation.ReflTransGen.cases_head hpath with e | ⟨c, hc, -⟩
  · exact e ▸ hy'
  · exact absurd hy' hc.1

include he

theorem scycle_reverse_ring : Gc.SCycle Gc.rlink rc.reverse := by
  refine ⟨?_, he.simple.reverse⟩
  rw [cyclePath_reverse]
  refine cyclePath_imp (fun a b hab => ?_) he.ucycle.1
  subst hab
  change Gc.cface (Gc.edge (Gc.node a)) a
  have := Gc.cface_face (Gc.edge (Gc.node a))
  rwa [Gc.face_edge_node] at this

omit he in
theorem revRing_reverse : Gc.revRing rc.reverse = rc.map Gc.edge := by
  simp [revRing]

theorem scycle_edge_ring : Gc.SCycle Gc.rlink (rc.map Gc.edge) := by
  rw [← revRing_reverse]
  exact scycle_revRing he.plain (scycle_reverse_ring he)

theorem fband_edge_ring (y : Gc.Dart) : Gc.fband (rc.map Gc.edge) y ↔ Gc.fband rc y := by
  rw [← revRing_reverse, fband_revRing he.plain (scycle_reverse_ring he), fband_reverse]

theorem properRing_edge_ring (hne : rc ≠ []) : Gc.properRing (rc.map Gc.edge) := by
  obtain ⟨x1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine properRing_of_scycle he.bridgeless (scycle_edge_ring he) fun b hb e => ?_
  rcases rest with _ | ⟨x2, _ | ⟨x3, rest⟩⟩
  · simp at hb
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
    rw [he.plain.edge_edge, ← hb] at e
    apply edge_not_mem_ring he (List.mem_cons_self : x1 ∈ x1 :: [x2])
    rw [e, he.plain.edge_edge]
    simp
  · simp at hb

theorem properRing_reverse_ring (hne : rc ≠ []) : Gc.properRing rc.reverse := by
  rw [← properRing_revRing he.plain, revRing_reverse]
  exact properRing_edge_ring he hne

theorem not_mem_of_diskN_edge_ring (hne : rc ≠ []) {y : Gc.Dart}
    (hy : Gc.diskN (rc.map Gc.edge) y) : y ∉ rc := by
  rw [← revRing_reverse, diskN_revRing he.geo (scycle_reverse_ring he)
    (properRing_reverse_ring he hne)] at hy
  exact fun h => hy (mem_diskN_of_mem (List.mem_reverse.2 h))

theorem mem_map_edge_iff' (x : Gc.Dart) : x ∈ rc.map Gc.edge ↔ Gc.edge x ∈ rc := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [he.plain.edge_edge]
  · exact fun h => ⟨_, h, he.plain.edge_edge x⟩

/-- The core of Gonthier's `nt_dFerc`: a proper ring with all darts but the first on the edge
image of `rc` and its disk off `rc` has a nonempty face interior. -/
theorem exists_diskF_of_edge_ring : ∀ n (p : List Gc.Dart), p.length < n →
    Gc.SCycle Gc.rlink p → Gc.properRing p → (∀ y ∈ p.tail, y ∈ rc.map Gc.edge) →
    (∀ y, Gc.diskN p y → y ∉ rc) → ∃ y, Gc.diskF p y := by
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
  intro p hlen hsc hpr hpe hbc
  by_contra hdF
  push Not at hdF
  rcases p with _ | ⟨x, p1⟩
  · exact hpr.elim
  have e2c := he.plain.edge_edge
  have hpl : Gc.Planar := he.planar
  have hcyc : List.IsChain Gc.rlink (x :: (p1 ++ [x])) := hsc.1
  have hnd : (x :: p1).Nodup := hsc.2.nodup
  have px : x ∈ x :: p1 := List.mem_cons_self
  have dNx : Gc.diskN (x :: p1) x := mem_diskN_of_mem px
  have dNnx : Gc.diskN (x :: p1) (Gc.node x) := (diskN_node x).2 dNx
  obtain ⟨n3x, x'nx⟩ := he.quasicubic x (hbc x dNx)
  have hnnx : Gc.node (Gc.node x) = Gc.face (Gc.edge x) := by
    apply Gc.node_injective
    rw [n3x, Gc.node_face_edge]
  set efex := Gc.edge (Gc.face (Gc.edge x)) with hefex
  have f_efex : Gc.face efex = Gc.node x := by
    apply Gc.node_injective
    rw [hefex, Gc.node_face_edge, hnnx]
  have efexF : Gc.cface efex (Gc.node x) := by
    have := Gc.cface_face efex
    rwa [f_efex] at this
  have dNfex : Gc.diskN (x :: p1) (Gc.face (Gc.edge x)) := by
    rw [← diskN_node, Gc.node_face_edge]
    exact dNx
  have hnext := cyclePath_rel_next hnd hsc.1 x px
  have hnxx : ¬ Gc.cface (Gc.node x) x := fun h1 => he.bridgeless _
    (cface_face_right.1 (by rwa [Gc.face_edge_node]))
  have hsub_chord : ∀ {c : Gc.Dart} (q : List Gc.Dart), Gc.diskE (x :: p1) c →
      Gc.fband (x :: p1) c → Gc.fband (x :: p1) (Gc.edge c) → Gc.chordRing (x :: p1) c = c :: q →
      (∀ y ∈ q, y ∈ p1) → q.length < p1.length → False := by
    intro c q dEc hFc hFec eq hq hql
    obtain ⟨z, hz⟩ := ih (c :: q) (by simp at hlen ⊢; omega)
      (eq ▸ scycle_chordRing he.bridgeless hsc hFc hFec)
      (eq ▸ properRing_chordRing he.geo hsc dEc hFc hFec)
      (fun y hy => hpe y (hq y hy))
      (fun y hy => hbc y ((diskN_chordRing he.geo hsc hpr dEc hFc hFec y).1 (eq ▸ hy)).1)
    exact hdF z ((diskF_chordRing he.geo hsc hpr dEc hFc hFec z).1 (eq ▸ hz)).1
  by_cases dEefex : Gc.diskE (x :: p1) efex
  · have pFefex : Gc.fband (x :: p1) efex := by
      by_contra hF
      refine hdF (Gc.node x) ⟨dNnx, fun hf => hF ?_⟩
      rwa [← f_efex, fband_face] at hf
    have pFeefex : Gc.fband (x :: p1) (Gc.edge efex) := by
      refine ⟨(x :: p1).next x px, List.next_mem _ _ _, ?_⟩
      rw [hefex, e2c]
      exact cface_face_left.2 hnext
    obtain ⟨y, hyp, hyF, hy⟩ : ∃ y, y ∈ x :: p1 ∧ Gc.cface efex y ∧
        Gc.fproj (x :: p1) efex = y :=
      ⟨_, (fproj_spec pFefex).1, (fproj_spec pFefex).2, rfl⟩
    have hyx : y ≠ x := by
      intro e
      rw [e] at hyF
      exact hnxx (cface_trans (cface_symm efexF) hyF)
    have hyp1 : y ∈ p1 := (List.mem_cons.1 hyp).resolve_left hyx
    obtain ⟨p2, p3, hp23⟩ := List.append_of_mem hyp1
    have hp1ne : p1 ≠ [] := List.ne_nil_of_mem hyp1
    have hz : Gc.fproj (x :: p1) (Gc.edge efex) = p1.head hp1ne := by
      have hzp : p1.head hp1ne ∈ x :: p1 := List.mem_cons_of_mem _ (List.head_mem _)
      rw [← fproj_of_mem hsc.2 hzp]
      apply fproj_cface
      rw [hefex, e2c]
      refine cface_face_left.2 ?_
      obtain ⟨z, p1', rfl⟩ := List.exists_cons_of_ne_nil hp1ne
      rw [List.cons_append, List.isChain_cons_cons] at hcyc
      exact hcyc.1
    have Dp2 : Gc.chordRing (x :: p1) efex = efex :: p2 := by
      rw [chordRing, hz, hy]
      congr 1
      have hzm : p1.head hp1ne ∈ x :: p1 := List.mem_cons_of_mem _ (List.head_mem _)
      rw [← arc_rotate hnd hzm 1, List.rotate_cons_succ, List.rotate_zero]
      have hnd' : (p1 ++ [x]).Nodup := by
        have := (List.nodup_rotate (n := 1)).2 hnd
        rwa [List.rotate_cons_succ, List.rotate_zero] at this
      subst hp23
      rcases p2 with _ | ⟨z, p2'⟩
      · simp [arc]
      · have es : (z :: p2' ++ y :: p3) ++ [x] = z :: p2' ++ y :: (p3 ++ [x]) := by simp
        rw [es] at hnd' ⊢
        simpa using left_arc hnd'
    exact hsub_chord p2 dEefex pFefex pFeefex Dp2
      (fun z hz => by rw [hp23]; exact List.mem_append_left _ hz)
      (by rw [hp23]; simp)
  · have pfex : Gc.face (Gc.edge x) ∈ x :: p1 := by
      by_contra hn
      exact dEefex ((diskE_edge hpl hsc _).2 ⟨dNfex, hn⟩)
    rcases p1 with _ | ⟨fex, p2⟩
    · exact hpr.elim
    have hfex : Gc.face (Gc.edge x) = fex := by
      have h' := hcyc
      rw [List.cons_append, List.isChain_cons_cons] at h'
      exact hsc.2.eq_of_cface pfex (List.mem_cons_of_mem _ List.mem_cons_self)
        (cface_face_left.2 h'.1)
    have hefex' : efex = Gc.edge fex := by rw [hefex, hfex]
    have rc_efex : efex ∈ rc := by
      rw [hefex', ← mem_map_edge_iff' he]
      exact hpe fex List.mem_cons_self
    set enx := Gc.edge (Gc.node x) with henx
    have enxF : Gc.cface enx x := by
      have := Gc.cface_face enx
      rwa [henx, Gc.face_edge_node] at this
    have pFenx : Gc.fband (x :: fex :: p2) enx := ⟨x, px, enxF⟩
    rcases p2 with _ | ⟨z, p3⟩
    · exfalso
      have h' : Gc.rlink fex x := by
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hcyc
        exact hcyc.2.1
      have h'' : Gc.cface efex x := by rw [hefex']; exact h'
      exact hnxx (cface_trans (cface_symm efexF) h'')
    have hrz : Gc.rlink fex z := by
      simp only [List.cons_append, List.isChain_cons_cons] at hcyc
      exact hcyc.2.1
    have nxFz : Gc.cface (Gc.node x) z := by
      have h'' : Gc.cface efex z := by rw [hefex']; exact hrz
      exact cface_trans (cface_symm efexF) h''
    have pFeenx : Gc.fband (x :: fex :: z :: p3) (Gc.edge enx) := by
      refine ⟨z, by simp, ?_⟩
      rw [henx, e2c]
      exact nxFz
    have hnxp : Gc.node x ∉ x :: fex :: z :: p3 := by
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact x'nx e
      have hfn : Gc.face (Gc.node x) ∈ rc := by
        rw [ring_face_mem_iff he, ← mem_map_edge_iff' he]
        exact hpe _ hm
      have e1 : Gc.face (Gc.node x) = efex :=
        he.simple.eq_of_cface hfn rc_efex
          (cface_trans (cface_symm (Gc.cface_face _)) (cface_symm efexF))
      have hper : Function.IsPeriodicPt Gc.face 2 efex := by
        change Gc.face (Gc.face efex) = efex
        rw [f_efex, e1]
      have h1 := hper.minimalPeriod_le (by norm_num)
      have h2 := (he.ring_arity efex rc_efex).1
      unfold arity at h2
      omega
    have dEenx : Gc.diskE (x :: fex :: z :: p3) enx := (diskE_edge hpl hsc _).2 ⟨dNnx, hnxp⟩
    have Dp2 : Gc.chordRing (x :: fex :: z :: p3) enx = enx :: z :: p3 := by
      have hz1 : Gc.fproj (x :: fex :: z :: p3) (Gc.edge enx) = z := by
        rw [fproj_cface _ (show Gc.cface (Gc.edge enx) z by rw [henx, e2c]; exact nxFz),
          fproj_of_mem hsc.2 (by simp)]
      have hz2 : Gc.fproj (x :: fex :: z :: p3) enx = x := by
        rw [fproj_cface _ enxF, fproj_of_mem hsc.2 px]
      rw [chordRing, hz1, hz2]
      have := right_arc (x := x) (s1 := [fex]) (y := z) (s2 := p3) (by simpa using hnd)
      simpa using this
    exact hsub_chord (z :: p3) dEenx pFenx pFeenx Dp2 (fun w hw => List.mem_cons_of_mem _ hw)
      (by simp)

theorem exists_diskF_chordRing (hne : rc ≠ []) {x : Gc.Dart} (hx : Gc.fband (rc.map Gc.edge) x)
    (hex : Gc.fband (rc.map Gc.edge) (Gc.edge x)) (dEx : Gc.diskE (rc.map Gc.edge) x) :
    ∃ y, Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) y :=
  exists_diskF_of_edge_ring he _ _ (Nat.lt_succ_self _)
    (scycle_chordRing he.bridgeless (scycle_edge_ring he) hx hex)
    (properRing_chordRing he.geo (scycle_edge_ring he) dEx hx hex)
    (fun y hy => by
      simp only [chordRing, List.tail_cons, arc] at hy
      exact List.mem_rotate.1 (List.mem_of_mem_take hy))
    fun y hy => not_mem_of_diskN_edge_ring he hne ((diskN_chordRing he.geo (scycle_edge_ring he)
      (properRing_edge_ring he hne) dEx hx hex y).1 hy).1

variable {Gm : Hypermap} {h : Gc.Dart → Gm.Dart}

/-- Gonthier's `dFerc_ac`: the face interior of a chord ring of the edge image of the ring is the
kernel. -/
theorem diskF_chordRing_iff_kernel (hpre : Preembedding {x | Gc.kernel rc x} h) (hne : rc ≠ [])
    {x : Gc.Dart} (hx : Gc.fband (rc.map Gc.edge) x)
    (hex : Gc.fband (rc.map Gc.edge) (Gc.edge x)) (dEx : Gc.diskE (rc.map Gc.edge) x)
    (z : Gc.Dart) : Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) z ↔ Gc.kernel rc z := by
  have URerc := scycle_edge_ring he
  have hp := properRing_edge_ring he hne
  have dF_ac : ∀ y, Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) y → Gc.kernel rc y :=
    fun y hy hf => ((diskF_chordRing he.geo URerc hp dEx hx hex y).1 hy).1.2
      ((fband_edge_ring he y).2 hf)
  have dN_dF : ∀ y, Gc.kernel rc y → Gc.diskN (Gc.chordRing (rc.map Gc.edge) x) y →
      Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) y := fun y hk hn =>
    ⟨hn, fun hf => hk ((fband_edge_ring he y).1
      ((fband_chordRing he.geo URerc hx hex y).1 (Or.inl hf)))⟩
  refine ⟨dF_ac z, fun hz => ?_⟩
  obtain ⟨y, hy⟩ := exists_diskF_chordRing he hne hx hex dEx
  have keey : Gc.kernel rc (Gc.edge (Gc.edge y)) := by
    rw [he.plain.edge_edge]
    exact dF_ac y hy
  obtain ⟨q, ⟨yRq, Lq, ntq⟩, -, q_ac⟩ :=
    hpre.simple_path (fun t => Gc.kernel_face rc t) (Gc.edge y) z keey hz
  have step : ∀ (l : List Gc.Dart) (w : Gc.Dart), Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) w →
      List.IsChain Gc.rlink (w :: l) → (∀ t ∈ l, Gc.kernel rc t) →
      Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) ((w :: l).getLast (List.cons_ne_nil _ _)) := by
    intro l
    induction l with
    | nil => exact fun w hw _ _ => hw
    | cons t l ih =>
      intro w hw hc hk
      rw [List.isChain_cons_cons] at hc
      have h1 : Gc.cface (Gc.face (Gc.edge w)) t := cface_face_left.2 hc.1
      have hft : Gc.diskF (Gc.chordRing (rc.map Gc.edge) x) (Gc.face (Gc.edge w)) :=
        dN_dF _ (kernel_of_cface (hk t List.mem_cons_self) (cface_symm h1))
          (by rw [← diskN_node, Gc.node_face_edge]; exact hw.1)
      rw [List.getLast_cons_cons]
      exact ih t (diskF_of_cface hft h1) hc.2 fun s hs => hk s (List.mem_cons_of_mem _ hs)
  obtain ⟨y1, q', rfl⟩ := List.exists_cons_of_ne_nil ntq
  rw [List.isChain_cons_cons] at yRq
  have hy1 : Gc.cface y y1 := by
    have := yRq.1
    unfold rlink at this
    rwa [he.plain.edge_edge] at this
  have := step q' y1 (diskF_of_cface hy hy1) yRq.2
    fun t ht => (q_ac t (List.mem_cons_of_mem _ ht)).1
  rw [List.getLast_cons_cons] at Lq
  exact diskF_of_cface this Lq

/-- Gonthier's `chordless_perimeter`: an edge with both ends off the ring has one end in the
kernel. -/
theorem chordless_perimeter (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart}
    (hx : x ∉ rc) (hex : Gc.edge x ∉ rc) : Gc.kernel rc x ∨ Gc.kernel rc (Gc.edge x) := by
  by_contra hc
  simp only [kernel, not_or, not_not] at hc
  obtain ⟨hFx, hFex⟩ := hc
  have hne : rc ≠ [] := by
    rintro rfl
    obtain ⟨_, h', _⟩ := hFx
    simp at h'
  have e2c := he.plain.edge_edge
  have URerc := scycle_edge_ring he
  have hp := properRing_edge_ring he hne
  have ercFx := (fband_edge_ring he x).2 hFx
  have ercFex := (fband_edge_ring he _).2 hFex
  have ercFeex : Gc.fband (rc.map Gc.edge) (Gc.edge (Gc.edge x)) := by rwa [e2c]
  have dEex : Gc.diskE (rc.map Gc.edge) (Gc.edge x) := by
    refine ⟨?_, fun h' => hx (by rwa [mem_map_edge_iff' he, e2c] at h')⟩
    rw [← revRing_reverse, diskN_revRing he.geo (scycle_reverse_ring he)
      (properRing_reverse_ring he hne)]
    intro hd
    refine hex (List.mem_reverse.1 (mem_of_diskN_of_node_closed (fun y => ?_) hd))
    rw [List.mem_reverse, List.mem_reverse, ring_node_mem_iff he]
  have dEx : Gc.diskE (rc.map Gc.edge) x := (diskE_edge he.planar URerc x).1 dEex
  obtain ⟨y, hy⟩ := exists_diskF_chordRing he hne ercFex ercFeex dEex
  have hky := (diskF_chordRing_iff_kernel he hpre hne ercFex ercFeex dEex y).1 hy
  have := ((diskF_chordRing he.geo URerc hp dEex ercFex ercFeex y).1 hy).2
  rw [e2c] at this
  exact this ((diskF_chordRing_iff_kernel he hpre hne ercFx ercFex dEx y).2 hky)

/-- Gonthier's `fcard_adj_perimeter`: a face meeting the ring has exactly two darts whose edge
lies in the face band of the ring. -/
theorem card_adj_perimeter (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart}
    (hx : ¬ Gc.kernel rc x) : Nat.card {z // Gc.cface x z ∧ Gc.fband rc (Gc.edge z)} = 2 := by
  simp only [kernel, not_not] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have e2c := he.plain.edge_edge
  have hny : Gc.node y ∈ rc := (ring_node_mem_iff he y).2 hy
  set eny := Gc.edge (Gc.node y) with heny
  have enyF : Gc.cface eny y := by
    have := Gc.cface_face eny
    rwa [heny, Gc.face_edge_node] at this
  have hne : y ≠ eny := fun e => edge_not_mem_ring he hny (by rw [← heny, ← e]; exact hy)
  have key : ∀ z, (Gc.cface x z ∧ Gc.fband rc (Gc.edge z)) ↔ z = y ∨ z = eny := by
    intro z
    constructor
    · rintro ⟨hxz, hFez⟩
      by_contra hc
      push Not at hc
      have hyz : Gc.cface y z := cface_trans (cface_symm hxy) hxz
      have hz : z ∉ rc := fun hz => hc.1 (he.simple.eq_of_cface hz hy (cface_symm hyz))
      have hez : Gc.edge z ∉ rc := by
        intro hez
        have h1 : z ∈ rc.map Gc.edge := (mem_map_edge_iff' he z).2 hez
        have h2 : eny ∈ rc.map Gc.edge := (mem_map_edge_iff' he eny).2 (by rwa [heny, e2c])
        exact hc.2 ((scycle_edge_ring he).2.eq_of_cface h1 h2
          (cface_trans (cface_symm hyz) (cface_symm enyF)))
      rcases chordless_perimeter he hpre hz hez with hk | hk
      · exact hk ⟨y, hy, cface_symm hyz⟩
      · exact hk hFez
    · rintro (rfl | rfl)
      · refine ⟨hxy, Gc.face (Gc.edge z), (ring_face_mem_iff he _).2 (by rwa [e2c]),
          Gc.cface_face _⟩
      · exact ⟨cface_trans hxy (cface_symm enyF), Gc.node y, hny,
          by rw [heny, e2c]; exact Gc.cface_refl _⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight key)]
  change Nat.card ↥({y, eny} : Set Gc.Dart) = 2
  rw [Nat.card_coe_set_eq, Set.ncard_pair hne]

theorem arity_bounds_of_not_kernel {x : Gc.Dart} (hx : ¬ Gc.kernel rc x) :
    3 ≤ Gc.arity x ∧ Gc.arity x ≤ 6 := by
  simp only [kernel, not_not] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  rw [arity_of_cface hxy]
  exact he.ring_arity y hy

/-- Gonthier's `adj_kernel_min`: a face meeting the ring is adjacent to the kernel. -/
theorem adj_kernel_min (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart}
    (hx : ¬ Gc.kernel rc x) : ∃ y, Gc.kernel rc y ∧ Gc.cface x (Gc.edge y) := by
  have h1 := card_split (fun z => Gc.cface x z) (fun z => Gc.fband rc (Gc.edge z))
  rw [card_cface, card_adj_perimeter he hpre hx] at h1
  have h2 := (arity_bounds_of_not_kernel he hx).1
  obtain ⟨⟨z, hxz, hz⟩⟩ : Nonempty {z // Gc.cface x z ∧ ¬ Gc.fband rc (Gc.edge z)} :=
    (Nat.card_pos_iff.1 (by omega)).1
  exact ⟨Gc.edge z, hz, by rwa [he.plain.edge_edge]⟩

/-- Gonthier's `adj_kernel_max`: a face meeting the ring has at most four darts whose edge is in
the kernel. -/
theorem adj_kernel_max (hpre : Preembedding {x | Gc.kernel rc x} h) {x : Gc.Dart}
    (hx : ¬ Gc.kernel rc x) : Nat.card {z // Gc.cface x z ∧ Gc.kernel rc (Gc.edge z)} ≤ 4 := by
  have h1 := card_split (fun z => Gc.cface x z) (fun z => Gc.fband rc (Gc.edge z))
  rw [card_cface, card_adj_perimeter he hpre hx] at h1
  have h2 := (arity_bounds_of_not_kernel he hx).2
  change Nat.card {z // Gc.cface x z ∧ ¬ Gc.fband rc (Gc.edge z)} ≤ 4
  omega

end Chordless

/-! ### Rings with a ring image -/

section HomRing

variable {Gm Gc : Hypermap} {rc : List Gc.Dart} {h : Gc.Dart → Gm.Dart}

theorem isChain_snoc_of_getLast {α : Type*} {R : α → α → Prop} {b : α} :
    ∀ (a : α) (l : List α), List.IsChain R (a :: l) →
      R ((a :: l).getLast (List.cons_ne_nil _ _)) b → List.IsChain R (a :: (l ++ [b]))
  | a, [], _, hR => List.isChain_pair.2 hR
  | a, c :: l, hc, hR => by
    rw [List.isChain_cons_cons] at hc
    rw [List.cons_append, List.isChain_cons_cons]
    exact ⟨hc.1, isChain_snoc_of_getLast c l hc.2 (by rwa [List.getLast_cons_cons] at hR)⟩

theorem getLast_cons_map {α β : Type*} (f : α → β) (a : α) (l : List α) :
    (f a :: l.map f).getLast (List.cons_ne_nil _ _) =
      f ((a :: l).getLast (List.cons_ne_nil _ _)) :=
  List.getLast_map (l := a :: l) _

theorem rel_getLast_of_isChain_snoc {α : Type*} {R : α → α → Prop} {a b : α} {l : List α}
    (h : List.IsChain R (a :: (l ++ [b]))) : R ((a :: l).getLast (List.cons_ne_nil _ _)) b := by
  have h' : List.IsChain R ((a :: l) ++ [b]) := h
  simpa using h'.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

theorem node_node_eq_face_edge {G : Hypermap} {y : G.Dart}
    (h3 : G.node (G.node (G.node y)) = y) : G.node (G.node y) = G.face (G.edge y) := by
  apply G.node_injective
  rw [h3, G.node_face_edge]

theorem not_cface_node {G : Hypermap} (hb : G.Bridgeless) (u : G.Dart) :
    ¬ G.cface (G.node u) u := fun h1 =>
  hb _ (cface_face_right.1 (by rwa [G.face_edge_node]))

theorem not_rlink_node {G : Hypermap} (hb : G.Bridgeless) (hc : G.Cubic) (u : G.Dart) :
    ¬ G.rlink u (G.node u) := by
  intro h1
  unfold rlink at h1
  have e : G.node u = G.face (G.edge (G.node (G.node u))) := (G.face_edge_node _).symm
  rw [e, cface_face_right, hc.node_node] at h1
  exact hb _ (cface_face_left.2 h1)

/-- Gonthier's `pre_hom_ring x p`: `x :: p` is an `rlink` path of the kernel whose image under
`h` is a face-simple `rlink` cycle. -/
def PreHomRing (rc : List Gc.Dart) (h : Gc.Dart → Gm.Dart) (x : Gc.Dart) (p : List Gc.Dart) :
    Prop :=
  List.IsChain Gc.rlink (x :: p) ∧ (∀ y ∈ x :: p, Gc.kernel rc y) ∧
    Gm.SCycle Gm.rlink ((x :: p).map h)

variable (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
  (hpre : Preembedding {x | Gc.kernel rc x} h)

include hm he hpre in
theorem rlink_preembedding {a b : Gc.Dart} (ha : Gc.kernel rc a) (hb : Gc.kernel rc b)
    (hab : Gc.rlink a b) : Gm.rlink (h a) (h b) := by
  have hea : Gc.kernel rc (Gc.edge a) := kernel_of_cface hb (cface_symm hab)
  unfold rlink
  rw [← embed_functor hm he hpre ha hea]
  exact cface_preembedding hpre hea hab

include hm he hpre in
/-- Gonthier's `intro_pre_hom_ring`. -/
theorem intro_preHomRing {x : Gc.Dart} {p : List Gc.Dart} (hc : List.IsChain Gc.rlink (x :: p))
    (hl : Gm.rlink (h ((x :: p).getLast (List.cons_ne_nil _ _))) (h x))
    (hk : ∀ y ∈ x :: p, Gc.kernel rc y) (hs : Gm.Simple ((x :: p).map h)) :
    PreHomRing rc h x p := by
  refine ⟨hc, hk, ?_, hs⟩
  have hmap : List.IsChain Gm.rlink ((x :: p).map h) :=
    (List.isChain_map h).2 (hc.imp_of_mem_imp fun a b ha hb hab =>
      rlink_preembedding hm he hpre (hk a ha) (hk b hb) hab)
  change List.IsChain Gm.rlink (h x :: (p.map h ++ [h x]))
  exact isChain_snoc_of_getLast (h x) (p.map h) hmap (by rwa [getLast_cons_map])

theorem simple_snoc_congr {G : Hypermap} {l : List G.Dart} {a b : G.Dart} (hab : G.cface a b) :
    G.Simple (l ++ [a]) ↔ G.Simple (l ++ [b]) := by
  rw [simple_concat_iff, simple_concat_iff, simple_cons, simple_cons, fband_of_cface hab]

include hm he hpre in
/-- Gonthier's `trivial_hom_ring`: a ring of the kernel whose image bounds no face is the image
of an `rlink` cycle. -/
theorem trivial_homRing : ∀ n, ∀ x p, p.length < n → PreHomRing rc h x p →
    (∀ v, ¬ Gm.diskF ((x :: p).map h) v) →
    Gc.rlink ((x :: p).getLast (List.cons_ne_nil _ _)) x := by
  intro n
  induction n with
  | zero => intro x p hp; omega
  | succ n ih =>
  intro x p hlen hxp hdF
  obtain ⟨xRp, p_ac, URhp⟩ := hxp
  have e2m := hm.plain.edge_edge
  have e2c := he.plain.edge_edge
  have hgeo := hm.toPlanarBridgelessPlainConnected
  obtain ⟨y, hy⟩ : ∃ y, (x :: p).getLast (List.cons_ne_nil _ _) = y := ⟨_, rfl⟩
  rw [hy]
  have xp_y : y ∈ x :: p := hy ▸ List.getLast_mem _
  have ac_y := p_ac y xp_y
  have xp_hy : h y ∈ (x :: p).map h := List.mem_map_of_mem xp_y
  have hnd : ((x :: p).map h).Nodup := URhp.2.nodup
  have S' : ∀ a ∈ x :: p, ∀ b ∈ x :: p, Gm.cface (h a) (h b) → a = b := fun a ha b hb hab =>
    List.inj_on_of_nodup_map hnd ha hb
      (URhp.2.eq_of_cface (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) hab)
  have hyRx : Gm.rlink (h y) (h x) := by
    have := rel_getLast_of_isChain_snoc (show List.IsChain Gm.rlink
      (h x :: (p.map h ++ [h x])) from URhp.1)
    rwa [getLast_cons_map, hy] at this
  have xpFnhy : Gm.fband ((x :: p).map h) (Gm.node (h y)) := by
    by_contra hF
    exact hdF _ ⟨(diskN_node _).2 (mem_diskN_of_mem xp_hy), hF⟩
  obtain ⟨hz', hz'mem, hzF⟩ := xpFnhy
  obtain ⟨z, xpz, rfl⟩ := List.mem_map.1 hz'mem
  have zy : z ≠ y := fun e => not_cface_node hm.bridgeless (h y) (e ▸ hzF)
  have zx : z ≠ x := fun e => not_rlink_node hm.bridgeless hm.cubic (h y)
    ((rlink_of_cface_right (show Gm.cface (h x) (Gm.node (h y)) by
      rw [← e]; exact cface_symm hzF)).1 hyRx)
  have zp : z ∈ p := (List.mem_cons.1 xpz).resolve_left zx
  obtain ⟨P1, P2, hP⟩ := List.append_of_mem zp
  have hP2 : P2 ≠ [] := by
    rintro rfl
    apply zy
    rw [← hy, hP]
    simp
  obtain ⟨p2, w, hP2'⟩ : ∃ p2 w, P2 = p2 ++ [w] :=
    ⟨P2.dropLast, P2.getLast hP2, (List.dropLast_append_getLast hP2).symm⟩
  have wy : w = y := by
    rw [← hy, hP, hP2']
    simp
  rw [wy] at hP2'
  subst hP2' hP
  have hfF : ∀ v : Gc.Dart, Gc.kernel rc (Gc.edge (Gc.node v)) ↔ Gc.kernel rc v := fun v => by
    rw [← kernel_face, Gc.face_edge_node]
  have h_en : ∀ v, Gc.kernel rc v → h (Gc.edge (Gc.node v)) = Gm.edge (Gm.node (h v)) := by
    intro v hv
    apply Gm.face_injective
    rw [← hpre.face _ ((hfF v).2 hv), Gc.face_edge_node, Gm.face_edge_node]
  have hndL : (x :: (P1 ++ z :: (p2 ++ [y]))).Nodup := hnd.of_map h
  have hch : List.IsChain Gm.rlink
      (h x :: (List.map h (P1 ++ z :: (p2 ++ [y])) ++ [h x])) := URhp.1
  have hsimpR : ∀ l₁ l₂ l₃ : List Gm.Dart,
      (x :: (P1 ++ z :: (p2 ++ [y]))).map h = l₁ ++ l₂ ++ l₃ → Gm.Simple l₂ :=
    fun l₁ l₂ l₃ e => List.Pairwise.sublist (List.infix_append l₁ l₂ l₃).sublist (e ▸ URhp.2)
  have hR3 : Gm.properRing ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) :=
    properRing_of_three_le (by simp; omega)
  have chord_step : ∀ (u : Gm.Dart) (L' : List Gm.Dart),
      Gm.diskE ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) u →
      Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) u →
      Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) (Gm.edge u) →
      Gm.chordRing ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) u = u :: L' →
      ∀ v, ¬ Gm.diskF (L' ++ [u]) v := by
    intro u L' dE hF hFe e v hv
    rw [show L' ++ [u] = (u :: L').rotate 1 by simp, diskF_rotate, ← e] at hv
    exact hdF v ((diskF_chordRing hgeo URhp hR3 dE hF hFe v).1 hv).1
  have hzR : h z ∈ (x :: (P1 ++ z :: (p2 ++ [y]))).map h := by simp
  have hxR : h x ∈ (x :: (P1 ++ z :: (p2 ++ [y]))).map h := by simp
  have ac_eny : Gc.kernel rc (Gc.edge (Gc.node y)) := (hfF y).2 ac_y
  have h_eny : h (Gc.edge (Gc.node y)) = Gm.edge (Gm.node (h y)) := h_en y ac_y
  have enyRz : Gc.rlink (Gc.edge (Gc.node y)) z := by
    by_cases p_hny : Gm.node (h y) ∈ (x :: (P1 ++ z :: (p2 ++ [y]))).map h
    · obtain ⟨t, xpt, ht⟩ := List.mem_map.1 p_hny
      have tz : t = z := S' t xpt z xpz (by rw [ht]; exact hzF)
      rw [tz] at ht
      rcases p2 with _ | ⟨b, p2'⟩
      · have hzy : Gc.rlink z y :=
          List.isChain_pair.1 (xRp.suffix (l₁ := [z, y]) ⟨x :: P1, by simp⟩)
        have ac_z := p_ac z xpz
        have ac_ez : Gc.kernel rc (Gc.edge z) := kernel_of_cface ac_y (cface_symm hzy)
        have e1 : Gc.edge z = Gc.edge (Gc.node y) := cface_inj_preembedding hpre ac_ez
          (cface_trans hzy (cface_symm (cface_edge_node y)))
          (by rw [embed_functor hm he hpre ac_z ac_ez, ht, h_eny])
        rw [Gc.edge_injective e1]
        unfold rlink
        rw [e2c]
        exact Gc.cface_refl _
      · exfalso
        have hzb : Gm.rlink (h z) (h b) :=
          List.isChain_pair.1 (hch.infix (l₁ := [h z, h b])
            ⟨h x :: P1.map h, p2'.map h ++ [h y] ++ [h x], by simp⟩)
        have hby : Gm.cface (h b) (h y) := by
          unfold rlink at hzb
          rw [ht] at hzb
          exact cface_trans (cface_symm hzb) (cface_edge_node _)
        have := S' b (by simp) y (by simp) hby
        subst this
        simp [List.nodup_append, List.nodup_cons] at hndL
    · have hdE : Gm.diskE ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.node (h y))) :=
        (diskE_edge hgeo.planar URhp _).2 ⟨(diskN_node _).2 (mem_diskN_of_mem xp_hy), p_hny⟩
      have hF : Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h) (Gm.edge (Gm.node (h y))) :=
        ⟨h y, xp_hy, cface_edge_node _⟩
      have hFe : Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.edge (Gm.node (h y)))) := ⟨h z, hzR, by rw [e2m]; exact hzF⟩
      have hchord : Gm.chordRing ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.node (h y))) = Gm.edge (Gm.node (h y)) :: (h z :: p2.map h) := by
        rw [chordRing, e2m, fproj_cface _ hzF, fproj_cface _ (cface_edge_node (h y)),
          fproj_of_mem URhp.2 hzR, fproj_of_mem URhp.2 xp_hy]
        congr 1
        have e : (x :: (P1 ++ z :: (p2 ++ [y]))).map h =
            ((h x :: P1.map h) ++ h z :: p2.map h) ++ [h y] := by simp
        rw [← arc_rotate hnd hzR ((h x :: P1.map h) ++ h z :: p2.map h).length, e,
          List.rotate_append_length_eq]
        have hnd2 := hnd
        rw [e, ← List.nodup_rotate (n := ((h x :: P1.map h) ++ h z :: p2.map h).length),
          List.rotate_append_length_eq] at hnd2
        simpa using right_arc (x := h y) (s1 := h x :: P1.map h) (y := h z) (s2 := p2.map h)
          (by simpa using hnd2)
      have hq := intro_preHomRing hm he hpre (x := z) (p := p2 ++ [Gc.edge (Gc.node y)])
        (isChain_snoc_congr
          (fun c hc => (rlink_of_cface_right (cface_symm (cface_edge_node y))).1 hc) p2
          (xRp.suffix ⟨x :: P1, by simp⟩))
        (by
          rw [show (z :: (p2 ++ [Gc.edge (Gc.node y)])).getLast (List.cons_ne_nil _ _) =
            Gc.edge (Gc.node y) by simp]
          unfold rlink
          rw [h_eny, e2m]
          exact hzF)
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | hv | rfl
          · exact p_ac v xpz
          · exact p_ac v (by simp [hv])
          · exact ac_eny)
        (by
          rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append,
            simple_snoc_congr (show Gm.cface (h (Gc.edge (Gc.node y))) (h y) by
              rw [h_eny]; exact cface_edge_node _)]
          exact hsimpR (h x :: P1.map h) _ [] (by simp))
      have := ih z (p2 ++ [Gc.edge (Gc.node y)]) (by simp at hlen ⊢; omega) hq (by
        intro v
        rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append, h_eny]
        exact chord_step _ _ hdE hF hFe hchord v)
      simpa using this
  have ac_ny : Gc.kernel rc (Gc.node y) := by
    have := kernel_of_cface (p_ac z xpz) (cface_symm enyRz)
    rwa [e2c] at this
  have h_ny : h (Gc.node y) = Gm.node (h y) := by
    apply Gm.edge_injective
    rw [← embed_functor hm he hpre ac_ny ac_eny, h_eny]
  have ac_enny : Gc.kernel rc (Gc.edge (Gc.node (Gc.node y))) := (hfF _).2 ac_ny
  have h_enny : h (Gc.edge (Gc.node (Gc.node y))) = Gm.edge (Gm.node (Gm.node (h y))) := by
    rw [h_en _ ac_ny, h_ny]
  have hyRx' : Gm.cface (Gm.node (Gm.node (h y))) (h x) := by
    rw [hm.cubic.node_node]
    exact cface_face_left.2 hyRx
  have ennyz : Gc.cface (Gc.edge (Gc.node (Gc.node y))) z := by
    have h1 : Gc.cface (Gc.node y) z := by
      have := enyRz
      unfold rlink at this
      rwa [e2c] at this
    exact cface_trans (cface_edge_node _) h1
  have hennyF : Gm.cface (Gm.edge (Gm.node (Gm.node (h y)))) (h z) :=
    cface_trans (cface_edge_node _) hzF
  have ennyRx : Gc.rlink (Gc.edge (Gc.node (Gc.node y))) x := by
    by_cases p_hnny : Gm.node (Gm.node (h y)) ∈ (x :: (P1 ++ z :: (p2 ++ [y]))).map h
    · obtain ⟨t, xpt, ht⟩ := List.mem_map.1 p_hnny
      have tx : t = x := S' t xpt x (by simp) (by rw [ht]; exact hyRx')
      rw [tx] at ht
      rcases P1 with _ | ⟨b, P1'⟩
      · have hxz : Gc.rlink x z :=
          List.isChain_pair.1 (xRp.prefix (l₁ := [x, z]) ⟨p2 ++ [y], by simp⟩)
        have ac_x := p_ac x (by simp)
        have ac_ex : Gc.kernel rc (Gc.edge x) := kernel_of_cface (p_ac z xpz) (cface_symm hxz)
        have e1 : Gc.edge x = Gc.edge (Gc.node (Gc.node y)) := cface_inj_preembedding hpre
          ac_ex (cface_trans hxz (cface_symm ennyz))
          (by rw [embed_functor hm he hpre ac_x ac_ex, ht, h_enny])
        rw [Gc.edge_injective e1]
        unfold rlink
        rw [e2c]
        exact Gc.cface_refl _
      · exfalso
        have hxb : Gm.rlink (h x) (h b) :=
          List.isChain_pair.1 (hch.prefix (l₁ := [h x, h b])
            ⟨P1'.map h ++ h z :: (p2.map h ++ [h y, h x]), by simp⟩)
        have hbz : Gm.cface (h b) (h z) := by
          unfold rlink at hxb
          rw [ht] at hxb
          exact cface_trans (cface_symm hxb) hennyF
        have := S' b (by simp) z xpz hbz
        subst this
        simp [List.nodup_append, List.nodup_cons] at hndL
    · have hdE : Gm.diskE ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.node (Gm.node (h y)))) :=
        (diskE_edge hgeo.planar URhp _).2
          ⟨(diskN_node _).2 ((diskN_node _).2 (mem_diskN_of_mem xp_hy)), p_hnny⟩
      have hF : Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.node (Gm.node (h y)))) := ⟨h z, hzR, hennyF⟩
      have hFe : Gm.fband ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.edge (Gm.node (Gm.node (h y))))) :=
        ⟨h x, hxR, by rw [e2m]; exact hyRx'⟩
      have hchord : Gm.chordRing ((x :: (P1 ++ z :: (p2 ++ [y]))).map h)
          (Gm.edge (Gm.node (Gm.node (h y)))) =
          Gm.edge (Gm.node (Gm.node (h y))) :: (h x :: P1.map h) := by
        rw [chordRing, e2m, fproj_cface _ hyRx', fproj_cface _ hennyF,
          fproj_of_mem URhp.2 hxR, fproj_of_mem URhp.2 hzR]
        congr 1
        have e : (x :: (P1 ++ z :: (p2 ++ [y]))).map h =
            h x :: P1.map h ++ h z :: (p2.map h ++ [h y]) := by simp
        rw [e]
        exact left_arc (by rw [← e]; exact hnd)
      have hq := intro_preHomRing hm he hpre (x := x) (p := P1 ++ [Gc.edge (Gc.node (Gc.node y))])
        (isChain_snoc_congr (fun c hc => (rlink_of_cface_right (cface_symm ennyz)).1 hc) P1
          (xRp.prefix ⟨p2 ++ [y], by simp⟩))
        (by
          rw [show (x :: (P1 ++ [Gc.edge (Gc.node (Gc.node y))])).getLast (List.cons_ne_nil _ _) =
            Gc.edge (Gc.node (Gc.node y)) by simp]
          unfold rlink
          rw [h_enny, e2m]
          exact hyRx')
        (by
          intro v hv
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | hv | rfl
          · exact p_ac v (by simp)
          · exact p_ac v (by simp [hv])
          · exact ac_enny)
        (by
          rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append,
            simple_snoc_congr (show Gm.cface (h (Gc.edge (Gc.node (Gc.node y)))) (h z) by
              rw [h_enny]; exact hennyF)]
          exact hsimpR [] _ (p2.map h ++ [h y]) (by simp))
      have := ih x (P1 ++ [Gc.edge (Gc.node (Gc.node y))]) (by simp at hlen ⊢; omega) hq (by
        intro v
        rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append, h_enny]
        exact chord_step _ _ hdE hF hFe hchord v)
      simpa using this
  have hq3 := he.quasicubic y (not_mem_of_kernel ac_y)
  unfold rlink at ennyRx ⊢
  rw [e2c, node_node_eq_face_edge hq3.1] at ennyRx
  exact cface_face_left.1 ennyRx

include hm he hpre in
/-- The last step of Gonthier's `embed_full`: a hom ring whose image bounds at most one face if
it has five darts, and no face otherwise, is the image of an `rlink` cycle. -/
theorem rlink_of_homRing_five (hB : Gm.BirkhoffProperty) {x : Gc.Dart} {p : List Gc.Dart}
    (hxp : PreHomRing rc h x p)
    (hF : Gm.fcard (Gm.diskF ((x :: p).map h)) ≤ if (x :: p).length = 5 then 1 else 0) :
    Gc.rlink ((x :: p).getLast (List.cons_ne_nil _ _)) x := by
  classical
  by_cases h0 : ∀ v, ¬ Gm.diskF ((x :: p).map h) v
  · exact trivial_homRing hm he hpre _ x p (Nat.lt_succ_self _) hxp h0
  push Not at h0
  obtain ⟨u, hu⟩ := h0
  have hpos : 0 < Gm.fcard (Gm.diskF ((x :: p).map h)) := (fcard_pos_iff _).2 ⟨u, hu⟩
  have h5 : (x :: p).length = 5 := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hF
    omega
  simp only [h5, ↓reduceIte] at hF
  have DdF : ∀ v, Gm.diskF ((x :: p).map h) v ↔ Gm.cface u v := by
    intro v
    constructor
    · intro hv
      by_contra hc
      have := (one_lt_fcard_iff _).2 ⟨u, hu, v, hv, hc⟩
      omega
    · exact fun hc => diskF_of_cface hu hc
  obtain ⟨xRp, p_ac, URhp⟩ := hxp
  have e2m := hm.plain.edge_edge
  have e2c := he.plain.edge_edge
  have hgeo := hm.toPlanarBridgelessPlainConnected
  have hRlen : ((x :: p).map h).length = 5 := by rw [List.length_map, h5]
  have hpR : Gm.properRing ((x :: p).map h) := properRing_of_three_le (by omega)
  have hru := scycle_spokeRing hm hB u
  -- every face of the spoke ring of `u` meets the image ring
  have hru_sub : ∀ v ∈ Gm.spokeRing u, Gm.fband ((x :: p).map h) v := by
    intro v hv
    have huF : Gm.cface u (Gm.node v) := mem_spokeRing.1 hv
    have hdN : Gm.diskN ((x :: p).map h) (Gm.node v) := ((DdF _).2 huF).1
    by_contra hF'
    have : Gm.diskF ((x :: p).map h) v := ⟨(diskN_node v).1 hdN, hF'⟩
    exact not_cface_node hm.bridgeless v (cface_trans (cface_symm huF) ((DdF v).1 this))
  -- hence, counting, every dart of the image ring is in a face of the spoke ring
  have hR_ru : ∀ w ∈ (x :: p).map h, Gm.fband (Gm.spokeRing u) w := by
    have hf_inj : ∀ v₁ ∈ Gm.spokeRing u, ∀ v₂ ∈ Gm.spokeRing u,
        Gm.fproj ((x :: p).map h) v₁ = Gm.fproj ((x :: p).map h) v₂ → v₁ = v₂ :=
      fun v₁ h₁ v₂ h₂ e => hru.2.eq_of_cface h₁ h₂ (cface_trans (fproj_spec (hru_sub _ h₁)).2
        (e ▸ cface_symm (fproj_spec (hru_sub _ h₂)).2))
    have hsub : ((Gm.spokeRing u).map (Gm.fproj ((x :: p).map h))).toFinset ⊆
        ((x :: p).map h).toFinset := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      exact List.mem_toFinset.2 (fproj_spec (hru_sub v hv)).1
    have hcard : ((x :: p).map h).toFinset.card ≤
        ((Gm.spokeRing u).map (Gm.fproj ((x :: p).map h))).toFinset.card := by
      rw [List.toFinset_card_of_nodup URhp.2.nodup,
        List.toFinset_card_of_nodup ((nodup_spokeRing u).map_on hf_inj), List.length_map,
        List.length_map, length_spokeRing, h5]
      have := min_arity hm hB u
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro w hw
    have hw' : w ∈ ((Gm.spokeRing u).map (Gm.fproj ((x :: p).map h))).toFinset :=
      heq ▸ List.mem_toFinset.2 hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw')
    exact ⟨v, hv, cface_symm (fproj_spec (hru_sub v hv)).2⟩
  have hnd := URhp.2.nodup
  have hxp_ru : ∀ w ∈ (x :: p).map h, w ∈ Gm.spokeRing u := by
    intro w hw
    have h1 : Gm.adj u w := (fband_spokeRing u w).1 (hR_ru w hw)
    have hnext := cyclePath_rel_next hnd URhp.1 w hw
    have h2 : Gm.adj u (Gm.edge w) := (fband_spokeRing u _).1
      ((fband_of_cface hnext).2 (hR_ru _ (List.next_mem _ _ _)))
    rcases adj11_edge hm hB u h1 h2 with h' | h'
    · exact h'
    · exfalso
      have : Gm.diskN ((x :: p).map h) (Gm.edge w) :=
        (diskN_node _).1 ((DdF _).2 (mem_spokeRing.1 h')).1
      exact diskN_edge_ring hgeo URhp hpR hw this
  have hFFmem : ∀ w ∈ (x :: p).map h, Gm.face (Gm.face (Gm.edge w)) ∈ (x :: p).map h := by
    intro w hw
    have e1 : ((x :: p).map h).next w hw = Gm.face (Gm.face (Gm.edge w)) := by
      have hw' := hxp_ru w hw
      have hn1 : (Gm.spokeRing u).next w hw' = Gm.face (Gm.face (Gm.edge w)) :=
        next_spokeRing ⟨hm.plain, hm.cubic⟩ hw'
      rw [← hn1]
      refine hru.2.eq_of_cface (hxp_ru _ (List.next_mem _ _ _)) (List.next_mem _ _ _) ?_
      refine cface_trans (cface_symm (cyclePath_rel_next hnd URhp.1 w hw)) ?_
      rw [hn1]
      exact cface_trans (Gm.cface_face _) (Gm.cface_face _)
    rw [← e1]
    exact List.next_mem _ _ _
  have hFF : ∀ a ∈ (x :: p).map h, ∀ b ∈ (x :: p).map h, Gm.rlink a b →
      b = Gm.face (Gm.face (Gm.edge a)) := fun a ha b hb hab =>
    URhp.2.eq_of_cface hb (hFFmem a ha) (cface_trans (cface_symm hab)
      (cface_trans (Gm.cface_face _) (Gm.cface_face _)))
  -- the nodes of the ring lie in one face
  have step : ∀ a ∈ x :: p, ∀ b ∈ x :: p, Gc.rlink a b → Gc.cface (Gc.node a) (Gc.node b) := by
    intro a ha b hb hab
    have ka := p_ac a ha
    have kb := p_ac b hb
    have kea : Gc.kernel rc (Gc.edge a) := kernel_of_cface kb (cface_symm hab)
    have kfea : Gc.kernel rc (Gc.face (Gc.edge a)) := (kernel_face _ _).2 kea
    have e1 : h b = Gm.face (Gm.face (Gm.edge (h a))) :=
      hFF _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
        (rlink_preembedding hm he hpre ka kb hab)
    have e2 : h b = h (Gc.face (Gc.face (Gc.edge a))) := by
      rw [e1, hpre.face _ kfea, hpre.face _ kea, embed_functor hm he hpre ka kea]
    have e3 : b = Gc.face (Gc.face (Gc.edge a)) := cface_inj_preembedding hpre kb
      (cface_trans (cface_symm hab) (cface_trans (Gc.cface_face _) (Gc.cface_face _))) e2
    have hq := he.quasicubic a (not_mem_of_kernel ka)
    have e4 : Gc.face (Gc.edge (Gc.face (Gc.edge a))) = Gc.node a := by
      apply Gc.node_injective
      rw [Gc.node_face_edge, node_node_eq_face_edge hq.1]
    rw [e3, he.plain.node_face]
    have := Gc.cface_face (Gc.edge (Gc.face (Gc.edge a)))
    rw [e4] at this
    exact cface_symm this
  have nxp_nxF : ∀ z ∈ x :: p, Gc.cface (Gc.node x) (Gc.node z) := by
    have key : ∀ (l : List Gc.Dart) (a : Gc.Dart), (∀ w ∈ a :: l, w ∈ x :: p) →
        List.IsChain Gc.rlink (a :: l) → ∀ z ∈ a :: l, Gc.cface (Gc.node a) (Gc.node z) := by
      intro l
      induction l with
      | nil =>
        intro a _ _ z hz
        rw [List.mem_singleton.1 hz]
        exact Gc.cface_refl _
      | cons b l ih =>
        intro a hsub hc z hz
        rw [List.isChain_cons_cons] at hc
        have hab := step a (hsub a List.mem_cons_self) b (hsub b (by simp)) hc.1
        rcases List.mem_cons.1 hz with rfl | hz
        · exact Gc.cface_refl _
        · exact cface_trans hab
            (ih b (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) hc.2 z hz)
    exact key p x (fun w hw => hw) xRp
  obtain ⟨y, hy⟩ : ∃ y, (x :: p).getLast (List.cons_ne_nil _ _) = y := ⟨_, rfl⟩
  rw [hy]
  have xp_y : y ∈ x :: p := hy ▸ List.getLast_mem _
  have hyRx : Gm.rlink (h y) (h x) := by
    have := rel_getLast_of_isChain_snoc (show List.IsChain Gm.rlink
      (h x :: (p.map h ++ [h x])) from URhp.1)
    rwa [getLast_cons_map, hy] at this
  have Lhp : h x = Gm.face (Gm.face (Gm.edge (h y))) :=
    hFF _ (List.mem_map_of_mem xp_y) _ (List.mem_map_of_mem List.mem_cons_self) hyRx
  have hkx := p_ac x List.mem_cons_self
  have hky := p_ac y xp_y
  have hnode : ∀ v, Gc.kernel rc v → Gc.kernel rc (Gc.node v) →
      h (Gc.node v) = Gm.node (h v) := by
    intro v hv hnv
    have hen : Gc.kernel rc (Gc.edge (Gc.node v)) := by
      rw [← kernel_face, Gc.face_edge_node]
      exact hv
    have e1 : h v = Gm.face (Gm.edge (h (Gc.node v))) := by
      conv_lhs => rw [← Gc.face_edge_node v]
      rw [hpre.face _ hen, embed_functor hm he hpre hnv hen]
    rw [e1, Gm.node_face_edge]
  by_cases hnx : Gc.kernel rc (Gc.node x)
  · have nxFny := nxp_nxF y xp_y
    have hny : Gc.kernel rc (Gc.node y) := kernel_of_cface hnx nxFny
    have hfnx : Gc.kernel rc (Gc.face (Gc.node x)) := (kernel_face _ _).2 hnx
    have e1 : h (Gc.node y) = h (Gc.face (Gc.node x)) := by
      rw [hnode y hky hny, hpre.face _ hnx, hnode x hkx hnx, Lhp, hm.plain.node_face]
      apply Gm.node_injective
      rw [Gm.node_face_edge, ← hm.cubic.node_node]
    have e2 : Gc.node y = Gc.face (Gc.node x) := cface_inj_preembedding hpre hny
      (cface_trans (cface_symm nxFny) (Gc.cface_face _)) e1
    have hq := he.quasicubic y (not_mem_of_kernel hky)
    have e3 : Gc.face (Gc.face (Gc.edge y)) = x := by
      rw [← node_node_eq_face_edge hq.1, e2, he.plain.node_face, Gc.face_edge_node]
    unfold rlink
    rw [← e3]
    exact cface_trans (Gc.cface_face _) (Gc.cface_face _)
  · exfalso
    have hcard := adj_kernel_max he hpre hnx
    have hsub : ((x :: p).map Gc.node).toFinset ⊆
        Finset.univ.filter fun z => Gc.cface (Gc.node x) z ∧ Gc.kernel rc (Gc.edge z) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨nxp_nxF z hz, ?_⟩
      rw [← kernel_face, Gc.face_edge_node]
      exact p_ac z hz
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup ((hnd.of_map h).map Gc.node_injective), List.length_map,
      h5] at h1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    omega

theorem exists_succ_of_isChain {α : Type*} {R : α → α → Prop} {b : α} :
    ∀ l : List α, List.IsChain R (l ++ [b]) → ∀ z ∈ l, ∃ z' ∈ l ++ [b], R z z'
  | [], _, z, hz => by simp at hz
  | a :: l, hc, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases l with _ | ⟨c, l⟩
      · exact ⟨b, by simp, List.isChain_pair.1 hc⟩
      · rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
        exact ⟨c, by simp, hc.1⟩
    · have hc' : List.IsChain R (l ++ [b]) := (List.isChain_cons.1 hc).2
      obtain ⟨z', hz', hzz'⟩ := exists_succ_of_isChain l hc' z hz
      exact ⟨z', List.mem_cons_of_mem _ hz', hzz'⟩

include hm he hpre in
/-- The middle step of Gonthier's `embed_full`: every hom ring of at most five darts is the image
of an `rlink` cycle; Birkhoff's theorem bounds the faces on one side of its image. -/
theorem rlink_of_homRing (hB : Gm.BirkhoffProperty) {x : Gc.Dart} {p : List Gc.Dart}
    (hxp : PreHomRing rc h x p) (hlen : p.length ≤ 4) :
    Gc.rlink ((x :: p).getLast (List.cons_ne_nil _ _)) x := by
  classical
  by_contra hL
  by_cases hF : Gm.fcard (Gm.diskF ((x :: p).map h)) ≤ if (x :: p).length = 5 then 1 else 0
  · exact hL (rlink_of_homRing_five hm he hpre hB hxp hF)
  push Not at hF
  obtain ⟨xRp, p_ac, URhp⟩ := hxp
  have e2m := hm.plain.edge_edge
  have e2c := he.plain.edge_edge
  have hgeo := hm.toPlanarBridgelessPlainConnected
  have hp0 : p ≠ [] := by
    rintro rfl
    have := URhp.1
    simp only [List.map_cons, List.map_nil, CyclePath, List.cons_append, List.nil_append,
      List.isChain_pair] at this
    exact hm.bridgeless _ (cface_symm this)
  obtain ⟨p1, y, rfl⟩ : ∃ p1 y, p = p1 ++ [y] :=
    ⟨p.dropLast, p.getLast hp0, (List.dropLast_append_getLast hp0).symm⟩
  have hyl : (x :: (p1 ++ [y])).getLast (List.cons_ne_nil _ _) = y := by simp
  rw [hyl] at hL
  have xp_y : y ∈ x :: (p1 ++ [y]) := by simp
  have hkx := p_ac x List.mem_cons_self
  have hky := p_ac y xp_y
  have hyRx : Gm.rlink (h y) (h x) := by
    have := rel_getLast_of_isChain_snoc (show List.IsChain Gm.rlink
      (h x :: ((p1 ++ [y]).map h ++ [h x])) from URhp.1)
    rwa [getLast_cons_map, hyl] at this
  obtain ⟨ry, xFry, hry⟩ := exists_cface_preembedding hpre hkx (cface_symm hyRx)
  have hkry : Gc.kernel rc ry := kernel_of_cface hkx xFry
  -- the darts of `x :: p1` have their edge in the kernel
  have hQ : List.IsChain Gc.rlink ((x :: p1) ++ [y]) := xRp
  have hkeQ : ∀ z ∈ x :: p1, Gc.kernel rc (Gc.edge z) := by
    intro z hz
    obtain ⟨z', hz', hzz'⟩ := exists_succ_of_isChain _ hQ z hz
    exact kernel_of_cface (p_ac z' (by simpa using hz')) (cface_symm hzz')
  obtain ⟨w, hw⟩ : ∃ w, (x :: p1).getLast (List.cons_ne_nil _ _) = w := ⟨_, rfl⟩
  have hwy : Gc.rlink w y := by
    have := rel_getLast_of_isChain_snoc (show List.IsChain Gc.rlink (x :: (p1 ++ [y])) from xRp)
    rwa [hw] at this
  -- the reversed ring
  obtain ⟨rx, rp, hrr⟩ : ∃ rx rp, rx :: rp = ((x :: p1).map Gc.edge).reverse ++ [ry] := by
    refine ⟨Gc.edge w, ((x :: p1).dropLast.map Gc.edge).reverse ++ [ry], ?_⟩
    conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil x p1), hw]
    simp
  have hrx_last : (rx :: rp).getLast (List.cons_ne_nil _ _) = ry := by
    simp only [hrr]
    simp
  have hrx_head : rx = Gc.edge w := by
    have := congrArg List.head? hrr
    rw [← hw] at ⊢
    rw [List.head?_cons, List.head?_append, List.head?_reverse, List.getLast?_map,
      List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil x p1)] at this
    simpa using this
  have hmap : (rx :: rp).map h =
      (Gm.revRing ((x :: (p1 ++ [y])).map h)).rotate 1 := by
    rw [hrr, revRing]
    have e1 : ((x :: p1).map Gc.edge).map h = ((x :: p1).map h).map Gm.edge := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun z hz => embed_functor hm he hpre (p_ac z (by
        simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ hz))) (hkeQ z hz)
    rw [List.map_append, List.map_reverse, e1, show (x :: (p1 ++ [y])).map h =
      (x :: p1).map h ++ [h y] by simp, List.map_append, List.reverse_append]
    simp [hry]
  have hrp : PreHomRing rc h rx rp := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hrr, ← List.reverse_cons, List.isChain_reverse, List.map_cons,
        List.isChain_cons_cons]
      refine ⟨?_, ?_⟩
      · change Gc.cface (Gc.edge (Gc.edge x)) ry
        rw [e2c]
        exact xFry
      · rw [← List.map_cons, List.isChain_map]
        refine (hQ.prefix ⟨[y], rfl⟩).imp fun a b hab => ?_
        change Gc.cface (Gc.edge (Gc.edge b)) (Gc.edge a)
        rw [e2c]
        exact cface_symm hab
    · intro v hv
      rw [hrr] at hv
      simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hv
      rcases hv with ⟨z, hz, rfl⟩ | rfl
      · exact hkeQ z hz
      · exact hkry
    · rw [hmap, scycle_rotate]
      exact scycle_revRing hm.plain URhp
  have hnL : ¬ Gc.rlink ((rx :: rp).getLast (List.cons_ne_nil _ _)) rx := by
    rw [hrx_last, hrx_head]
    intro hr
    have h1 : Gc.cface (Gc.edge ry) y := cface_trans hr hwy
    have hkery : Gc.kernel rc (Gc.edge ry) := kernel_of_cface hky (cface_symm h1)
    have e1 : h (Gc.edge ry) = h y := by
      rw [embed_functor hm he hpre hkry hkery, hry, e2m]
    have e2 := cface_inj_preembedding hpre hkery h1 e1
    apply hL
    change Gc.cface (Gc.edge y) x
    rw [← e2, e2c]
    exact cface_symm xFry
  have hpR : Gm.properRing ((x :: (p1 ++ [y])).map h) := by
    rcases p1 with _ | ⟨b, p1⟩
    · change Gm.edge (h x) ≠ h y
      intro e
      have hxy : Gc.rlink x y := List.isChain_pair.1 xRp
      have hkex : Gc.kernel rc (Gc.edge x) := kernel_of_cface hky (cface_symm hxy)
      have e2 := cface_inj_preembedding hpre hkex hxy
        (by rw [embed_functor hm he hpre hkx hkex, e])
      apply hL
      change Gc.cface (Gc.edge y) x
      rw [← e2, e2c]
      exact Gc.cface_refl x
    · exact properRing_of_three_le (by simp)
  have hlen' : (rx :: rp).length = (x :: (p1 ++ [y])).length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.length_rotate, revRing, List.length_reverse] at this
    exact this
  apply hnL
  refine rlink_of_homRing_five hm he hpre hB hrp ?_
  have hB' := hB _ (by simp at hlen ⊢; omega) URhp
  unfold nontrivialRing at hB'
  have e1 : Gm.fcard (Gm.diskF ((rx :: rp).map h)) =
      Gm.fcard (Gm.diskFC ((x :: (p1 ++ [y])).map h)) := by
    congr 1
    funext v
    rw [hmap, diskF_rotate, diskF_revRing hgeo URhp hpR]
    rfl
  rw [e1, hlen']
  rw [List.length_map] at hB'
  omega

include hm he hpre in
/-- The path simplification of Gonthier's `embed_full`: a kernel path of at most five steps can
be shortened to one with the same ends whose image is face-simple. -/
theorem simplify_homPath (hB : Gm.BirkhoffProperty) : ∀ (p : List Gc.Dart) (x0 : Gc.Dart),
    List.IsChain Gc.rlink (x0 :: p) → (∀ z ∈ p, Gc.kernel rc z) → p.length ≤ 5 →
    ∃ q : List Gc.Dart, List.IsChain Gc.rlink (x0 :: q) ∧
      (x0 :: q).getLast (List.cons_ne_nil _ _) = (x0 :: p).getLast (List.cons_ne_nil _ _) ∧
      (∀ z ∈ q, Gc.kernel rc z) ∧ Gm.Simple (q.map h) ∧ q.length ≤ p.length
  | [], _, _, _, _ => ⟨[], List.IsChain.singleton _, rfl, by simp, List.Pairwise.nil, le_rfl⟩
  | x1 :: p', x0, hc, hp, hlen => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨x0Rx1, hc'⟩ := hc
    have ac_x1 := hp x1 List.mem_cons_self
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := simplify_homPath hB p' x1 hc'
      (fun z hz => hp z (List.mem_cons_of_mem _ hz)) (by simp at hlen; omega)
    by_cases hF : Gm.fband (q.map h) (h x1)
    · obtain ⟨hx2', hx2mem, hx2F⟩ := hF
      obtain ⟨x2, q_x2, rfl⟩ := List.mem_map.1 hx2mem
      have ac_x2 := hq3 x2 q_x2
      obtain ⟨x3, x2Fx3, eq_hx13⟩ := exists_cface_preembedding hpre ac_x2 (cface_symm hx2F)
      have ac_x3 : Gc.kernel rc x3 := kernel_of_cface ac_x2 x2Fx3
      obtain ⟨q1, q2, rfl⟩ := List.append_of_mem q_x2
      by_cases eq13 : x1 = x3
      · subst eq13
        refine ⟨x2 :: q2, ?_, ?_, fun z hz => hq3 z (by simp at hz ⊢; tauto), ?_, ?_⟩
        · rw [List.isChain_cons_cons]
          exact ⟨(rlink_of_cface_right (cface_symm x2Fx3)).1 x0Rx1,
            hq1.suffix ⟨x1 :: q1, by simp⟩⟩
        · rw [show (x0 :: x1 :: p').getLast (List.cons_ne_nil _ _) =
            (x1 :: p').getLast (List.cons_ne_nil _ _) from List.getLast_cons_cons, ← hq2]
          simp
        · exact List.Pairwise.sublist (by simp) hq4
        · simp at hq5 ⊢
          omega
      · exfalso
        rcases q1 with _ | ⟨x, q'⟩
        · have hx12 : Gc.rlink x1 x2 := (List.isChain_cons_cons.1 hq1).1
          have hke : Gc.kernel rc (Gc.edge x1) := kernel_of_cface ac_x2 (cface_symm hx12)
          have h1 := cface_preembedding hpre hke hx12
          rw [embed_functor hm he hpre ac_x1 hke] at h1
          exact hm.bridgeless _ (cface_trans hx2F (cface_symm h1))
        · have ac_x : Gc.kernel rc x := hq3 x (by simp)
          rw [List.cons_append, List.isChain_cons_cons] at hq1
          obtain ⟨x1Rx, hq1'⟩ := hq1
          have hring := intro_preHomRing hm he hpre (x := x) (p := q' ++ [x3])
            (isChain_snoc_congr (fun c hc => (rlink_of_cface_right x2Fx3).1 hc) q'
              (hq1'.prefix ⟨q2, by simp⟩))
            (by
              rw [show (x :: (q' ++ [x3])).getLast (List.cons_ne_nil _ _) = x3 by simp, eq_hx13]
              exact rlink_preembedding hm he hpre ac_x1 ac_x x1Rx)
            (by
              intro v hv
              simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | hv | rfl
              · exact ac_x
              · exact hq3 v (by simp [hv])
              · exact ac_x3)
            (by
              rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append,
                eq_hx13, simple_snoc_congr hx2F]
              exact List.Pairwise.sublist (by simp) hq4)
          have hR := rlink_of_homRing hm he hpre hB hring (by simp at hq5 hlen ⊢; omega)
          rw [show (x :: (q' ++ [x3])).getLast (List.cons_ne_nil _ _) = x3 by simp] at hR
          have hke3 : Gc.kernel rc (Gc.edge x3) := kernel_of_cface ac_x (cface_symm hR)
          have hke1 : Gc.kernel rc (Gc.edge x1) := kernel_of_cface ac_x (cface_symm x1Rx)
          refine eq13 (Gc.edge_injective (cface_inj_preembedding hpre hke1
            (cface_trans x1Rx (cface_symm hR)) ?_))
          rw [embed_functor hm he hpre ac_x1 hke1, embed_functor hm he hpre ac_x3 hke3,
            eq_hx13]
    · refine ⟨x1 :: q, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_cons_cons]
        exact ⟨x0Rx1, hq1⟩
      · rw [List.getLast_cons_cons, List.getLast_cons_cons, hq2]
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ac_x1
        · exact hq3 z hz
      · rw [List.map_cons, simple_cons]
        exact ⟨hF, hq4⟩
      · simp
        omega

include hm he hpre in
/-- Gonthier's `embed_full`: the preembedding maps edges of the kernel to edges only. -/
theorem embed_full (hB : Gm.BirkhoffProperty) {x1 x2 : Gc.Dart} (hx1 : Gc.kernel rc x1)
    (hx2 : Gc.kernel rc x2) (e : Gm.edge (h x1) = h x2) : Gc.edge x1 = x2 := by
  by_contra hne
  have e2c := he.plain.edge_edge
  -- a path from `edge x1` to `x2` through the centre of the kernel
  obtain ⟨x0, hx0, hrad⟩ := he.kernel_radius2
  obtain ⟨z1, hz1, ⟨t1, x1Ft1, t1Rz1⟩, ⟨s1, x0Fs1, s1Rz1⟩⟩ := hrad x1 hx1
  obtain ⟨z2, hz2, ⟨t2, x2Ft2, t2Rz2⟩, ⟨s2, x0Fs2, s2Rz2⟩⟩ := hrad x2 hx2
  have hc : List.IsChain Gc.rlink
      (Gc.edge x1 :: [t1, Gc.edge s1, s2, Gc.edge t2, x2]) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change Gc.cface (Gc.edge (Gc.edge x1)) t1
      rw [e2c]
      exact x1Ft1
    · exact cface_trans t1Rz1 (cface_symm s1Rz1)
    · change Gc.cface (Gc.edge (Gc.edge s1)) s2
      rw [e2c]
      exact cface_trans (cface_symm x0Fs1) x0Fs2
    · exact cface_trans s2Rz2 (cface_symm t2Rz2)
    · change Gc.cface (Gc.edge (Gc.edge t2)) x2
      rw [e2c]
      exact cface_symm x2Ft2
  have hp : ∀ z ∈ [t1, Gc.edge s1, s2, Gc.edge t2, x2], Gc.kernel rc z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact kernel_of_cface hx1 x1Ft1
    · exact kernel_of_cface hz1 (cface_symm s1Rz1)
    · exact kernel_of_cface hx0 x0Fs2
    · exact kernel_of_cface hz2 (cface_symm t2Rz2)
    · exact hx2
  obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := simplify_homPath hm he hpre hB _ _ hc hp (by simp)
  have hL : (Gc.edge x1 :: q).getLast (List.cons_ne_nil _ _) = x2 := by rw [hq2]; simp
  rcases q with _ | ⟨x, q'⟩
  · exact hne hL
  rw [List.isChain_cons_cons] at hq1
  have ac_x := hq3 x List.mem_cons_self
  have hring := intro_preHomRing hm he hpre (x := x) (p := q') hq1.2
    (by
      rw [List.getLast_cons_cons] at hL
      rw [hL]
      change Gm.cface (Gm.edge (h x2)) (h x)
      rw [← e, hm.plain.edge_edge]
      have h1 : Gc.cface x1 x := by
        have := hq1.1
        change Gc.cface (Gc.edge (Gc.edge x1)) x at this
        rwa [e2c] at this
      exact cface_preembedding hpre hx1 h1)
    hq3 hq4
  have hR := rlink_of_homRing hm he hpre hB hring (by simp at hq5; omega)
  rw [List.getLast_cons_cons] at hL
  rw [hL] at hR
  have hke2 : Gc.kernel rc (Gc.edge x2) := kernel_of_cface ac_x (cface_symm hR)
  have h1 : Gc.cface (Gc.edge x2) x1 := by
    have := hq1.1
    change Gc.cface (Gc.edge (Gc.edge x1)) x at this
    rw [e2c] at this
    exact cface_trans hR (cface_symm this)
  have e1 : h (Gc.edge x2) = h x1 := by
    rw [embed_functor hm he hpre hx2 hke2, ← e, hm.plain.edge_edge]
  exact hne (by rw [← cface_inj_preembedding hpre hke2 h1 e1, e2c])

end HomRing

end Hypermap

end MetaMathlibExt.FourColor
