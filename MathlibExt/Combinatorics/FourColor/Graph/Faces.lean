/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Rotation
public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity

/-!
# Faces of planar rotation systems of 3-connected graphs

For a rotation system `R` of `G`, the face permutation `faceRot R` sends a dart `d` to the
reversal of `R.rot d`; its orbits are the faces of the hypermap of `R`. When the hypermap is
planar and `G` is 3-connected:

* `not_sameCycle_faceRot`: no face passes twice through a vertex;
* `faceRot_two_faces`: two faces through a vertex `z` meet again at a vertex `u` only when they
  are consecutive around `z` and `u` is the neighbour of `z` on the dart between them.

Both follow from the Euler inequality: splitting a vertex at two darts of one face raises the
Euler sum by `2`, so the components must increase, and a connectivity argument rules that out.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Components of maps of graphs -/

/-- Darts in one cycle of `n` are linked in the hypermap of `n`. -/
theorem eqvGen_glink_of_sameCycle (n : Perm G.Dart) {d d' : G.Dart} (h : n.SameCycle d d') :
    Relation.EqvGen (Hypermap.ofPerms (dartSymm G) n).glink d d' := by
  have h' := (sameCycle_iff_eqvGen n d d').mp h
  clear h
  induction h' with
  | rel u v huv => exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl huv))
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- A dart is linked to its reversal. -/
theorem eqvGen_glink_symm (n : Perm G.Dart) (d : G.Dart) :
    Relation.EqvGen (Hypermap.ofPerms (dartSymm G) n).glink d d.symm :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- **Connectivity of a map.** Let `n` be a permutation of the darts of `G` and `S` a set of
vertices with `G - S` preconnected, such that the darts leaving each vertex outside `S` lie in
one cycle of `n`, and every dart with both ends in `S` is, possibly after reversal, in an
`n`-cycle with a dart whose head lies outside `S`. Then the hypermap of `n` has at most one
component. -/
theorem numComponents_ofPerms_le_one (n : Perm G.Dart) (S : Set V)
    (h₁ : ∀ d d' : G.Dart, d.fst ∉ S → d.fst = d'.fst → n.SameCycle d d')
    (h₂ : (G.induce Sᶜ).Preconnected)
    (h₃ : ∀ d : G.Dart, d.fst ∈ S → d.snd ∈ S →
      ∃ d', (n.SameCycle d d' ∨ n.SameCycle d.symm d') ∧ d'.snd ∉ S) :
    (Hypermap.ofPerms (dartSymm G) n).numComponents ≤ 1 := by
  set M := Hypermap.ofPerms (dartSymm G) n
  let r : G.Dart → G.Dart → Prop := Relation.EqvGen M.glink
  have hr_trans : ∀ {a b c}, r a b → r b c → r a c := fun h h' => h.trans _ _ _ h'
  -- darts leaving vertices outside `S` are linked
  have hout : ∀ d d' : G.Dart, d.fst ∉ S → d'.fst ∉ S → r d d' := by
    intro d d' hd hd'
    obtain ⟨p⟩ := h₂ ⟨d.fst, hd⟩ ⟨d'.fst, hd'⟩
    suffices key : ∀ (a b : (Sᶜ : Set V)) (p : (G.induce Sᶜ).Walk a b) (d d' : G.Dart),
        d.fst = a → d'.fst = b → r d d' from key _ _ p d d' rfl rfl
    intro a b p
    induction p with
    | nil =>
      rename_i a
      intro d d' hd hd'
      exact eqvGen_glink_of_sameCycle n (h₁ d d' (by rw [hd]; exact a.2) (hd.trans hd'.symm))
    | cons h q ih =>
      rename_i a c b
      intro d d' hd hd'
      let c₀ : G.Dart := ⟨((a : V), (c : V)), h⟩
      have h1 : r d c₀ := eqvGen_glink_of_sameCycle n (h₁ d c₀ (hd ▸ a.2) hd)
      exact hr_trans h1 (hr_trans (eqvGen_glink_symm n c₀) (ih c₀.symm d' rfl hd'))
  -- every dart is linked to a dart leaving a vertex outside `S`
  have hany : ∀ d : G.Dart, ∃ d', d'.fst ∉ S ∧ r d d' := by
    intro d
    by_cases hd : d.fst ∈ S
    · by_cases hd' : d.snd ∈ S
      · obtain ⟨d', hdd' | hdd', hd's⟩ := h₃ d hd hd'
        · exact ⟨d'.symm, hd's, hr_trans (eqvGen_glink_of_sameCycle n hdd')
            (eqvGen_glink_symm n d')⟩
        · exact ⟨d'.symm, hd's, hr_trans (eqvGen_glink_symm n d)
            (hr_trans (eqvGen_glink_of_sameCycle n hdd') (eqvGen_glink_symm n d'))⟩
      · exact ⟨d.symm, hd', eqvGen_glink_symm n d⟩
    · exact ⟨d, hd, Relation.EqvGen.refl _⟩
  unfold Hypermap.numComponents
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun q₁ q₂ => ?_⟩
  induction q₁ using Quotient.inductionOn with
  | h x =>
    induction q₂ using Quotient.inductionOn with
    | h y =>
      obtain ⟨x', hx', hxx'⟩ := hany x
      obtain ⟨y', hy', hyy'⟩ := hany y
      exact Quotient.sound (hr_trans hxx' (hr_trans (hout x' y' hx' hy') hyy'.symm))

/-- If two permutations agree along the cycle of `d` under the first, then every point of that
cycle lies in the cycle of `d` under the second. -/
theorem sameCycle_of_agree {α : Type*} [Finite α] {σ σ' : Perm α} {d d' : α}
    (h : ∀ x, σ.SameCycle d x → σ' x = σ x) (hd : σ.SameCycle d d') : σ'.SameCycle d d' := by
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  have key : ∀ j : ℕ, (σ' ^ j) d = (σ ^ j) d := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      exact h _ ⟨j, by simp⟩
  exact ⟨k, by rw [zpow_natCast, key]⟩

namespace RotationSystem

variable (R : RotationSystem G)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Face permutation.** $\varphi(d) = \overline{\rho(d)}$, the reversal of the rotation of
$d$. Its orbits are the faces of the hypermap of the rotation system. -/
def faceRot : Perm G.Dart := dartSymm G * R.rot

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The face rotation: $\varphi(d) = \overline{\rho(d)}$. -/
@[simp] theorem faceRot_apply (d : G.Dart) : R.faceRot d = (R.rot d).symm := rfl

/-- The hypermap of a rotation system is $\mathrm{ofPerms}(d \mapsto \bar d, \rho)$. -/
theorem toHypermap_eq : R.toHypermap = Hypermap.ofPerms (dartSymm G) R.rot := rfl

/-- A split of a planar rotation system that raises the Euler sum by at least `2` creates a new
component. -/
theorem two_le_numComponents_of_split (hp : R.toHypermap.Planar) (d₀ : G.Dart)
    (n : Perm G.Dart)
    (hn : numOrbits (dartSymm G) + numOrbits R.rot + numOrbits (dartSymm G * R.rot) + 2 ≤
      numOrbits (dartSymm G) + numOrbits n + numOrbits (dartSymm G * n)) :
    2 ≤ (Hypermap.ofPerms (dartSymm G) n).numComponents := by
  have h1 := (Hypermap.planar_iff_eulerLhs_eq _).mp hp
  rw [toHypermap_eq, Hypermap.eulerLhs_ofPerms, Hypermap.eulerRhs_ofPerms] at h1
  have h2 := (Hypermap.ofPerms (dartSymm G) n).even_genus.1
  rw [Hypermap.eulerLhs_ofPerms, Hypermap.eulerRhs_ofPerms] at h2
  have h3 := Hypermap.one_le_numComponents (Hypermap.ofPerms (dartSymm G) R.rot) d₀
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The rotation has no fixed point at a vertex of degree at least two. -/
theorem rot_ne_self_of_adj {d : G.Dart} {w : V} (hw : G.Adj d.fst w) (hne : w ≠ d.snd) :
    R.rot d ≠ d := by
  intro h
  let d' : G.Dart := ⟨(d.fst, w), hw⟩
  have hs := R.sameCycle d d' rfl
  have : d = d' := (hs.eq_of_left h)
  exact hne (congrArg (fun x : G.Dart => x.snd) this).symm

/-- **A face does not pass twice through a vertex.** In a planar rotation system of a
3-connected graph, two distinct darts leaving the same vertex lie in different faces. -/
theorem not_sameCycle_faceRot (hG : G.IsVertexConnected 3) (hp : R.toHypermap.Planar)
    {a b : G.Dart} (hab : a ≠ b) (hfst : a.fst = b.fst) : ¬ R.faceRot.SameCycle a b := by
  intro hf
  set n := R.rot * swap a b with hndef
  have hsplit := eulerRhs_split (dartSymm G) R.rot hab (R.sameCycle a b hfst) hf
  have h2 := R.two_le_numComponents_of_split hp a n (by rw [hndef, ← hsplit])
  have h1 : (Hypermap.ofPerms (dartSymm G) n).numComponents ≤ 1 := by
    refine numComponents_ofPerms_le_one n {a.fst} ?_ ?_ ?_
    · intro d d' hd hdd'
      refine sameCycle_of_agree (fun x hx => ?_) (R.sameCycle d d' hdd')
      have hx' : x.fst ≠ a.fst := by rw [← R.fst_eq_of_sameCycle hx]; simpa using hd
      have hxa : x ≠ a := fun h => hx' (h ▸ rfl)
      have hxb : x ≠ b := fun h => hx' (h ▸ hfst.symm)
      simp [hndef, swap_apply_of_ne_of_ne hxa hxb]
    · have h := hG.connected_compl_singleton (by omega) a.fst
      rw [Finset.coe_singleton] at h
      exact h.preconnected
    · intro d hd hd'
      simp only [Set.mem_singleton_iff] at hd hd'
      exact absurd (hd.trans hd'.symm) d.fst_ne_snd
  omega

/-- **Two faces through a vertex.** In a planar rotation system of a 3-connected graph, let
$t \ne t'$ leave the vertex $z$, and let the faces of $t$ and $t'$ both pass through a vertex
$u \ne z$, at darts $s$ and $s'$ leaving $u$. Then one of $t, t'$ follows the other in the
rotation around $z$ and points to $u$. -/
theorem faceRot_two_faces (hG : G.IsVertexConnected 3) (hp : R.toHypermap.Planar)
    {t t' s s' : G.Dart} (htt' : t ≠ t') (hz : t.fst = t'.fst) (hs : s.fst = s'.fst)
    (hu : s.fst ≠ t.fst) (hts : R.faceRot.SameCycle t s) (hts' : R.faceRot.SameCycle t' s') :
    (t = R.rot t' ∧ t.snd = s.fst) ∨ (t' = R.rot t ∧ t'.snd = s.fst) := by
  by_contra hno
  push Not at hno
  have hnf : ¬ R.faceRot.SameCycle t t' := R.not_sameCycle_faceRot hG hp htt' hz
  have hss' : s ≠ s' := by
    rintro rfl
    exact hnf (hts.trans hts'.symm)
  set n₁ := R.rot * swap t t' with hn₁def
  set n₂ := n₁ * swap s s' with hn₂def
  have hst : s ≠ t := fun h => hu (h ▸ rfl)
  have hst' : s ≠ t' := fun h => hu (h ▸ hz.symm)
  have hs't : s' ≠ t := fun h => hu (hs.trans (h ▸ rfl))
  have hs't' : s' ≠ t' := fun h => hu (hs.trans (h ▸ hz.symm))
  -- the node counts
  have hn₁ : numOrbits n₁ = numOrbits R.rot + 1 :=
    numOrbits_mul_swap_of_sameCycle (R.sameCycle t t' hz) htt'
  have hagree₁ : ∀ x : G.Dart, x.fst ≠ t.fst → n₁ x = R.rot x := by
    intro x hx
    have hxt : x ≠ t := fun h => hx (h ▸ rfl)
    have hxt' : x ≠ t' := fun h => hx (h ▸ hz.symm)
    simp [hn₁def, swap_apply_of_ne_of_ne hxt hxt']
  have hn₁ss' : n₁.SameCycle s s' := by
    refine sameCycle_of_agree (fun x hx => hagree₁ x ?_) (R.sameCycle s s' hs)
    rw [← R.fst_eq_of_sameCycle hx]
    exact hu
  have hn₂ : numOrbits n₂ = numOrbits n₁ + 1 := numOrbits_mul_swap_of_sameCycle hn₁ss' hss'
  -- the face counts
  have hface : dartSymm G * n₂ = R.faceRot * swap t t' * swap s s' := by
    simp only [hn₂def, hn₁def, faceRot, mul_assoc]
  have hf₁ : numOrbits (R.faceRot * swap t t') + 1 = numOrbits R.faceRot :=
    numOrbits_mul_swap_of_not_sameCycle hnf
  have hf₁ss' : (R.faceRot * swap t t').SameCycle s s' :=
    ((sameCycle_mul_swap_of_not_sameCycle hnf hts).symm.trans (sameCycle_mul_swap_self hnf)).trans
      (sameCycle_mul_swap_of_not_sameCycle hnf hts')
  have hf₂ : numOrbits (R.faceRot * swap t t' * swap s s') =
      numOrbits (R.faceRot * swap t t') + 1 := numOrbits_mul_swap_of_sameCycle hf₁ss' hss'
  have h2 := R.two_le_numComponents_of_split hp t n₂ (by
    rw [hface, hf₂, hn₂, hn₁]
    change _ ≤ _ + _ + numOrbits (R.faceRot * swap t t') + 1
    simp only [faceRot] at hf₁ ⊢
    omega)
  -- connectivity of the split map
  have hS : ∀ x : G.Dart, x.fst ∉ ({t.fst, s.fst} : Set V) → n₂ x = R.rot x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hxs : x ≠ s := fun h => hx.2 (h ▸ rfl)
    have hxs' : x ≠ s' := fun h => hx.2 (h ▸ hs.symm)
    rw [hn₂def, Perm.mul_apply, swap_apply_of_ne_of_ne hxs hxs']
    exact hagree₁ x hx.1
  have h1 : (Hypermap.ofPerms (dartSymm G) n₂).numComponents ≤ 1 := by
    refine numComponents_ofPerms_le_one n₂ {t.fst, s.fst} ?_ ?_ ?_
    · intro d d' hd hdd'
      refine sameCycle_of_agree (fun x hx => hS x ?_) (R.sameCycle d d' hdd')
      rw [← R.fst_eq_of_sameCycle hx]
      exact hd
    · have hcard : ({t.fst, s.fst} : Finset V).card < 3 :=
        (Finset.card_le_two).trans_lt (by omega)
      have h := hG.connected_induce_compl _ hcard
      rw [Finset.coe_insert, Finset.coe_singleton] at h
      exact h.preconnected
    · intro d hd hd'
      obtain ⟨e, he, hez, heu⟩ : ∃ e : G.Dart, (e = d ∨ e = d.symm) ∧ e.fst = t.fst ∧
          e.snd = s.fst := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd hd'
        rcases hd with hd | hd <;> rcases hd' with hd' | hd'
        · exact absurd (hd.trans hd'.symm) d.fst_ne_snd
        · exact ⟨d, Or.inl rfl, hd, hd'⟩
        · exact ⟨d.symm, Or.inr rfl, hd', hd⟩
        · exact absurd (hd.trans hd'.symm) d.fst_ne_snd
      have hes : e ≠ s := fun h => hu (h ▸ hez)
      have hes' : e ≠ s' := fun h => hu (hs.trans (h ▸ hez))
      have hn₂e : n₂ e = n₁ e := by
        rw [hn₂def, Perm.mul_apply, swap_apply_of_ne_of_ne hes hes']
      have hfst : (n₂ e).fst = t.fst := by
        rw [hn₂e, hn₁def, Perm.mul_apply, R.fst_rot]
        by_cases h1 : e = t
        · rw [h1, swap_apply_left]
          exact hz.symm
        by_cases h2 : e = t'
        · rw [h2, swap_apply_right]
        rw [swap_apply_of_ne_of_ne h1 h2]
        exact hez
      have hne : n₂ e ≠ e := by
        rw [hn₂e, hn₁def, Perm.mul_apply]
        by_cases h1 : e = t
        · rw [h1, swap_apply_left]
          intro h
          exact hno.1 h.symm (h1 ▸ heu)
        by_cases h2 : e = t'
        · rw [h2, swap_apply_right]
          intro h
          exact hno.2 h.symm (h2 ▸ heu)
        rw [swap_apply_of_ne_of_ne h1 h2]
        have hor : t.snd ≠ s.fst ∨ t'.snd ≠ s.fst := by
          by_contra hc
          push Not at hc
          exact htt' (Dart.ext _ _ (Prod.ext hz (hc.1.trans hc.2.symm)))
        rcases hor with h | h
        · exact R.rot_ne_self_of_adj (w := t.snd) (by rw [hez]; exact t.adj) (by rwa [heu])
        · exact R.rot_ne_self_of_adj (w := t'.snd) (by rw [hez, hz]; exact t'.adj)
            (by rwa [heu])
      refine ⟨n₂ e, ?_, ?_⟩
      · rcases he with rfl | rfl
        · exact Or.inl (SameCycle.refl _ _).apply_right
        · exact Or.inr (SameCycle.refl _ _).apply_right
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨fun h => (n₂ e).fst_ne_snd (hfst.trans h.symm), fun h => hne ?_⟩
        exact Dart.ext _ _ (Prod.ext (hfst.trans hez.symm) (h.trans heu.symm))
  omega

end RotationSystem

end MetaMathlibExt.FourColor
