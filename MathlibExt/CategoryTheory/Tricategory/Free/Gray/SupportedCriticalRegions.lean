/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Free.Gray.SupportedCrossingWords

/-!
# Actual different-strand critical regions for original crossing words

Inverse cancellation, distant interchange and three-strand regions are
restricted to their genuine original strand supports. In particular the
overlap region retains three different original strands. Every local
decreasing peak has actual supported paths into a common endpoint and a
source relation built only from these regions.

The well-founded decreasing-path coherence proof preserves those
supports throughout. No arbitrary parallel-path equality is assumed.
-/

@[expose] public section

namespace CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

open CrossingWordReduction CrossingCriticalPairs CrossingPathCoherence

/-- The actual supported source relation contains only original inverse/distant/three-strand regions and context
laws. -/
inductive Rel (strand : Strand) : ∀ {l m : List Nat}, CrossingPaths.Path l m → CrossingPaths.Path l m → Prop
  | refl {l m : List Nat} (p : CrossingPaths.Path l m) : Rel strand p p
  | symm {l m : List Nat} {p q : CrossingPaths.Path l m} : Rel strand p q → Rel strand q p
  | trans {l m : List Nat} {p q r : CrossingPaths.Path l m} : Rel strand p q → Rel strand q r → Rel strand p r
  | comp_left {l m n : List Nat} {p q : CrossingPaths.Path l m} (r : CrossingPaths.Path m n) :
      Rel strand p q → Rel strand (p.comp r) (q.comp r)
  | comp_right {l m n : List Nat} (p : CrossingPaths.Path l m) {q r : CrossingPaths.Path m n} :
      Rel strand q r → Rel strand (p.comp q) (p.comp r)
  | prefix (a : Nat) {l m : List Nat} {p q : CrossingPaths.Path l m} :
      Rel strand p q → Rel strand (prefixPath [a] p) (prefixPath [a] q)
  | inverse {l m : List Nat} (c : Crossing l m) (hc : Supported strand c) :
      Rel strand ((CrossingPaths.single c).comp (CrossingPaths.single c.reverse)) (.nil l)
  | distant (p q r : List Nat) (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d)
      (hsab : strand a ≠ strand b) (hscd : strand c ≠ strand d) :
      Rel strand (CrossingPaths.distantLeft p q r a b c d hab hcd)
        (CrossingPaths.distantRight p q r a b c d hab hcd)
  | braid (p q : List Nat) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hsab : strand a ≠ strand b) (hsac : strand a ≠ strand c) (hsbc : strand b ≠ strand c) :
      Rel strand (CrossingPaths.braidLeft p q a b c hab hac hbc)
        (CrossingPaths.braidRight p q a b c hab hac hbc)

/-- Every supported original relation remains a genuine literal source relation. -/
theorem Rel.toContext {strand : Strand} {l m : List Nat} {p q : CrossingPaths.Path l m}
    (h : Rel strand p q) : ContextRel p q := by
  induction h with
  | refl p => exact .refl p
  | symm h ih => exact .symm ih
  | trans h k ih ik => exact .trans ih ik
  | comp_left r h ih => exact .comp_left r ih
  | comp_right p h ih => exact .comp_right p ih
  | «prefix» a h ih => exact .prefix a ih
  | inverse c hc => exact .base (.inverse c)
  | distant p q r a b c d hab hcd hsab hscd => exact .base (.distant p q r a b c d hab hcd)
  | braid p q a b c hab hac hbc hsab hsac hsbc => exact .base (.braid p q a b c hab hac hbc)

private theorem prefix_transport (ctx : List Nat) {l m l' m' : List Nat}
    (hl : l = l') (hm : m = m') (c : Crossing l m) (c' : Crossing l' m') (hc : HEq c c') :
    HEq (CrossingPaths.Crossing.prefix ctx c) (CrossingPaths.Crossing.prefix ctx c') := by
  subst l'
  subst m'
  cases eq_of_heq hc
  rfl

private theorem prefix_swap_heq (ctx p q : List Nat) (a b : Nat) (h : a ≠ b) :
    HEq (CrossingPaths.Crossing.prefix ctx (Crossing.swap p q a b h))
      (Crossing.swap (ctx ++ p) q a b h) := by
  simp only [CrossingPaths.Crossing.prefix]
  exact cast_heq _ _

private theorem prefix_prefix (a b : Nat) {l m : List Nat} (c : Crossing l m) :
    CrossingPaths.Crossing.prefix [a] (CrossingPaths.Crossing.prefix [b] c) =
      CrossingPaths.Crossing.prefix [a, b] c := by
  cases c with
  | swap p q d e h =>
    have hb := prefix_swap_heq [b] p q d e h
    have ht := prefix_transport [a]
      (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
      (CrossingPaths.Crossing.prefix [b] (Crossing.swap p q d e h))
      (Crossing.swap ([b] ++ p) q d e h) hb
    have ha := prefix_swap_heq [a] ([b] ++ p) q d e h
    have hab := prefix_swap_heq [a, b] p q d e h
    exact eq_of_heq (ht.trans (ha.trans hab.symm))

private def crossing_strands (strand : Strand) : ∀ {l m : List Nat}, Crossing l m → Prop
  | _, _, .swap _ _ a b _ => strand a ≠ strand b

private theorem distant_supported (strand : Strand) (a b : Nat) {l m : List Nat} (s : Swap l m)
    (hs : Decreases s) (hab : b < a) (hl : Ordered strand (a :: b :: l)) :
    Rel strand
      ((CrossingPaths.single (headSwap a b l hab).crossing).comp
        (CrossingPaths.single (Swap.tail b (Swap.tail a s)).crossing))
      ((CrossingPaths.single (Swap.tail a (Swap.tail b s)).crossing).comp
        (CrossingPaths.single (headSwap a b m hab).crossing)) := by
  have hsab := inversion_different_strands strand [] l a b hl hab
  have hsc := decreases_supported strand s hs hl.tail.tail
  obtain ⟨p, q, c, d, hcd, el, em, ec⟩ := swap_context s
  cases el
  cases em
  have readSupport {l m : List Nat} {k : Crossing l m} (hk : Supported strand k) :
      crossing_strands strand k := by
    cases hk with
    | swap _ _ _ _ _ hkv => exact hkv
  have hscd := readSupport hsc
  rw [eq_of_heq ec] at hscd
  change strand c ≠ strand d at hscd
  change Rel strand
    ((CrossingPaths.single (Crossing.swap [] (p ++ c :: d :: q) a b (Nat.ne_of_gt hab))).comp
      (CrossingPaths.single (CrossingPaths.Crossing.prefix [b]
        (CrossingPaths.Crossing.prefix [a] s.crossing))))
    ((CrossingPaths.single (CrossingPaths.Crossing.prefix [a]
      (CrossingPaths.Crossing.prefix [b] s.crossing))).comp
      (CrossingPaths.single (Crossing.swap [] (p ++ d :: c :: q) a b (Nat.ne_of_gt hab))))
  rw [eq_of_heq ec, prefix_prefix, prefix_prefix]
  simpa only [CrossingPaths.Crossing.prefix, CrossingPaths.single, CrossingPaths.Path.comp,
    CrossingPaths.distantLeft, CrossingPaths.distantRight, List.nil_append, List.singleton_append,
    List.cons_append, List.append_assoc] using
    Rel.distant (strand := strand) [] p q a b c d (Nat.ne_of_gt hab) hcd hsab hscd

private theorem overlap_supported (strand : Strand) (a b c : Nat) (q : List Nat)
    (hab : b < a) (hbc : c < b) (hl : Ordered strand (a :: b :: c :: q)) :
    Rel strand
      ((CrossingPaths.single (headSwap a b (c :: q) hab).crossing).comp
        (overlapLeft a b c q hab hbc).toPath)
      ((CrossingPaths.single (Swap.tail a (headSwap b c q hbc)).crossing).comp
        (overlapRight a b c q hab hbc).toPath) := by
  obtain ⟨hsab, hsac, hsbc⟩ := overlap_different_strands strand [] q a b c hl hab hbc
  simpa only [overlapLeft, overlapRight, DownPath.toPath, headSwap, Swap.crossing,
    CrossingPaths.Crossing.prefix, CrossingPaths.single, CrossingPaths.Path.comp,
    CrossingPaths.braidLeft, CrossingPaths.braidRight, List.nil_append,
    List.singleton_append, List.append_assoc] using
    Rel.braid (strand := strand) [] q a b c (Nat.ne_of_gt hab) (Nat.ne_of_gt (Nat.lt_trans hbc hab))
      (Nat.ne_of_gt hbc) hsab hsac hsbc

/-- Each real original decreasing peak has supported decreasing tails and a genuine supported source critical-region
relation. -/
theorem local_supported_region (strand : Strand) {l m n : List Nat} (s : Swap l m) (t : Swap l n)
    (hs : Decreases s) (ht : Decreases t) (hl : Ordered strand l) :
    ∃ (z : List Nat) (p : DownPath m z) (q : DownPath n z),
      Rel strand ((CrossingPaths.single s.crossing).comp p.toPath)
        ((CrossingPaths.single t.crossing).comp q.toPath) := by
  induction hs generalizing n with
  | head a b q hab =>
    cases ht with
    | head a b q hab' => exact ⟨b :: a :: q, .nil _, .nil _, .refl _⟩
    | tail a ht =>
      cases ht with
      | head b c q hbc =>
        exact ⟨c :: b :: a :: q, overlapLeft a b c q hab hbc,
          overlapRight a b c q hab hbc, overlap_supported strand a b c q hab hbc hl⟩
      | tail b ht =>
        refine ⟨b :: a :: _, ((DownPath.cons _ ht (.nil _)).prefix a).prefix b,
          .cons (headSwap a b _ hab) (headSwap_decreases a b _ hab) (.nil _), ?_⟩
        exact distant_supported strand a b _ ht hab hl
  | tail a hs ih =>
    cases ht with
    | head a b q hab =>
      cases hs with
      | head b c q hbc =>
        exact ⟨c :: b :: a :: q, overlapRight a b c q hab hbc,
          overlapLeft a b c q hab hbc, .symm (overlap_supported strand a b c q hab hbc hl)⟩
      | tail b hs =>
        refine ⟨b :: a :: _, .cons (headSwap a b _ hab) (headSwap_decreases a b _ hab) (.nil _),
          ((DownPath.cons _ hs (.nil _)).prefix a).prefix b, ?_⟩
        exact .symm (distant_supported strand a b _ hs hab hl)
    | tail a ht =>
      obtain ⟨z, p, q, hr⟩ := ih _ ht hl.tail
      refine ⟨a :: z, p.prefix a, q.prefix a, ?_⟩
      have hp := Rel.prefix a hr
      simpa only [prefixPath_comp, DownPath.prefix_toPath, prefixPath, CrossingPaths.single,
        Swap.crossing, List.singleton_append] using hp

private theorem downPath_to_sorted {l m z : List Nat} (p : DownPath l m)
    (q : DownPath l z) (hz : z.Pairwise (· ≤ ·)) : Nonempty (DownPath m z) := by
  obtain ⟨k, r, hk⟩ := exists_sorted_downPath m
  have h := DownPath.sorted_endpoint (p.comp r) q hk hz
  subst k
  exact ⟨r⟩

private theorem sorted_supported_paths :
    ∀ l : List Nat, ∀ {strand : Strand} {z : List Nat} (p q : DownPath l z),
      Ordered strand l → z.Pairwise (· ≤ ·) → Rel strand p.toPath q.toPath := by
  intro l
  induction l using reduction_wellFounded.induction with
  | h l ih =>
    intro strand z p q hl hz
    cases p with
    | nil l =>
      cases q with
      | nil l => exact .refl _
      | cons t ht q => exact False.elim (no_decrease_of_sorted hz t ht)
    | @cons _ m _ s hs p =>
      cases q with
      | nil l => exact False.elim (no_decrease_of_sorted hz s hs)
      | @cons _ n _ t ht q =>
        obtain ⟨k, u, v, hregion⟩ := local_supported_region strand s t hs ht hl
        obtain ⟨r⟩ := downPath_to_sorted u p hz
        have hm := reduction_ordered strand (s.reduction hs) hl
        have hn := reduction_ordered strand (t.reduction ht) hl
        have hp := ih m (s.reduction hs) p (u.comp r) hm hz
        have hq := ih n (t.reduction ht) q (v.comp r) hn hz
        have hr := Rel.comp_left r.toPath hregion
        rw [CrossingPaths.Path.comp_assoc, CrossingPaths.Path.comp_assoc,
          ← DownPath.toPath_comp, ← DownPath.toPath_comp] at hr
        change Rel strand ((CrossingPaths.single s.crossing).comp p.toPath)
          ((CrossingPaths.single t.crossing).comp q.toPath)
        exact .trans (.comp_right (CrossingPaths.single s.crossing) hp)
          (.trans hr (.symm (.comp_right (CrossingPaths.single t.crossing) hq)))

/-- Complete supported decreasing paths to a sorted endpoint differ only by genuine original supported regions. -/
theorem DownPath.supported_sorted_coherence (strand : Strand) {l z : List Nat} (p q : DownPath l z)
    (hl : Ordered strand l) (hz : z.Pairwise (· ≤ ·)) : Rel strand p.toPath q.toPath :=
  sorted_supported_paths l p q hl hz

end CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.local_supported_region
#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.DownPath.supported_sorted_coherence
