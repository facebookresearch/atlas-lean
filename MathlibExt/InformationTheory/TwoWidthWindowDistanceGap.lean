/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# A gap in two-width window distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The joint two-width
integer discrepancy spectrum is studied here.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.TwoWidthWindowDistanceGap
open Finset

/-- **Starts at which a translated window distinguishes two equal-mass records.**
Let $f$ be the difference of the two cumulative records, with finite nonzero support
$S$ on the integer line. The difference of the two totals on a window of width $h$
is $f(i+h)-f(i)$. Count each start with unequal endpoint values once; the finite scan
includes starts before the leftmost member of $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance using symbol discrepancies. The
staggered window-total disagreements counted here are local. -/
def marks (S : Finset ℤ) (f : ℤ → ℤ) (h : ℤ) : Finset ℤ :=
  (S ∪ S.image (fun i ↦ i-h)).filter (fun i ↦ f i ≠ f (i+h))

private theorem border (S : Finset ℤ) (f : ℤ → ℤ) (supp : ∀ i, i ∈ S ↔ f i ≠ 0)
    (h : ℤ) (ph : 0 < h) (c : ℤ) (hc : c ∈ S) :
    ∃ U : Finset ℤ, U⊆marks S f h ∧ U.card=2 ∧ ∀ u∈U, u%h=c%h := by
  let T := S.filter (fun i ↦ i%h=c%h)
  have cT : c∈T := mem_filter.mpr ⟨hc,rfl⟩
  have ne : T.Nonempty := ⟨c,cT⟩; let x := T.min' ne; let y := T.max' ne
  have xm := mem_filter.mp (show x∈T from T.min'_mem ne)
  have ym := mem_filter.mp (show y∈T from T.max'_mem ne)
  have xl : x≤y := T.min'_le y (T.max'_mem ne)
  have xmin : (x-h)%h=c%h := by rw [Int.sub_emod]; simp [xm.2]
  have ymax : (y+h)%h=c%h := by rw [Int.add_emod]; simp [ym.2]
  have xn : x-h∉S := by
    intro e; have := T.min'_le _ (mem_filter.mpr ⟨e,xmin⟩); omega
  have yn : y+h∉S := by
    intro e; have := T.le_max' _ (mem_filter.mpr ⟨e,ymax⟩); omega
  have zx : f (x-h)=0 := by simpa only [supp,not_not] using xn
  have zy : f (y+h)=0 := by simpa only [supp,not_not] using yn
  refine ⟨{x-h,y},?_,card_pair (by omega),?_⟩
  · intro i ii; simp only [mem_insert,mem_singleton] at ii; rcases ii with rfl|rfl
    · exact mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨x,xm.1,rfl⟩),by
        rw [zx,sub_add_cancel]; exact Ne.symm ((supp x).1 xm.1)⟩
    · exact mem_filter.mpr ⟨mem_union_left _ ym.1,by rw [zy]; exact (supp y).1 ym.1⟩
  · intro i ii; simp only [mem_insert,mem_singleton] at ii; rcases ii with rfl|rfl
    · exact xmin
    · exact ym.2

/-- **Two different window widths have a four-or-at-least-six separation law.**
Use two positive integer widths $a<b$ and a nonempty finite support for the difference
of cumulative records. Count discrepancies separately for each width, even if the start
is shared. A one-site cumulative discrepancy gives exactly four unequal window totals.
With at least two cumulative discrepancy sites there are at least six. Thus five is
impossible, regardless of amplitudes, the common divisor of the widths, or the gaps.
In the original increment records the four-read case moves mass between adjacent sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The missing distance for
unequal window widths and its equality case are established here. -/
theorem separation (S : Finset ℤ) (f : ℤ → ℤ) (supp : ∀ i, i ∈ S ↔ f i ≠ 0)
    (non : S.Nonempty) (a b : ℤ) (pa : 0 < a) (ab : a < b) :
    let w := (marks S f a).card + (marks S f b).card
    (S.card=1 → w=4) ∧ (1<S.card → 6≤w) := by
  intro w; obtain ⟨c,hc⟩ := non
  have two h (ph : 0<h) : 2 ≤ (marks S f h).card := by
    obtain ⟨_,sub,card,_⟩ := border S f supp h ph c hc; simpa only [← card] using card_le_card sub
  constructor
  · intro e
    have small (h : ℤ) (ph : 0<h) : (marks S f h).card=2 := by
      apply le_antisymm _ (two h ph)
      calc
        _ ≤ (S ∪ S.image (fun i ↦ i-h)).card := card_le_card (filter_subset _ _)
        _ ≤ S.card + (S.image (fun i ↦ i-h)).card := card_union_le _ _
        _ ≤ 2 := by have t := card_image_le (s := S) (f := fun i ↦ i-h); omega
    dsimp [w]; rw [small a pa,small b (pa.trans ab)]
  · intro large
    by_contra! low
    have atA := two a pa; have atB := two b (pa.trans ab)
    change (marks S f a).card+(marks S f b).card<6 at low
    have all (x : ℤ) (hx : x∈S) : x%b=c%b := by
      by_contra different
      obtain ⟨U,us,uc,um⟩ := border S f supp b (pa.trans ab) c hc
      obtain ⟨V,vs,vc,vm⟩ := border S f supp b (pa.trans ab) x hx
      have disj : Disjoint U V := disjoint_left.mpr (fun y yy vv ↦ different ((vm y
          vv).symm.trans (um y yy)))
      have e := card_le_card (union_subset us vs)
      rw [card_union_of_disjoint disj,uc,vc] at e
      omega
    have out (i : ℤ) (ii : i∈S) : i+a∉S := by
      intro bad; have same : i ≡ i+a [ZMOD b] := (all i ii).trans (all (i+a) bad).symm
      have div : b ∣ a := by simpa only [add_sub_cancel_left] using Int.modEq_iff_dvd.mp same
      exact (Int.le_of_dvd pa div).not_gt ab
    let T := S.image (fun i ↦ i-a)
    have disj : Disjoint S T := by
      apply disjoint_left.mpr; intro j hj h; obtain ⟨i,ii,rfl⟩ := mem_image.mp h
      exact out (i-a) hj (by simpa using ii)
    have allA : S ∪ T ⊆ marks S f a := by
      intro j hj; refine mem_filter.mpr ⟨hj,?_⟩; rcases mem_union.mp hj with e|e
      · have zero : f (j+a)=0 := by simpa only [supp,not_not] using out j e
        rw [zero]; exact (supp j).1 e
      · obtain ⟨i,ii,rfl⟩ := mem_image.mp e
        have no : i-a∉S := by intro h; exact out _ h (by simpa using ii)
        have zero : f (i-a)=0 := by simpa only [supp,not_not] using no
        rw [zero,sub_add_cancel]; exact Ne.symm ((supp i).1 ii)
    have cardT : T.card=S.card := card_image_of_injective _ (fun i j (e : i-a=j-a) ↦ by omega)
    have bound := card_le_card allA; rw [card_union_of_disjoint disj,cardT] at bound; omega

end MathlibExt.InformationTheory.TwoWidthWindowDistanceGap
