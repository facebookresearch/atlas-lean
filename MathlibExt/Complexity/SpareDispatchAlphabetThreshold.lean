/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem freshBound (f g : ℕ → ℕ) (n a b : ℕ)
    (fa : ∀ i ≤ n, f i ≤ a) (gb : ∀ i ≤ n, g i ≤ b)
    (fresh : ∀ i ≤ n, (∀ j < i, f i ≠ f j) ∨ (∀ j < i, g i ≠ g j)) : n ≤ a+b := by
  have count k (hk : k ≤ n) : k+2 ≤ ((range (k+1)).image f).card+((range (k+1)).image g).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      change k+1+2 ≤ ((range (k+2)).image f).card+((range (k+2)).image g).card
      have old := ih (by omega)
      have step (h : ℕ → ℕ) : ((range (k+1)).image h).card ≤ ((range (k+2)).image h).card :=
        card_le_card (image_subset_image (range_mono (by omega)))
      have new (h : ℕ → ℕ) (hz : ∀ j<k+1,h (k+1)≠h j) :
          ((range (k+2)).image h).card=((range (k+1)).image h).card+1 := by
        rw [range_add_one,image_insert,card_insert_of_notMem]; intro hit
        obtain ⟨j,hj,eq⟩ := mem_image.mp hit; exact hz j (mem_range.mp hj) eq.symm
      rcases fresh (k+1) hk with hf|hg
      · have c := new f hf; have d := step g; omega
      · have c := new g hg; have d := step f; omega
  have bound (h : ℕ → ℕ) c (hc : ∀ i≤n,h i≤c) : ((range (n+1)).image h).card≤c+1 := by
    calc _ ≤ (range (c+1)).card := card_le_card (by
          intro x hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          exact mem_range_succ_iff.mpr (hc _ (mem_range_succ_iff.mp hi)))
         _ = _ := card_range _
  have h := count n le_rfl; have u := bound f a fa; have v := bound g b gb; omega

/-- **The clairvoyant benchmark.** For shortages $x,y\le k$, the largest number of filled
orders over all splits of the $k$ spare pieces, $\max_{z\le k}(\min(x,z)+\min(y,k-z))$, is
$\min(k,x+y)$; it is attained at $z=\min(x,k)$.

Source: proved here. -/
theorem clairvoyant_dispatch (k : ℕ) : ∀ x ≤ k, ∀ y ≤ k,
    IsGreatest {s | ∃ z ≤ k, s = min x z + min y (k - z)} (min k (x + y)) := by
  intro x hx y hy
  refine ⟨⟨min x k, min_le_right _ _, by omega⟩, ?_⟩
  rintro s ⟨z, hz, rfl⟩
  omega

/-- **Independent outlet reports pay an additive alphabet price for dispatching spare stock.**
There are $k$ spare pieces. Each of two outlets privately learns its shortage, an integer
from zero through $k$. It sends one message, without seeing the other's message. A central
dispatcher then splits the pieces; a shipment above the local shortage earns nothing.
Against a dispatcher knowing both shortages, whose number of filled orders is $\min(k,x+y)$
by `clairvoyant_dispatch`, allow a loss of at most $e$ filled orders on every pair. With at
most $a+1$ and $b+1$ messages respectively, this is possible exactly when
$\lfloor k/(2e+1)\rfloor\le a+b$. The encoders need not respect the order of
shortages. In particular the guarantee applies to every supported outcome of independent
uniform shortage draws, not merely to their average.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite shortage draws in
the full-support experiment. The sharp reporting cost for near-clairvoyant dispatch is proved
here. -/
theorem spare_dispatch_alphabet_threshold (k e a b : ℕ) :
    (∃ f g : ℕ → ℕ,∃ u : ℕ → ℕ → ℕ,(∀ x≤k,f x≤a) ∧ (∀ y≤k,g y≤b) ∧
      ∀ x≤k,∀ y≤k,let z := u (f x) (g y)
        z≤k ∧ min k (x+y)≤min x z+min y (k-z)+e) ↔ k/(2*e+1)≤a+b := by
  let L := 2*e+1; let n := k/L; have pos : 0<L := by dsimp [L]; omega
  have physical (x v z : ℕ) (hx : x≤k) (hv : v≤k) (hz : z≤k) :
      min k (x+(k-v))≤min x z+min (k-v) (k-z)+e ↔ min x v≤z+e ∧ z≤max x v+e := by omega
  constructor
  · rintro ⟨f,g,u,fa,gb,fit⟩
    have room i (hi : i ≤ n) : i*L≤k := (Nat.le_div_iff_mul_le pos).mp hi
    apply freshBound (fun i => f (i*L)) (fun i => g (k-i*L)) n a b
    · intro i hi; exact fa _ (room i hi)
    · intro i _; exact gb _ (Nat.sub_le _ _)
    · intro i hi; by_contra! neg
      obtain ⟨⟨j,hj,fj⟩,⟨l,hl,gl⟩⟩ := neg
      have ri := room i hi; have rj := room j (hj.le.trans hi); have rl := room l (hl.le.trans hi)
      let z := u (f (i*L)) (g (k-i*L)); have d := fit (i*L) ri (k-i*L) (Nat.sub_le ..)
      have c := fit (j*L) rj (k-l*L) (Nat.sub_le ..); rw [←fj,←gl] at c
      have h := (physical _ _ _ ri ri d.1).mp d.2
      have q := (physical _ _ _ rj rl c.1).mp c.2
      have gap (t : ℕ) (ht : t < i) : t*L+L ≤ i*L := by
        rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      have hj' := gap j hj; have hl' := gap l hl; dsimp only [L] at *; omega
  · intro cap
    let f := fun x : ℕ => min (x/L) a
    let g := fun y : ℕ => (k-y)/L-a
    let u := fun x y : ℕ => min k ((if x < a then x else a+y)*L+e)
    have bucket t : (t/L)*L≤t ∧ t<(t/L)*L+L := by
      have h := Nat.div_add_mod t L; have m := Nat.mod_lt t pos
      rw [Nat.mul_comm] at h; omega
    have approx t : t ≤ (t/L)*L+e+e ∧ (t/L)*L+e≤t+e := by
      have h := bucket t; dsimp only [L] at *; omega
    refine ⟨f,g,u,fun x _ => min_le_right _ _,?_,?_⟩
    · intro y _; have v : (k-y)/L≤k/L := Nat.div_le_div_right (Nat.sub_le k y)
      change k/L≤a+b at cap; dsimp only [g]; omega
    · intro x hx y hy; let v := k-y; have hv : v≤k := Nat.sub_le ..
      have back : k-v=y := by dsimp only [v]; omega
      change u (f x) (g y)≤k ∧ _
      refine ⟨min_le_left _ _,?_⟩; rw [←back]; apply (physical x v _ hx hv (min_le_left ..)).mpr
      dsimp only [u,f,g]; rw [back]; change min x v≤min k (_*L+e)+e ∧ _
      have ax := approx x; have av := approx v
      by_cases left : x/L < a
      · simp only [min_eq_left left.le,ite_eq_left left]; omega
      · simp only [min_eq_right (by omega : a≤x/L),ite_eq_right (lt_irrefl _)]
        by_cases high : a ≤ v/L
        · have eq : a+((k-y)/L-a)=v/L := by change a+(v/L-a)=v/L; omega
          rw [eq]; omega
        · have eq : a+((k-y)/L-a)=a := by change a+(v/L-a)=a; omega
          rw [eq]; have h1 : a*L≤x := (Nat.mul_le_mul_right L (by omega : a≤x/L)).trans (bucket x).1
          have h2 : v≤a*L := by
            have q := Nat.mul_le_mul_right L (by omega : v/L+1≤a); rw [Nat.succ_mul] at q
            omega
          omega

end MathlibExt.Probability
