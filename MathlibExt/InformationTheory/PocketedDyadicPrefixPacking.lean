/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Floor.Div

namespace InformationTheory.PocketCode

/-- A code in one available binary subtree. A terminal has no descendants in the code. -/
public inductive Book where
  | empty | terminal | fork (left right : Book)
  deriving DecidableEq

/-- Number of terminal bit strings at the specified depth of one tree. -/
@[expose] public def leaves : Book → ℕ → ℕ
  | .empty, _ => 0
  | .terminal, 0 => 1
  | .terminal, _+1 => 0
  | .fork _ _, 0 => 0
  | .fork u v, n+1 => leaves u n + leaves v n

/-- Number of terminals at the given relative depth across a forest. -/
@[expose] public def tally (f : List Book) (n : ℕ) := (f.map (leaves · n)).sum

/-- The number of terminals at depth $n$ of a calendar of forests $F_0, F_1, \dots$ whose $k$-th
forest is rooted at depth $k$: the sum over $k \le n$ of the terminals of $F_k$ at relative depth
$n - k$ (forests beyond the end of the calendar contribute $0$). -/
@[expose] public def report : List (List Book) → ℕ → ℕ
  | [], _ => 0
  | f :: _, 0 => tally f 0
  | f :: fs, n+1 => tally f (n+1) + report fs n

private def kids : Book → List Book
  | .empty => [.empty,.empty]
  | .terminal => []
  | .fork a b => [a,b]

private theorem flat (f : List Book) (i : ℕ) : tally (f.flatMap kids) i = tally f (i+1) := by
  induction f with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [kids,tally,leaves] at ih ⊢ <;> omega

private theorem size (f : List Book) : (f.flatMap kids).length + 2*tally f 0 = 2*f.length := by
  induction f with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [kids,tally,leaves] at ih ⊢ <;> omega

private theorem pair (m : ℕ) (c : List Book) (h : c.length = 2 * m) : ∃ f : List Book,
    f.length = m ∧ tally f 0 = 0 ∧ ∀ i, tally f (i + 1) = tally c i := by
  induction m generalizing c with
  | zero => simp_all [tally]
  | succ m ih =>
    cases c with
    | nil => simp at h
    | cons a c => cases c with
      | nil => simp at h; omega
      | cons b c =>
        obtain ⟨f,len,z,ht⟩ := ih c (by simp at h; omega)
        refine ⟨Book.fork a b :: f, by simp [len], by simpa [tally,leaves] using z, ?_⟩
        intro i
        simpa [tally, leaves, add_assoc] using
          congrArg (fun x => leaves a i + (leaves b i + x)) (ht i)

private theorem terminals (d : ℕ) (n : ℕ) : tally (List.replicate d Book.terminal) n =
    if n=0 then d else 0 := by cases n <;> simp [tally,leaves]

private theorem append (a b : List Book) (i : ℕ) : tally (a ++ b) i = tally a i+tally b i := by
  simp [tally]

private theorem shift (f c g : List Book) (fs : List (List Book))
    (h : ∀ i, tally f (i + 1) = tally c i) (i : ℕ) :
    report (f::g::fs) (i+1) = report ((c++g)::fs) i := by
  cases i <;> simp [report,append,h,Nat.add_assoc]

/-- For a calendar $s = ((d_0, r_0), \dots, (d_{L-1}, r_{L-1}))$: there are forests
$F_0, \dots, F_L$ of `Book`s, with $a$ trees in $F_0$ and $r_k$ trees in $F_{k+1}$, the trees of
$F_k$ rooted at depth $k$, such that for every depth $n$ the total number of terminals at depth $n$
is $d_n$ if $n < L$ and $0$ otherwise. -/
@[expose] public def feasible (a : ℕ) (s : List (ℕ × ℕ)) : Prop := ∃ f fs,
  (f : List Book).length = a ∧ fs.map List.length = s.map Prod.snd ∧
    ∀ i, report (f :: fs) i = ((s.map Prod.fst)[i]?).getD 0

private theorem reduce (a d r : ℕ) (s : List (ℕ × ℕ)) :
    feasible a ((d,r)::s) ↔ d ≤ a ∧ feasible (2*(a-d)+r) s := by
  constructor
  · rintro ⟨f,fs,hlen,hsize,hread⟩
    cases fs with
    | nil => simp at hsize
    | cons g rest =>
      simp only [List.map_cons,List.cons.injEq] at hsize
      have h0 : tally f 0=d := hread 0
      have hd := size f
      rw [h0,hlen] at hd
      refine ⟨by omega,f.flatMap kids ++ g,rest,?_,hsize.2,?_⟩
      · rw [List.length_append,hsize.1]; omega
      intro i
      rw [← shift _ _ _ _ (fun i => (flat f i).symm)]
      simpa using hread (i+1)
  · rintro ⟨hd,f,fs,hlen,hsize,hread⟩
    let c := f.take (2*(a-d)); let g := f.drop (2*(a-d))
    have hc : c.length = 2*(a-d) := by simp [c,hlen]
    have hg : g.length=r := by simp [g,hlen]
    obtain ⟨parents,plen,pz,pc⟩ := pair _ _ hc
    let first := List.replicate d Book.terminal ++ parents
    have low : tally first 0=d := by simp [first,append,terminals,pz]
    have deeper (i) : tally first (i+1)=tally c i := by simp [first,append,terminals,pc]
    refine ⟨first,g::fs,by simp [first,plen]; omega,by simp [hg,hsize],?_⟩
    intro i
    cases i with
    | zero => exact low
    | succ i => simpa [shift _ _ _ _ deeper,c,g] using hread i

/-- Earlier demands measured in cells of a given depth, including that depth’s requests. -/
@[expose] public def demand : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | b::_, 0 => b.1
  | b::s, i+1 => b.1*2^(i+1) + demand s i

/-- The number of cells at depth $i$ inside the pockets released by a calendar
$s = ((d_0, r_0), \dots, (d_{L-1}, r_{L-1}))$, where row $k$ releases $r_k$ pockets rooted at
depth $k + 1$, so this is $\sum_{k < \min(i, L)} r_k 2^{i-1-k}$. -/
@[expose] public def release : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | _::_, 0 => 0
  | b::s, i+1 => b.2*2^i + release s i

/-- At each requested depth, all terminals through that depth fit in the capacity then available. -/
@[expose] public def cuts (a : ℕ) (s : List (ℕ × ℕ)) :=
  ∀ i < s.length, demand s i ≤ a*2^i + release s i

private theorem iffCuts
    (a : ℕ) (s : List (ℕ × ℕ)) : feasible a s ↔ cuts a s := by
  induction s generalizing a with
  | nil =>
    constructor
    · simp [cuts]
    · intro _; refine ⟨List.replicate a Book.empty,[],by simp,by simp,?_⟩
      intro i; cases i <;> simp [report,tally,leaves]
  | cons b s ih =>
    rcases b with ⟨d,r⟩; rw [reduce, ih]; constructor
    · rintro ⟨hd,H⟩ i hi
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd
      cases i with
      | zero => simp [demand,release]
      | succ i =>
        have hh := H i (by simpa using hi)
        simp only [Nat.add_sub_cancel_left] at hh
        simp only [demand,release,pow_succ]; nlinarith
    · intro h
      have hd : d≤a := by simpa [demand,release] using h 0 (by simp)
      refine ⟨hd,?_⟩
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd
      intro i hi
      have hh := h (i+1) (by simpa using hi)
      simp only [demand,release,pow_succ] at hh
      simp only [Nat.add_sub_cancel_left]; nlinarith

/-- The maximum over depths $i < D$ of the deficit at depth $i$ in root units,
$\lceil (\mathrm{demand}(s,i) - (a 2^i + \mathrm{release}(s,i))) / 2^i \rceil$, with truncated
subtraction (a depth without deficit contributes $0$); it is $0$ when $D = 0$. -/
@[expose] public def rescue (a : ℕ) (s : List (ℕ × ℕ)) (D : ℕ) : ℕ :=
  (Finset.range D).sup fun i => (demand s i - (a * 2 ^ i + release s i)) ⌈/⌉ (2^i)

private theorem needed (a h D : ℕ) (s : List (ℕ × ℕ)) (len : s.length = D + 1)
    (last : demand s D ≤ a * 2 ^ D + release s D) : feasible (a + h) s ↔ rescue a s D ≤ h := by
  rw [iffCuts]
  have cut (i : ℕ) : (demand s i - (a * 2 ^ i + release s i)) ⌈/⌉ (2^i) ≤ h ↔
      demand s i ≤ (a + h)*2^i + release s i := by
    rw [ceilDiv_le_iff_le_mul (by positivity), Nat.sub_le_iff_le_add, Nat.add_mul]
    constructor <;> intro hh <;> nlinarith
  constructor
  · intro H
    apply Finset.sup_le
    intro i hi; apply (cut i).2; apply H; rw [len]; exact Nat.lt_succ_of_lt (Finset.mem_range.mp hi)
  · intro H i hi
    by_cases he : i=D
    · subst i; exact last.trans (by rw [Nat.add_mul]; omega)
    · apply (cut i).1
      have hh : i<D := by omega
      exact (Finset.le_sup (f := fun t => (demand s t-(a*2^t+release s t)) ⌈/⌉ (2^t))
        (Finset.mem_range.mpr hh)).trans H

/-- **An early deficit prices emergency roots even when the final prefix budget fits.**
Start with $a$ disjoint binary pockets. In a finite calendar through depth $D$, each row requests
terminal words at that depth and releases extra disjoint pockets for the next depth. Within each
pocket a terminal excludes its descendants. Suppose the depth-$D$ capacity pays for all demands
at their final cell sizes but some earlier cut is overdrawn. The least number of extra roots at
depth zero that permits actual prefix trees with exactly the requested terminal counts and no
later terminals is positive. It is the maximum over earlier cuts of the unpaid cell count divided
by the number of depth-$i$ cells in one root, rounded up separately at each cut.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §10.3, p. 209, for the binary prefix-length constraint. Proved here:
the emergency-root price and forest realization under staggered releases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem _root_.InformationTheory.pocketed_dyadic_prefix_packing (a D : ℕ)
    (s : List (ℕ × ℕ)) (len : s.length = D + 1) (last : demand s D ≤ a * 2 ^ D + release s D)
    (early : ∃ i < D, a * 2 ^ i + release s i < demand s i) :
    0 < rescue a s D ∧ IsLeast {h : ℕ | feasible (a + h) s} (rescue a s D) := by
  have eq := fun h => needed a h D s len last
  refine ⟨?_,(eq _).2 le_rfl,fun h hh => (eq h).1 hh⟩
  by_contra! bad
  have hc := (iffCuts _ _).1 ((eq 0).2 bad)
  obtain ⟨i,hi,overflow⟩ := early
  have h := hc i (by omega); simp only [add_zero] at h; omega

end InformationTheory.PocketCode
