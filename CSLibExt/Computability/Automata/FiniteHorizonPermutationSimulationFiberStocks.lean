/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! # Reversible state stocks when one fixed decoder must work at every prefix -/

@[expose] public section
namespace ReversibleStock
open Finset Equiv
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A]

/-- **A prefix run starts at the specified state and applies its letters in chronological order.**
The list is stored newest first, so a new input letter can be placed at its head. On the
empty input the state is unchanged. No clock-dependent transition or decoder is implicit.
This is core `List.foldr δ x w`, under a name.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The list convention is local. Defined here. -/
abbrev run {S : Type*} (δ : A → S → S) (x : S) (w : List A) : S := w.foldr δ x

/-- **Each visible type must retain its old stock and accommodate every letter's arrivals.**
Initially one hidden representative is needed per visible state. On a finite letter alphabet
and finite state roster, the next stock of a type is the larger of its current stock and the
largest sum of current stocks sent into it by a single letter. An empty letter menu contributes
zero. Stocks are numbers of individual hidden states, not numbers of distinct input words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies total transitions on input letters. The stock rule is local. Defined here. -/
def stock (δ : A → Q → Q) : ℕ → Q → ℕ
  | 0,_ => 1
  | t + 1,q => max (stock δ t q)
      (univ.sup (fun a => ∑ i ∈ univ.filter (fun i => δ a i = q), stock δ t i))

private theorem increasing (δ : A → Q → Q) (q : Q) : Monotone (fun t => stock δ t q) :=
  monotone_nat_of_le_succ fun _ => le_max_left ..
private theorem arrivals (δ : A → Q → Q) (t : ℕ) (a : A) (q : Q) :
    (∑ i ∈ univ.filter (fun i => δ a i = q),stock δ t i) ≤ stock δ (t + 1) q :=
  (le_sup (f:=fun a => ∑ i ∈ univ.filter (fun i => δ a i = q), stock δ t i) (mem_univ a)).trans
    (le_max_right ..)

/-- **One hidden permutation per letter must decode correctly at every prefix through a horizon.**
A visible type $i$ has its own prescribed finite stock of hidden slots. The decoder reads the
slot's type. One representative is chosen per visible start. Each letter acts on the entire
hidden roster by a single total permutation reused at every tick and from every start. Every
word of length at most the horizon must decode to the corresponding original machine state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The fixed-decoder simulation requirement is local. Defined here. -/
def simulates (N : Q → ℕ) (δ : A → Q → Q) (T : ℕ) :=
  ∃ (start : ∀ i, Fin (N i)) (P : A → Perm (Σ i, Fin (N i))), ∀ i (w : List A), w.length ≤ T →
    (run (fun a => ⇑(P a)) ⟨i,start i⟩ w).1 = run δ i w

private theorem lowerBound (N : Q → ℕ) (δ : A → Q → Q) (T : ℕ) (sim : simulates N δ T) :
    ∀ i, stock δ T i ≤ N i := by
  classical
  obtain ⟨start,P,decode⟩:=sim
  let H:=Σ i, Fin (N i)
  let exec:=fun i w => run (fun a => ⇑(P a)) ⟨i,start i⟩ w
  let R:=fun t => univ.filter (fun h : H => ∃ i w, w.length ≤ t ∧ exec i w = h)
  let S:=fun t q => (R t).filter (fun h => h.1 = q)
  have bound t (time : t ≤ T) : ∀ q, stock δ t q ≤ (S t q).card := by
    induction t with
    | zero => intro q; apply card_pos.mpr; refine ⟨⟨q,start q⟩,mem_filter.mpr ⟨?_,rfl⟩⟩
              exact mem_filter.mpr ⟨mem_univ _,q,[],by simp,rfl⟩
    | succ t ih =>
      have prior:=ih (by omega); intro q; apply max_le
      · apply (prior q).trans; apply card_le_card; intro h mem
        obtain ⟨r,ty⟩:=mem_filter.mp mem; obtain ⟨i,w,len,hw⟩:=(mem_filter.mp r).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,w,by omega,hw⟩,ty⟩
      · apply Finset.sup_le; intro a _; let D:=univ.filter (fun i => δ a i = q)
        calc
          _ ≤ ∑ i ∈ D,(S t i).card := sum_le_sum (fun i _ => prior i)
          _ = ((R t).filter (fun h => h.1 ∈ D)).card := sum_card_fiberwise_eq_card_filter ..
          _ ≤ _ := by
            apply card_le_card_of_injOn (P a) _ (P a).injective.injOn
            intro h mem; obtain ⟨r,d⟩:=mem_filter.mp mem; obtain ⟨i,w,len,rfl⟩:=(mem_filter.mp r).2
            have lt : (a::w).length ≤ T := by simp; omega
            have eq:=decode i (a::w) lt; change (P a (exec i w)).1 = δ a (run δ i w) at eq
            have typ:=(mem_filter.mp d).2; rw [←decode i w (by omega)] at eq
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,a::w,by simp; omega,rfl⟩,
              eq.trans typ⟩
  intro q; apply (bound T le_rfl q).trans
  let cells:=(univ : Finset (Fin (N q))).image (Sigma.mk (β:=fun i => Fin (N i)) q)
  have sub : S T q ⊆ cells := by
    rintro ⟨x,j⟩ mem; have eq : x = q := (mem_filter.mp mem).2; subst x
    exact mem_image_of_mem _ (mem_univ j)
  exact (card_le_card sub).trans (by
    simpa [cells] using (card_image_le (s:=univ) (f:=Sigma.mk (β:=fun i => Fin (N i)) q)))

private theorem initialSlots (n m : ℕ) (le : n ≤ m) :
    (univ.filter (fun i : Fin m => i.val < n)).card = n := by
  by_cases eq : n = m
  · subst m; simp [Fin.is_lt]
  · let b : Fin m:=⟨n,by omega⟩
    have e : univ.filter (fun i : Fin m => i.val < n) = Iio b := by ext i; simp [b,Fin.lt_def]
    rw [e,Fin.card_Iio]

private theorem complete {H : Type*} [Finite H] (D : H → Prop) (f : Subtype D → H)
    (one : Function.Injective f) : ∃ P : Perm H, ∀ x : Subtype D, P x.val = f x := by
  classical
  let e:=Equiv.ofInjective f one
  exact ⟨e.extendSubtype,fun x => Equiv.extendSubtype_apply_of_mem e x.val x.property⟩

private theorem allocate (N : Q → ℕ) (δ : A → Q → Q) (T : ℕ) (cap : ∀ q, stock δ T q ≤ N q)
    (a : A) : ∃ P : Perm (Σ i, Fin (N i)), ∀ t < T, ∀ h : Σ i, Fin (N i), h.2.val < stock δ t h.1 →
      (P h).1 = δ a h.1 ∧ (P h).2.val < stock δ (t + 1) (δ a h.1) := by
  classical
  let H:=Σ i, Fin (N i); let active:=fun t (h : H) => h.2.val < stock δ t h.1
  let miss:=fun h : H => ((range T).filter (fun t => ¬active t h)).card
  let key:=fun h : H => toLex (miss h,Fintype.equivFin H h)
  have unique : Function.Injective key := fun x y eq =>
    (Fintype.equivFin H).injective (congrArg (fun v => (ofLex v).2) eq)
  have first {t : ℕ} (ht : t < T) {h j : H} (yes : active t h) (no : ¬active t j) :
      key h < key j := by
    have low : miss h ≤ t := by
      rw [←card_range t]; apply card_le_card; intro i mem; have neg:=(mem_filter.mp mem).2
      apply mem_range.mpr; by_contra! late; exact neg (yes.trans_le (increasing δ _ late))
    have high : t + 1 ≤ miss j := by
      rw [←card_range (t + 1)]; apply card_le_card; intro i mem; have ti:=mem_range.mp mem
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        fun x => no (x.trans_le (increasing δ _ (by omega)))⟩
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (lt_of_le_of_lt low high))
  let dest:=fun h : H => δ a h.1
  let before:=fun h : H => univ.filter (fun j : H => dest j = dest h ∧ key j < key h)
  have less {x y : H} (d : dest x = dest y) (lt : key x < key y) :
      (before x).card < (before y).card := by
    apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
    · intro j m; have z:=(mem_filter.mp m).2
      exact mem_filter.mpr ⟨mem_univ _,z.1.trans d,z.2.trans lt⟩
    · intro eq; have yes : x ∈ before y := mem_filter.mpr ⟨mem_univ _,d,lt⟩
      have no : x ∉ before x := by simp [before]
      exact no (eq ▸ yes)
  have room t (ht : t < T) h (act : active t h) : (before h).card < stock δ (t + 1) (dest h) := by
    let bucket:=(univ.filter (fun q => δ a q = dest h)).sigma
      (fun q => univ.filter (fun i : Fin (N q) => i.val < stock δ t q))
    have sub : before h ⊂ bucket := by
      apply Finset.ssubset_iff_subset_ne.mpr; constructor
      · intro j mem; have both:=(mem_filter.mp mem).2
        apply mem_sigma.mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _,both.1⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        by_contra notYet; exact both.2.not_gt (first ht act notYet)
      · intro eq; have yes : h ∈ bucket := mem_sigma.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,act⟩⟩
        have no : h ∉ before h := by simp [before]
        exact no (eq ▸ yes)
    have count : bucket.card=∑ q ∈ univ.filter (fun q => δ a q = dest h),stock δ t q := by
      rw [show bucket.card = _ from card_sigma ..]; apply sum_congr rfl; intro q _
      exact initialSlots _ _ ((increasing δ q ht.le).trans (cap q))
    exact (card_lt_card sub).trans_le (count ▸ arrivals δ t a (dest h))
  let D:=fun h : H => ∃ t < T,active t h
  have fits (x : Subtype D) : (before x.val).card < N (dest x.val) := by
    obtain ⟨t,ht,act⟩:=x.property
    exact (room t ht _ act).trans_le ((increasing δ _ (by omega : t + 1 ≤ T)).trans (cap _))
  let f:=fun x : Subtype D => (⟨dest x.val,⟨(before x.val).card,fits x⟩⟩ : H)
  have inj : Function.Injective f := by
    intro x y e; have d : dest x.val = dest y.val := congrArg Sigma.fst e
    have n : (before x.val).card = (before y.val).card := congrArg (fun h : H => h.2.val) e
    apply Subtype.ext; apply unique; apply le_antisymm
    · by_contra! l; exact (less d.symm l).ne n.symm
    · by_contra! l; exact (less d l).ne n
  obtain ⟨P,rule⟩:=complete D f inj; refine ⟨P,?_⟩
  intro t ht h live; have eq:=rule ⟨h,t,ht,live⟩; change P h = _ at eq
  rw [eq]; exact ⟨rfl,room t ht h live⟩

/-- **The stock recurrence determines the exact jointly realizable visible fiber capacities.**
On finite state and letter rosters, every state is an allowed start and the decoder is fixed.
Every word of length at most the supplied horizon must be simulated by reusing one genuine
permutation per letter. The prescribed finite stocks suffice exactly when each visible type
meets its own final recurrence value. In particular all individual minima can be attained at
once; the statement is not about extending an initialized one-tick slice in isolation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letters. The capacity test is local. Proved here. -/
theorem fibers (N : Q → ℕ) (δ : A → Q → Q) (T : ℕ) :
    simulates N δ T ↔ ∀ q, stock δ T q ≤ N q := by
  classical
  refine ⟨lowerBound N δ T,?_⟩; intro cap
  choose P law using allocate N δ T cap
  have positive q : 0 < N q :=
    lt_of_lt_of_le (by decide : 0 < 1) (((increasing δ q) (Nat.zero_le T)).trans (cap q))
  let start:=fun q => (⟨0,positive q⟩ : Fin (N q))
  refine ⟨start,P,?_⟩; intro i w lt
  let hidden:=fun w => run (fun a => ⇑(P a)) (⟨i,start i⟩ : Σ q, Fin (N q)) w
  have ok (v : List A) (len : v.length ≤ T) : (hidden v).1 = run δ i v ∧
      (hidden v).2.val < stock δ v.length (hidden v).1 := by
    induction v with
    | nil => exact ⟨rfl,Nat.zero_lt_one⟩
    | cons a v ih =>
      have time : v.length < T := by simpa using len
      have h:=ih time.le; have use:=law a _ time _ h.2
      refine ⟨use.1.trans (congrArg (δ a) h.1),?_⟩
      change (P a (hidden v)).2.val < stock δ (v.length + 1) (P a (hidden v)).1
      exact lt_of_lt_of_eq use.2 (congrArg (stock δ (v.length + 1)) use.1.symm)
  exact (ok w lt).1


private def mergeAt {d : ℕ} (a : Bool) (i : Fin (d + 1)) : Fin (d + 1) :=
  if i.val % 2 = a.toNat then ⟨min (i.val + 1) d,by omega⟩ else i

private theorem sources {d : ℕ} (a : Bool) (i j : Fin (d + 1)) (got : mergeAt a j = i) :
    j = i ∨ j.val + 1 = i.val := by
  have e:=congrArg Fin.val got; dsimp only [mergeAt] at e
  split_ifs at e with step
  · change min (j.val + 1) d = i.val at e
    by_cases advance : j.val + 1 ≤ d
    · right; omega
    · left; apply Fin.ext; omega
  · exact Or.inl (Fin.ext e)

private theorem stepChain {d : ℕ} (t : ℕ) (j : Fin d) :
    stock mergeAt (t + 1) j.succ = stock mergeAt t j.succ + stock mergeAt t j.castSucc := by
  let u:=fun i : Fin (d + 1) => stock mergeAt t i
  let pre:=j.castSucc; let y:=j.succ
  have nz : pre ≠ y := by intro e; have a:=congrArg Fin.val e; dsimp [pre,y] at a; omega
  let a:=decide (j.val % 2 = 1)
  have bit : a.toNat = j.val % 2 := by
    by_cases one : j.val % 2 = 1
    · simp [a,one]
    · have zero : j.val % 2 = 0 := by omega
      simp [a,zero]
  have p : mergeAt a pre = y := by
    apply Fin.ext; dsimp [mergeAt,pre,y]; rw [bit]; simp
  have nxt : mergeAt a y = y := by
    have skip : y.val % 2 ≠ a.toNat := by
      rw [bit]; dsimp only [y]; change (j.val + 1) % 2 ≠ j.val % 2; omega
    simp [mergeAt,skip]
  have bounds (b : Bool) : univ.filter (fun i => mergeAt b i = y) ⊆ {y,pre} := by
    intro i hit; rcases sources _ _ _ (mem_filter.mp hit).2 with eq|eq
    · simp [eq]
    · have same : i = pre := Fin.ext (by
        change i.val + 1 = j.val + 1 at eq; change i.val = j.val; omega)
      simp [same]
  have setEq : univ.filter (fun i => mergeAt a i = y) = {y,pre} :=
    subset_antisymm (bounds a) (by intro i hi; simp only [mem_insert,mem_singleton] at hi
                                   rcases hi with rfl|rfl <;> simp_all)
  have pair : (∑ i ∈ ({y,pre} : Finset _),u i) = u y + u pre := by simp [Ne.symm nz]
  apply le_antisymm
  · apply max_le; · omega
    apply Finset.sup_le; intro b _; exact (sum_le_sum_of_subset_of_nonneg (bounds b)
      (fun _ _ _ => Nat.zero_le _)).trans_eq pair
  · have hit:=arrivals mergeAt t a y; rw [setEq] at hit; exact pair ▸ hit

private theorem baseChain {d : ℕ} (t : ℕ) : stock mergeAt t (0 : Fin (d + 1)) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply le_antisymm
    · apply max_le ih.le; apply Finset.sup_le; intro a _
      have sub : univ.filter (fun i => mergeAt a i = (0 : Fin (d + 1))) ⊆ {0} := by
        intro i hi; rcases sources _ _ _ (mem_filter.mp hi).2 with e|e
        · simp [e]
        · change i.val + 1 = 0 at e; omega
      simpa [ih] using sum_le_sum_of_subset_of_nonneg (f:=stock mergeAt t) sub
        (fun _ _ _ => Nat.zero_le _)
    · exact (increasing mergeAt _ (Nat.zero_le _))

/-- **Two-letter machines attain Pascal partial sums of every polynomial degree.**
On a visible chain ending at an arbitrary natural index there are two total letters. For every
prefix horizon and every type indexed by $i$, the exact required reversible stock is the sum
of the first $i+1$ binomial entries at that horizon, including zeros beyond the row. The same
two letters work at all horizons. The chain and stock use no extra input clock or fresh decoder.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letter maps. The two-letter growth family is local. Proved here. -/
theorem chain (d : ℕ) : ∃ δ : Bool → Fin (d + 1) → Fin (d + 1), ∀ t i,
    stock δ t i = ∑ j ∈ range (i.val + 1), t.choose j := by
  refine ⟨mergeAt,?_⟩; intro t
  induction t with
  | zero =>
    intro i; change 1 = _; rw [sum_range_succ']; simp
  | succ t ih =>
    intro i; refine Fin.cases (by simp [baseChain]) (fun j => ?_) i
    rw [stepChain,ih,ih]; change (∑ x ∈ range (j.val + 1 + 1),t.choose x) +
      (∑ x ∈ range (j.val + 1),t.choose x) = ∑ x ∈ range (j.val + 1 + 1),(t + 1).choose x
    rw [sum_range_succ' (fun x => (t + 1).choose x)]; simp_rw [Nat.choose_succ_succ,sum_add_distrib]
    rw [sum_range_succ' (fun x => t.choose x) (j.val + 1)]; simp; omega

/-- **Two constant letters already force doubling at every tick.**
On two visible states choose one letter for each constant output. Through the supplied horizon
the exact stock in each visible fiber is two raised to that horizon. Each visible letter alone
is idempotent; it is the shared hidden roster under both reusable permutations that matters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The exponential stock example is local. Proved here. -/
theorem exponential (t : ℕ) (q : Bool) : stock (fun a _ : Bool => a) t q = 2 ^ t := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih =>
    have big : (∑ i : Bool, stock (fun a _ : Bool => a) t i) = 2 ^ (t + 1) := by
      simp [ih,pow_succ]; ring
    apply le_antisymm
    · apply max_le; · rw [ih,pow_succ]; omega
      apply Finset.sup_le; intro a _; by_cases e : a = q
      · simpa [e] using big.le
      · simp [e]
    · have lb:=arrivals (fun a _ : Bool => a) t q q
      have eq : univ.filter (fun _ : Bool => q=q) = univ := filter_true_of_mem (fun _ _ => rfl)
      rw [eq,big] at lb; exact lb

end ReversibleStock
