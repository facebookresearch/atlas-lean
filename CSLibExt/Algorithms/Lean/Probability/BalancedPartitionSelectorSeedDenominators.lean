/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Shared seeds selecting one block in every balanced partition -/

@[expose] public section
namespace PartitionSeeds
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- **A balanced menu partitions its roster into disjoint blocks of a common size.**
The empty roster has the empty list of blocks. A block of the specified size may be placed
before any menu covering a disjoint remainder. A menu of the whole finite roster covers every
name exactly once. Block order carries no information about selection.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random
choices. The partition menus are local. Defined here. -/
inductive menu (k : ℕ) : Finset I → List (Finset I) → Prop
  | nil : menu k ∅ []
  | add {A S L} : A.card = k → Disjoint A S → menu k S L → menu k (A ∪ S) (A::L)

/-- **A consistent seed selects exactly one block in every menu using a fixed block table.**
On the finite roster mark blocks by a Boolean function. All partitions of the whole roster
into blocks of the given size must have exactly one marked member. In particular a repeated
block is either marked in every menu where it appears or unmarked in all of them.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies deterministic
outputs at a fixed seed. The consistency test is local. Defined here. -/
def selector (k : ℕ) (f : Finset I → Bool) := ∀ L, menu k univ L →
  (L.map (fun S => (f S).toNat)).sum = 1

omit [Fintype I] in
private theorem fill (k m : ℕ) (S : Finset I) (size : S.card = k * m) : ∃ L, menu k S L := by
  induction m generalizing S with
  | zero => have e : S=∅ := card_eq_zero.mp (by omega); subst S; exact ⟨[],.nil⟩
  | succ m ih =>
    obtain ⟨A,sub,c⟩:=exists_subset_card_eq (s:=S) (n:=k) (by rw [size,Nat.mul_succ]; omega)
    have rest : (S\A).card = k * m := by rw [card_sdiff_of_subset sub,c,size,Nat.mul_succ]; omega
    obtain ⟨L,h⟩:=ih _ rest
    exact ⟨A::L,(union_sdiff_of_subset sub) ▸ menu.add c disjoint_sdiff h⟩

omit [Fintype I] in
private theorem pieces {k : ℕ} {S : Finset I} {L : List (Finset I)} (h : menu k S L) :
    ∀ A ∈ L, A.card = k ∧ A⊆S := by
  induction h with
  | nil => simp
  | add size _ _ ih =>
    intro X mem; rcases List.mem_cons.mp mem with rfl|tl
    · exact ⟨size,subset_union_left⟩
    · exact ⟨(ih _ tl).1,(ih _ tl).2.trans subset_union_right⟩

private theorem twoBlocks {k d : ℕ} (card : Fintype.card I = k * d)
    {A B C E : Finset I} (a : A.card = k) (b : B.card = k) (c : C.card = k) (e : E.card = k)
    (ab : Disjoint A B) (ce : Disjoint C E) (eq : A ∪ B = C ∪ E) :
    ∃ L, menu k univ (A::B::L) ∧ menu k univ (C::E::L) := by
  let W:=(A ∪ B)ᶜ
  have z : W.card = k * (d - 2) := by
    dsimp only [W]; rw [card_compl,card_union_of_disjoint ab,a,b,card]
    rw [Nat.mul_sub]; omega
  obtain ⟨L,h⟩:=fill _ _ _ z
  have append {X Y : Finset I} (x : X.card = k) (y : Y.card = k) (xy : Disjoint X Y)
      (w : W = (X ∪ Y)ᶜ) : menu k univ (X::Y::L) := by
    have yw : Disjoint Y W := by rw [w]; exact disjoint_compl_right.mono_left subset_union_right
    have xw : Disjoint X W := by rw [w]; exact disjoint_compl_right.mono_left subset_union_left
    have t:=menu.add x (Finset.disjoint_union_right.mpr ⟨xy,xw⟩) (menu.add y yw h)
    simpa only [←union_assoc,w,sup_compl_eq_top,top_eq_univ] using t
  exact ⟨L,append a b ab rfl,append c e ce (congrArg Compl.compl eq)⟩

private theorem transfer {k d : ℕ} (card : Fintype.card I = (k + 1) * d)
    (f : Finset I → Bool) (ok : selector (k + 1) f) {i j : I} (ij : i ≠ j)
    {A B : Finset I} (a : A.card = k) (b : B.card = k) (ai : i ∉ A) (aj : j ∉ A)
    (bi : i ∉ B) (bj : j ∉ B) (dis : Disjoint A B) :
    (f (insert i A)).toNat + (f (insert j B)).toNat =
      (f (insert j A)).toNat + (f (insert i B)).toNat := by
  have x : Disjoint (insert i A) (insert j B) := by simp [Ne.symm ij,aj,bi,dis]
  have y : Disjoint (insert j A) (insert i B) := by simp [ij,ai,bj,dis]
  have eq : insert i A ∪ insert j B = insert j A ∪ insert i B := by ext; simp; tauto
  obtain ⟨L,h,h'⟩:=twoBlocks card (by simp [ai,a]) (by simp [bj,b])
    (by simp [aj,a]) (by simp [bi,b]) x y eq
  have z:=ok _ h; have z':=ok _ h'; simp only [List.map_cons,List.sum_cons] at z z'; omega

omit [Fintype I] in
private theorem constant {k : ℕ} {V : Type*} (f : Finset I → V)
    (same : ∀ A : Finset I, A.card = k → ∀ i ∉ A, ∀ j ∉ A, f (insert i A) = f (insert j A))
    {X Y : Finset I} (x : X.card = k + 1) (y : Y.card = k + 1) : f X = f Y := by
  classical
  generalize h : (X\Y).card = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases eq : X = Y; · rw [eq]
    have out : ¬X⊆Y := fun sb => eq (eq_of_subset_of_card_le sb (by omega))
    have off : ¬Y⊆X := fun sb => eq (eq_of_subset_of_card_le sb (by omega)).symm
    obtain ⟨i,xi,yi⟩:=not_subset.mp out; obtain ⟨j,yj,xj⟩:=not_subset.mp off
    let A:=X.erase i; have a : A.card = k := by simp [A,card_erase_of_mem xi,x]
    have fresh : j ∉ A := fun t => xj (erase_subset _ _ t)
    have first:=same A a i (by simp [A]) j fresh
    have less : ((insert j A)\Y).card < n := by
      have cut : (insert j A)\Y = (X\Y).erase i := by ext; simp [A]; grind
      rw [cut,card_erase_of_mem (mem_sdiff.mpr ⟨xi,yi⟩),h]
      have nz:=card_pos.mpr ⟨i,mem_sdiff.mpr ⟨xi,yi⟩⟩; omega
    exact (by simpa [A,xi] using first : f X = f (insert j A)).trans
      (ih _ less (by simp [a,fresh]) rfl)

omit [Fintype I] in
private theorem starSum (i : I) {k : ℕ} {L : List (Finset I)} {S : Finset I} (h : menu k S L) :
    (L.map (fun A => (decide (i ∈ A)).toNat)).sum = (decide (i ∈ S)).toNat := by
  induction h with
  | nil => simp
  | @add A S L _ dis _ ih =>
    simp only [List.map_cons,List.sum_cons,ih,mem_union]
    by_cases a : i ∈ A <;> by_cases s : i ∈ S <;>
      simp_all [disjoint_left.mp dis]

/-- **Every consistent deterministic table on balanced partitions chooses one underlying name.**
A finite roster has $kd$ names, with block size $k$ at least two and at least three blocks per
menu. A Boolean table is tested on every partition into blocks of that size. It selects one
block in every menu exactly when its value on every legal block is membership of one fixed
name. No choice is prescribed on smaller or larger blocks. The element may depend on the seed
but not on the partition.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies deterministic
choices. The common-name rigidity is local. Proved here. -/
theorem star (k d : ℕ) (width : 2 ≤ k) (big : 3 ≤ d) (card : Fintype.card I = k * d)
    (f : Finset I → Bool) :
    selector k f ↔ ∃ i, ∀ A : Finset I, A.card = k → f A = decide (i ∈ A) := by
  classical
  constructor
  · intro ok; obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have avoid : ∀ A B : Finset I, A.card = s + 1 → B.card = s + 1 → Disjoint A B →
        ¬(f A = true ∧ f B = true) := by
      intro A B a b h both; obtain ⟨L,t,_⟩:=twoBlocks card a b a b h h rfl
      have z:=ok _ t; simp [both.1,both.2] at z
    have someSwap : ∃ A : Finset I, A.card = s ∧ ∃ i ∉ A, ∃ j ∉ A,
        f (insert i A) = true ∧ f (insert j A) = false := by
      by_contra! none
      have uniform {X Y : Finset I} := constant f (X:=X) (Y:=Y) (k:=s) (fun A a i ai j aj => by
        have p:=none A a i ai j aj; have q:=none A a j aj i ai
        cases x:f (insert i A) <;> cases y:f (insert j A) <;> simp_all)
      obtain ⟨L,h⟩:=fill (s + 1) d (univ : Finset I) (by simpa using card)
      have length {T : Finset I} {l : List (Finset I)} (t : menu (s + 1) T l) :
          T.card = (s + 1) * l.length := by
        induction t with
        | nil => simp
        | add size dis _ ih => rw [card_union_of_disjoint dis,size,ih]; simp; ring
      have len : L.length = d := by have z:=length h; rw [card_univ,card] at z; nlinarith
      have pick:=ok _ h; have non : L≠[] := by rintro rfl; simp at pick
      obtain ⟨Q,l,rfl⟩:=List.exists_cons_of_ne_nil non
      have all A (mem : A ∈ Q::l) := uniform ((pieces h Q (by simp)).1) ((pieces h A mem).1)
      have mapped : (Q::l).map (fun A => (f A).toNat) =
          List.replicate (Q::l).length (f Q).toNat := by
        apply List.map_eq_replicate_iff.mpr; exact fun A mem => congrArg Bool.toNat (all _ mem).symm
      rw [mapped,len,List.sum_replicate] at pick; cases e:f Q <;> simp_all
    obtain ⟨A,a,i,ai,j,aj,yes,no⟩:=someSwap; have ij : i ≠ j := by rintro rfl; simp_all
    have every (B : Finset I) (b : B.card = s) (bi : i ∉ B) (bj : j ∉ B) :
        f (insert i B) = true := by
      let used:=insert i (insert j (A ∪ B)); have small : used.card ≤ 2 * s + 2 := by
        have x:=card_insert_le i (insert j (A ∪ B)); have y:=card_insert_le j (A ∪ B)
        have u:=card_union_le A B
        dsimp only [used]; omega
      obtain ⟨C,out,c⟩:=exists_subset_card_eq (s:=usedᶜ) (n:=s) (by
        rw [card_compl,card]; apply Nat.le_sub_of_add_le
        exact le_trans (by omega : _ ≤ (s + 1) * 3) (Nat.mul_le_mul_left (s + 1) big))
      have disA : Disjoint A C := disjoint_left.mpr
        (fun x ax cx => (mem_compl.mp (out cx)) (by simp [used,ax]))
      have disB : Disjoint B C := disjoint_left.mpr
        (fun x bx cx => (mem_compl.mp (out cx)) (by simp [used,bx]))
      have ci : i ∉ C := fun hi => (mem_compl.mp (out hi)) (by simp [used])
      have cj : j ∉ C := fun hj => (mem_compl.mp (out hj)) (by simp [used])
      have l:=transfer card f ok ij a c ai aj ci cj disA
      have r:=transfer card f ok ij b c bi bj ci cj disB
      rw [yes,no] at l
      cases c1:f (insert i B) <;> cases c2:f (insert j B) <;>
        cases c3:f (insert i C) <;> cases c4:f (insert j C) <;> simp_all
    have blind (B : Finset I) (b : B.card = s + 1) (missing : i ∉ B) : f B = false := by
      obtain ⟨C,out,c⟩:=exists_subset_card_eq (s:=(insert i (insert j B))ᶜ) (n:=s) (by
        have u:=card_insert_le i (insert j B); have v:=card_insert_le j B
        rw [card_compl,card]; apply Nat.le_sub_of_add_le
        exact le_trans (by omega : _ ≤ (s + 1) * 3) (Nat.mul_le_mul_left (s + 1) big))
      have ci : i ∉ C := fun t => mem_compl.mp (out t) (by simp)
      have cj : j ∉ C := fun t => mem_compl.mp (out t) (by simp)
      have dis : Disjoint (insert i C) B := disjoint_left.mpr (by
        intro x xc xb; rcases mem_insert.mp xc with rfl|xc; · exact missing xb
        exact mem_compl.mp (out xc) (by simp [xb]))
      have cannot:=avoid _ _ (by simp [ci,c]) b dis; cases z:f B <;> simp_all [every C c ci cj]
    refine ⟨i,fun B b => ?_⟩; by_cases inside : i ∈ B
    · obtain ⟨L,h⟩:=fill (s + 1) (d - 1) Bᶜ (by
        rw [card_compl,card,b]; rw [Nat.mul_sub,Nat.mul_one])
      have til : menu (s + 1) univ (B::L) := by simpa using menu.add b disjoint_compl_right h
      have zero : ∀ X ∈ L, (f X).toNat = 0 := fun X mem => by
        obtain ⟨x,sub⟩:=pieces h X mem; rw [blind X x (fun h => mem_compl.mp (sub h) inside)]; rfl
      have sumZero := List.sum_eq_zero (l:=L.map (fun X => (f X).toNat)) (by simpa using zero)
      have z:=ok _ til; cases fB:f B <;> simp_all
    · simp [inside,blind B b inside]
  · rintro ⟨i,law⟩ L h; have eq := List.map_congr_left (l:=L) (fun A mem =>
      congrArg Bool.toNat (law A (pieces h A mem).1))
    rw [eq,starSum i h]; simp


/-- **Block ticket counts fit one shared seed bank exactly when they sum hidden name tickets.**
With a finite roster of $kd$ names, $k$ at least two and $d$ at least three, prescribe the
number of equally likely seed tickets selecting each legal size-$k$ block. The bank has a
given natural size, possibly zero. It can choose one block consistently across every balanced
partition exactly when there are nonnegative integer ticket counts on individual names of the
same total size whose sums over each legal block give the prescribed observations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite randomized
outputs. The ticket realization is local. Proved here. -/
theorem tickets (k d M : ℕ) (width : 2 ≤ k) (big : 3 ≤ d) (card : Fintype.card I = k * d)
    (H : Finset I → ℕ) :
    (∃ f : Fin M → Finset I → Bool, (∀ p, selector k (f p)) ∧
      ∀ B, B.card = k → (∑ p, (f p B).toNat) = H B) ↔
    ∃ a : I → ℕ, (∑ i, a i) = M ∧ ∀ B, B.card = k → (∑ i ∈ B,a i) = H B := by
  classical
  have regroup (g : Fin M → I) (B : Finset I) :
      (∑ i ∈ B, (univ.filter (fun p => g p = i)).card) = ∑ p, (decide (g p ∈ B)).toNat := by
    have count (i : I) : (univ.filter (fun p => g p = i)).card =
        ∑ p, if g p = i then (1:ℕ) else 0 :=
      by simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) (fun p => g p = i) univ).symm
    simp_rw [count]; rw [sum_comm]; apply sum_congr rfl; intro p _
    by_cases h : g p ∈ B <;> simp [h,sum_ite_eq]
  constructor
  · rintro ⟨f,ok,seen⟩; choose g key using fun p => (star k d width big card _).mp (ok p)
    refine ⟨fun i => (univ.filter (fun p => g p = i)).card,?_,?_⟩
    · simpa using regroup g univ
    · intro B b; rw [regroup,←seen B b]; apply sum_congr rfl; intro p _; rw [key p B b]
  · rintro ⟨a,sum,see⟩
    let E := Σ i : I, Fin (a i)
    let e : Fin M ≃ E := Fintype.equivOfCardEq (by simp [E,Fintype.card_sigma,sum])
    refine ⟨fun p B => decide ((e p).1 ∈ B),
      fun p => (star k d width big card _).mpr ⟨(e p).1,fun _ _ => rfl⟩,?_⟩
    intro B b; rw [←see B b]
    have joint:=Equiv.sum_comp e (fun q : E => (decide (q.1 ∈ B)).toNat)
    rw [joint,Fintype.sum_sigma]
    calc
      _ = ∑ i : I, if i ∈ B then a i else 0 := by
        apply sum_congr rfl; intro i _; by_cases hi : i ∈ B <;> simp [hi]
      _ = _ := by rw [←sum_filter]; simp

/-- **Uniform block marginals inflate the least shared seed denominator by the block size.**
There are $kd$ names, at least two per block and at least three blocks per menu. On a positive
bank of equally weighted seeds every menu must be uniform over its own blocks. The same block
must be chosen on the same seeds in every menu containing it. All of this is possible exactly
when the bank size is divisible by the size of the whole roster, not just the number of blocks
in one menu. The required factor between these denominators is unbounded as block size varies.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies equiprobable
choices. The common partition seed bound is local. Proved here. -/
theorem denominator (k d M : ℕ) (width : 2 ≤ k) (big : 3 ≤ d) (positive : 0 < M)
    (card : Fintype.card I = k * d) :
    (∃ f : Fin M → Finset I → Bool, (∀ p, selector k (f p)) ∧
      ∀ B, B.card = k → d * (∑ p, (f p B).toNat) = M) ↔ k * d ∣ M := by
  classical
  have dp : 0 < d := by omega
  constructor
  · rintro ⟨f,ok,observed⟩; let H:=fun B => ∑ p, (f p B).toNat
    obtain ⟨a,total,blocks⟩:=(tickets k d M width big card H).mp ⟨f,ok,fun _ _ => rfl⟩
    have eq (i j : I) : a i = a j := by
      obtain ⟨A,out,size⟩:=exists_subset_card_eq (s:=({i,j} : Finset I)ᶜ) (n:=k - 1) (by
        rw [card_compl,card]; apply Nat.le_sub_of_add_le
        have c:=card_insert_le i ({j} : Finset I); simp only [card_singleton] at c
        exact le_trans (by omega : _ ≤ k * 3) (Nat.mul_le_mul_left k big))
      have ai : i ∉ A := fun h => mem_compl.mp (out h) (by simp)
      have aj : j ∉ A := fun h => mem_compl.mp (out h) (by simp)
      have si : (insert i A).card = k := by simp [ai,size]; omega
      have sj : (insert j A).card = k := by simp [aj,size]; omega
      have equal := (Nat.mul_right_inj dp.ne').mp ((observed _ si).trans (observed _ sj).symm)
      change H (insert i A) = H (insert j A) at equal
      rw [←blocks _ si,←blocks _ sj,sum_insert ai,sum_insert aj] at equal; omega
    have non : Nonempty I := Fintype.card_pos_iff.mp (by rw [card]; positivity)
    let i:=Classical.choice non; refine ⟨a i,?_⟩
    have all : a = fun _ => a i := funext (fun j => eq j i); rw [all] at total
    simpa [card] using total.symm
  · rintro ⟨m,hm⟩
    have pos : 0 < m := by
      by_contra! z; have zero : m = 0 := by omega
      exact positive.ne' (by simpa [zero] using hm)
    have wt : ∃ a : I → ℕ, (∑ i, a i) = M ∧ ∀ B : Finset I,B.card = k → (∑ i ∈ B,a i) = k * m :=
      ⟨fun _ => m,by simp [card,hm],fun B b => by simp [b]⟩
    obtain ⟨f,ok,out⟩:=(tickets k d M width big card (fun _ => k * m)).mpr wt
    exact ⟨f,ok,fun B b => by rw [out _ b,hm]; ring⟩


/-- **Balanced rational scores on every partition have an additive name calibration.**
A finite roster has $kd$ names, with $k$ at least two and $d$ at least three. Assign an
arbitrary rational score to each legal block of size $k$. If every partition has the same
sum of block scores, one signed rational weight per name reproduces every legal block score
by addition. No Boolean selection rule, nonnegativity, or shared seed realization is assumed.
Thus consistency of the partition totals calibrates signed scores, not necessarily probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite outcomes. The
signed block calibration is local. Proved here. -/
theorem calibrate (k d : ℕ) (width : 2 ≤ k) (big : 3 ≤ d) (card : Fintype.card I = k * d)
    (F : Finset I → ℚ) (z : ℚ) (same : ∀ L, menu k univ L → (L.map F).sum = z) :
    ∃ a : I → ℚ, ∀ S : Finset I, S.card = k → F S = ∑ i ∈ S, a i := by
  classical
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have spare (W : Finset I) (small : W.card ≤ 2 * s + 2) : ∃ C ⊆ Wᶜ, C.card = s := by
    apply exists_subset_card_eq; rw [card_compl,card]; apply Nat.le_sub_of_add_le
    exact le_trans (by omega : _ ≤ (s + 1) * 3) (Nat.mul_le_mul_left (s + 1) big)
  have gain (i j : I) (A B : Finset I) (a : A.card = s) (b : B.card = s)
      (ia : i ∉ A) (ja : j ∉ A) (ib : i ∉ B) (jb : j ∉ B) :
      F (insert i A) - F (insert j A) = F (insert i B) - F (insert j B) := by
    by_cases equal : i = j; · simp [equal]
    let W:=insert i (insert j (A ∪ B))
    obtain ⟨C,out,c⟩:=spare W (by
      have x:=card_insert_le i (insert j (A ∪ B)); have y:=card_insert_le j (A ∪ B)
      have u:=card_union_le A B; dsimp only [W]; omega)
    have ci : i ∉ C := fun h => mem_compl.mp (out h) (by simp [W])
    have cj : j ∉ C := fun h => mem_compl.mp (out h) (by simp [W])
    have localEq (T : Finset I) (t : T.card = s) (it : i ∉ T) (jt : j ∉ T) (incl : T⊆A ∪ B) :
        F (insert i T) - F (insert j T) = F (insert i C) - F (insert j C) := by
      have dis : Disjoint T C := disjoint_left.mpr (fun x xt xc =>
        mem_compl.mp (out xc) (mem_insert_of_mem (mem_insert_of_mem (incl xt))))
      have x : Disjoint (insert i T) (insert j C) := by simp [Ne.symm equal,jt,ci,dis]
      have y : Disjoint (insert j T) (insert i C) := by simp [equal,it,cj,dis]
      have eq : insert i T ∪ insert j C = insert j T ∪ insert i C := by ext; simp; tauto
      obtain ⟨L,h,h'⟩:=twoBlocks card (by simp [it,t]) (by simp [cj,c])
        (by simp [jt,t]) (by simp [ci,c]) x y eq
      have p:=same _ h; have q:=same _ h'; simp only [List.map_cons,List.sum_cons] at p q; linarith
    exact (localEq A a ia ja subset_union_left).trans (localEq B b ib jb subset_union_right).symm
  have non : Nonempty I := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  let o:=Classical.choice non
  have temp (i j : I) : ∃ C ⊆ ({i,j,o} : Finset I)ᶜ, C.card = s := spare _ (by
    have t:=card_insert_le i ({j,o} : Finset I); have v:=card_insert_le j ({o} : Finset I)
    simp only [card_singleton] at v; omega)
  choose C sub sz using temp
  have miss (i j x : I) (h : x ∈ ({i,j,o} : Finset I)) : x ∉ C i j :=
    fun mem => mem_compl.mp (sub i j mem) h
  let g:=fun i => F (insert i (C i o)) - F (insert o (C i o))
  have key i j (A : Finset I) (a : A.card = s) (ai : i ∉ A) (aj : j ∉ A) :
      F (insert i A) - F (insert j A) = g i - g j := by
    have a1:=gain i j A (C i j) a (sz ..) ai aj (miss _ _ _ (by simp)) (miss _ _ _ (by simp))
    have a2:=gain i o (C i j) (C i o) (sz ..) (sz ..) (miss _ _ _ (by simp)) (miss _ _ _ (by simp))
      (miss _ _ _ (by simp)) (miss _ _ _ (by simp))
    have a3:=gain j o (C i j) (C j o) (sz ..) (sz ..) (miss _ _ _ (by simp)) (miss _ _ _ (by simp))
      (miss _ _ _ (by simp)) (miss _ _ _ (by simp))
    dsimp only [g]; linarith
  let residual:=fun A => F A - ∑ i ∈ A,g i
  have fixed {A B : Finset I} := constant residual (k:=s) (X:=A) (Y:=B) (by
    intro T t i it j jt; dsimp only [residual]; rw [sum_insert it,sum_insert jt]
    linarith only [key i j T t it jt])
  obtain ⟨T,_,t⟩:=exists_subset_card_eq (s:=(univ : Finset I)) (n:=s + 1) (by
    rw [card_univ,card]; exact le_trans (by omega : _ ≤ (s + 1) * 3) (Nat.mul_le_mul_left _ big))
  let delta:=residual T / (s + 1 : ℕ)
  refine ⟨fun i => g i + delta,?_⟩; intro A a; have eq:=fixed a t
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,a]; dsimp only [residual] at eq
  have mul : ((s + 1 : ℕ) : ℚ) * delta = residual T := by dsimp only [delta]; field_simp
  linarith

end PartitionSeeds
