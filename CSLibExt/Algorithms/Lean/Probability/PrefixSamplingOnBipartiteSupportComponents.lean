/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Joint early stopping with allowed pairs of output labels -/

@[expose] public section
namespace PairedPrefixes
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]
private def row (A : I → J → ℕ) (i : I) := ∑ j,A i j
private def col (A : I → J → ℕ) (j : J) := ∑ i,A i j
private def weight (A : I → J → ℕ) := ∑ i,row A i
private theorem flip (A : I → J → ℕ) : (∑ j,col A j)=weight A := sum_comm

private theorem fill (a : I → ℕ) (b : J → ℕ) (M : I → J → ℕ)
    (left : ∀ i, row M i ≤ a i) (right : ∀ j, col M j ≤ b j) :
    ∃ N : I → J → ℕ, (∀ i j,M i j≤N i j) ∧ (∀ i,row N i≤a i) ∧ (∀ j,col N j≤b j) ∧
      weight N=min (∑ i,a i) (∑ j,b j) := by
  classical
  let cap:=min (∑ i,a i) (∑ j,b j)
  generalize val:cap-weight M=n
  induction n using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    have l:=sum_le_sum (s:=univ) (fun i _ => left i)
    have r:=sum_le_sum (s:=univ) (fun j _ => right j)
    change weight M≤∑ i,a i at l; rw [flip] at r
    by_cases e:weight M=cap; · exact ⟨M,fun _ _ => le_rfl,left,right,e⟩
    obtain ⟨i,sl⟩ : ∃ i,row M i<a i := by
      by_contra! h; have eq:=sum_le_sum (s:=univ) (fun i _ => h i)
      change _≤weight M at eq; dsimp [cap] at e; omega
    obtain ⟨j,sr⟩ : ∃ j,col M j<b j := by
      by_contra! h; have eq:=sum_le_sum (s:=univ) (fun i _ => h i); rw [flip] at eq
      dsimp [cap] at e; omega
    let N:=fun x y => M x y+(if x=i then if y=j then 1 else 0 else 0)
    have rl x : row N x=row M x+(if x=i then 1 else 0) := by
      by_cases v:x=i <;> simp [N,row,v,sum_add_distrib]
    have cl y : col N y=col M y+(if y=j then 1 else 0) := by
      by_cases v:y=j <;> simp [N,col,v,sum_add_distrib]
    have size : weight N=weight M+1 := by simp [weight,rl,sum_add_distrib]
    have below : weight M<cap := lt_of_le_of_ne (le_min l r) e
    have rbound x : row N x ≤ a x := by rw [rl]; split_ifs <;> grind
    have cbound y : col N y ≤ b y := by rw [cl]; split_ifs <;> grind
    obtain ⟨P,inc,h,k,ok⟩ := ih (cap-weight N) (by omega) N rbound cbound rfl
    exact ⟨P,fun x y => (Nat.le_add_right ..).trans (inc x y),h,k,ok⟩

/-- **Resolved pair stocks form a coherent fair-bit prefix inventory.**
In one rectangular component with finite label alphabets, each clock counts prefixes that have
already fixed each pair of outputs. Appending a bit preserves every fixed pair, forcing at
least two children for each earlier prefix. The sums over either output do not exceed the
corresponding supplied row and column floors at that clock. Other support components use
disjoint output labels; their resolved stocks add. A zero stock specifies no early output.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random input bits.
The paired-prefix inventory is local. Defined here. -/
def coherent (a : ℕ → I → ℕ) (b : ℕ → J → ℕ) (P : ℕ → I → J → ℕ) :=
  (∀ t i, (∑ j,P t i j)≤a t i) ∧ (∀ t j,(∑ i,P t i j)≤b t j) ∧
  ∀ t i j,2*P t i j≤P (t+1) i j

/-- **A complete support rectangle attains the marginal floor bound at every clock.**
Take finite row and column labels. At successive clocks each row and column floor at least
doubles. All pairs of labels in this component are allowed. A single coherent inventory
attains at every clock the smaller total of the row and column floors. Whenever the two
floor totals agree, the attaining inventory realizes every row and column exactly, including
at a prescribed terminal clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies fair-bit clocks. The
simultaneous paired floor bound is local. Proved here. -/
theorem rectangle (a : ℕ → I → ℕ) (b : ℕ → J → ℕ) (up : ∀ t i, 2 * a t i ≤ a (t + 1) i)
    (down : ∀ t j, 2 * b t j ≤ b (t + 1) j) : ∃ P, coherent a b P ∧ ∀ t,
    (∑ i,∑ j,P t i j)=min (∑ i,a t i) (∑ j,b t j) ∧
    ((∑ i,a t i)=(∑ j,b t j) → (∀ i,(∑ j,P t i j)=a t i) ∧ ∀ j,(∑ i,P t i j)=b t j) := by
  classical
  let Good:=fun t (M : I → J → ℕ) => (∀ i,row M i≤a t i) ∧ (∀ j,col M j≤b t j) ∧
    weight M=min (∑ i,a t i) (∑ j,b t j)
  let S:=fun t => {M : I → J → ℕ // Good t M}
  obtain ⟨A,_,ra,ca,ma⟩:=fill (a 0) (b 0) (fun _ _ => 0) (by simp [row]) (by simp [col])
  have move t (m : S t) : ∃ k : S (t+1), ∀ i j,2*m.val i j≤k.val i j := by
    let M:=fun i j => 2*m.val i j
    have r i : row M i≤a (t+1) i := by
      change (∑ j,2*m.val i j)≤_; rw [←mul_sum]
      exact (Nat.mul_le_mul_left 2 (m.property.1 i)).trans (up ..)
    have c j : col M j≤b (t+1) j := by
      change (∑ i,2*m.val i j)≤_; rw [←mul_sum]
      exact (Nat.mul_le_mul_left 2 (m.property.2.1 j)).trans (down ..)
    obtain ⟨N,more,nr,nc,best⟩:=fill _ _ M r c; exact ⟨⟨N,nr,nc,best⟩,more⟩
  let make : (t : ℕ) → S t := Nat.rec (motive:=S) ⟨A,ra,ca,ma⟩ (fun t m => (move t m).choose)
  refine ⟨fun t => (make t).val,⟨fun t => (make t).property.1,fun t => (make t).property.2.1,
    fun t => (move t (make t)).choose_spec⟩,?_⟩
  intro t; obtain ⟨rows,cols,size⟩:=(make t).property
  refine ⟨size,?_⟩; intro equal
  have rc : weight (make t).val=∑ i,a t i := by rw [size,←equal,min_self]
  have cc : (∑ j,col (make t).val j)=∑ j,b t j := by rw [flip,rc,equal]
  exact ⟨fun i => (sum_eq_sum_iff_of_le (fun i _ => rows i)).mp rc i (mem_univ _),
    fun j => (sum_eq_sum_iff_of_le (fun j _ => cols j)).mp cc j (mem_univ _)⟩

private theorem chooseSlots {A K : Type*} [Fintype K] [DecidableEq K] (S : Finset A) (c : K → ℕ)
    (enough : (∑ i, c i) ≤ S.card) : ∃ F : A → Option K, (∀ i, (S.filter (fun x => F x =
        some i)).card = c i) := by
  classical
  let L:=Σ i, Fin (c i)
  have card : Fintype.card L≤S.card := by simpa [L,Fintype.card_sigma] using enough
  have cl : Fintype.card L ≤ Fintype.card S := by simpa only [Fintype.card_coe] using card
  let embed : L ↪ S := ((Fintype.equivFin L).toEmbedding.trans (Fin.castLEEmb cl)).trans
      (Fintype.equivFin S).symm.toEmbedding
  let U:=fun y : L => (embed y).val
  have inj : Function.Injective U := Subtype.val_injective.comp embed.injective
  let F:=fun x => if h:∃ y,U y=x then some h.choose.1 else none
  have tag y : F (U y)=some y.1 := by
    have ex : ∃ b,U b=U y := ⟨y,rfl⟩
    have id : ex.choose=y := inj ex.choose_spec
    simp only [F,dite_eq_left ex,id]
  refine ⟨F,fun i => ?_⟩
  have eq : (S.filter (fun x => F x=some i))=univ.image (fun j : Fin (c i) => U ⟨i,j⟩) := by
    ext x; constructor
    · intro m; have h:=(mem_filter.mp m).2; dsimp only [F] at h; split at h
      · rename_i yes; have e:=yes.choose_spec; have eq:=Option.some.inj h
        generalize m : yes.choose=v at e eq; obtain ⟨k,j⟩:=v; change k=i at eq; subst k
        exact mem_image.mpr ⟨j,mem_univ _,e⟩
      · contradiction
    · intro hit; obtain ⟨j,_,rfl⟩:=mem_image.mp hit
      exact mem_filter.mpr ⟨(embed ⟨i,j⟩).property,tag _⟩
  rw [eq,card_image_of_injective _ (fun a b h => by
    exact Fin.ext (congrArg (fun z : L => z.2.val) (inj h))),card_univ,Fintype.card_fin]

/-- **Coherent integer inventories are realized on the original fair-bit tree.**
For a finite label alphabet, the nonnegative number of prefixes for each label doubles
or grows faster at the next clock. The sum at clock $t$ is at most $2^t$. There is one
prefix-label assignment with exactly these counts. Its prefixes are actual binary strings of
that length; once labelled, a string keeps its label at both children.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies binary randomness.
The physical prefix assignment is local. Proved here. -/
-- A label may itself be a row/column pair, and forbidden labels can have identically zero
-- prescribed stock.
theorem realize {K : Type*} [Fintype K] [DecidableEq K] (c : ℕ → K → ℕ)
    (grow : ∀ t i, 2 * c t i ≤ c (t + 1) i) (cap : ∀ t, (∑ i, c t i) ≤ 2 ^ t) :
    ∃ f : (t : ℕ) → (Fin t → Bool) → Option K,
      (∀ t i,(univ.filter (fun x => f t x=some i)).card=c t i) ∧
      ∀ t x i,f t x=some i → ∀ bit : Bool,f (t+1) (Fin.cons bit x)=some i := by
  classical
  let Stock:=fun t (f : (Fin t → Bool) → Option K) => ∀ i,(univ.filter
      (fun x => f x=some i)).card=c t i
  let S:=fun t => {f : (Fin t → Bool) → Option K // Stock t f}
  obtain ⟨f,h⟩:=chooseSlots (univ : Finset (Fin 0 → Bool)) (c 0) (by simpa using cap 0)
  have step t (p : S t) : ∃ q : S (t+1), ∀ x i,p.val x=some i → ∀ b,q.val (Fin.cons b x)=some i :=
      by
    let prev:=fun x : Fin (t+1) → Bool => p.val (Fin.tail x)
    have double i : (univ.filter (fun x => prev x=some i)).card=2*c t i := by
      let e:=Fin.consEquiv (fun _ : Fin (t+1) => Bool)
      have eq : ∑ x : Fin (t+1) → Bool, (if prev x=some i then 1 else 0) =
          ∑ x : Bool × (Fin t → Bool), (if p.val x.2=some i then 1 else 0) := by
        simpa [e,prev] using (e.sum_comp (fun x => if prev x=some i then (1:ℕ)else 0)).symm
      simp only [sum_boole,Nat.cast_id] at eq; rw [eq]
      have u : (univ.filter (fun x : Bool × (Fin t → Bool) => p.val x.2=some i))=univ ×ˢ
          (univ.filter (fun x => p.val x=some i)) := by ext; simp
      rw [u,card_product,card_univ,Fintype.card_bool,p.property]
    let free:=univ.filter (fun x => prev x=none)
    have total : free.card+(∑ i,2*c t i)=2^(t+1) := by
      have f:=sum_fiberwise (s:=univ) prev (fun _ => (1:ℕ)); rw [Fintype.sum_option] at f
      simpa [free,double,add_comm,mul_comm] using f
    let missing:=fun i => c (t+1) i-2*c t i
    have room : (∑ i, missing i) ≤ free.card := by
      dsimp only [missing]; rw [sum_tsub_distrib _ (fun i _ => grow t i)]; have b:=cap (t+1); omega
    obtain ⟨g,m⟩ := chooseSlots free missing room
    let next:=fun x => if prev x=none then g x else prev x
    have count i : (univ.filter (fun x => next x=some i)).card=c (t+1) i := by
      have part : (univ.filter (fun x => next x=some i))=(free.filter (fun x => g x=some i)) ∪
          (univ.filter (fun x => prev x=some i)) := by
            ext x; by_cases e:prev x=none <;> simp [free,next,e]
      rw [part,card_union_of_disjoint,m,double]; · dsimp [missing]; have h:=grow t i; omega
      apply disjoint_left.mpr; intro x a b; have e:=(mem_filter.mp (mem_filter.mp a).1).2
      have k:=(mem_filter.mp b).2; grind
    exact ⟨⟨next,count⟩,fun x i a b => by simp [next,prev,a]⟩
  let make : (t : ℕ) → S t := Nat.rec (motive:=S) ⟨f,h⟩ (fun t p => (step t p).choose)
  exact ⟨fun t => (make t).val,fun t => (make t).property,fun t => (step t (make t)).choose_spec⟩


/-- **One prefix tree attains the scaled marginal floors on every rectangular component.**
Let $D$ be a finite index set and, for each $d\in D$, let $I_d$ and $J_d$ be finite types. Let
$H$ be a natural number and $a_d:I_d\to\mathbb N$, $b_d:J_d\to\mathbb N$ counts with
$\sum_i a_{d,i}=\sum_j b_{d,j}$ for every $d$ and $\sum_d\sum_i a_{d,i}=2^H$. Then there is a
map $f$ giving each binary string of each length $t$ either no label or a label $(d,i,j)$
with $i\in I_d$, $j\in J_d$, such that: a string labelled $k$ has both children (the string
with one new bit placed at index $0$) labelled $k$; for every $t$ and every $d$, the number of
strings of length $t$ labelled in component $d$ is
$\min\bigl(\sum_i\lfloor 2^t a_{d,i}/2^H\rfloor,\ \sum_j\lfloor 2^t b_{d,j}/2^H\rfloor\bigr)$;
and at $t=H$, for every $d$, $i$ and $j$, exactly $a_{d,i}$ strings carry a label $(d,i,\cdot)$
and exactly $b_{d,j}$ strings carry a label $(d,\cdot,j)$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies binary random tapes.
The rectangular-support stopping theorem is local. Proved here. -/
theorem tree {D : Type*} [Fintype D] [DecidableEq D] (I J : D → Type*)
    [∀ d, Fintype (I d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (I d)] [∀ d, DecidableEq (J d)]
    (H : ℕ) (a : (d : D) → I d → ℕ) (b : (d : D) → J d → ℕ)
    (equal : ∀ d, (∑ i, a d i) = ∑ j, b d j) (budget : (∑ d, ∑ i, a d i) = 2 ^ H) :
    let L:=Σ d, I d × J d
    ∃ f : (t : ℕ) → (Fin t → Bool) → Option L,
      (∀ t x k,f t x=some k → ∀ v,f (t+1) (Fin.cons v x)=some k) ∧
      ∀ t, let P:=fun d (i : I d) (j : J d) => (univ.filter (fun x => f t x=some ⟨d,i,j⟩)).card
           (∀ d,(∑ i,∑ j,P d i j)=min (∑ i,(2^t*a d i)/2^H) (∑ j,(2^t*b d j)/2^H)) ∧
           (t=H → ∀ d,(∀ i,(∑ j,P d i j)=a d i) ∧ ∀ j,(∑ i,P d i j)=b d j) := by
  classical
  intro L; let scaled:=fun t x : ℕ => (2^t*x)/2^H
  have twice t x : 2*scaled t x≤scaled (t+1) x := by
    dsimp only [scaled]; convert Nat.mul_div_le_mul_div_assoc 2 (2^t*x) (2^H) using 1; ring_nf
  have localBank d:=rectangle (fun t i => scaled t (a d i)) (fun t j => scaled t (b d j))
    (fun t i => twice t _) (fun t j => twice t _)
  choose N valid best using localBank
  let c:=fun (t : ℕ) (v : L) => N v.1 t v.2.1 v.2.2
  have cap t : (∑ v,c t v)≤2^t := by
    have positive : 0<2^H := by positivity
    refine Nat.le_of_mul_le_mul_right (c:=2^H) ?_ positive
    dsimp only [c]; rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
    calc
      _ ≤ (∑ d,∑ i,scaled t (a d i))*2^H := by
        apply Nat.mul_le_mul_right; apply sum_le_sum; intro d _
        rw [(best d t).1]; exact min_le_left ..
      _ ≤ ∑ d,∑ i,2^t*a d i := by
        rw [sum_mul]; apply sum_le_sum; intro d _; rw [sum_mul]; apply sum_le_sum
        intro i _; exact Nat.div_mul_le_self ..
      _ = _ := by simp_rw [←mul_sum]; rw [budget]
  obtain ⟨f,cnt,inherit⟩:=realize c (fun t v => (valid v.1).2.2 t v.2.1 v.2.2) cap
  refine ⟨f,inherit,?_⟩; intro t P
  have id d (i : I d) (j : J d) : P d i j=N d t i j := cnt t ⟨d,i,j⟩
  constructor
  · intro d; simp_rw [id]; exact (best d t).1
  · intro eq d; subst t; simp_rw [id]; have pos : 0<2^H := by positivity
    have s (x : ℕ) : scaled H x=x := Nat.mul_div_cancel_left _ pos
    have facts:=(best d H).2 (by simpa only [s] using equal d)
    simpa only [s] using facts

/-- **A corner test with eight tickets characterizes equalities of component labels.**
For a relation $R$ between types $A$ and $B$, the following are equivalent: (1) there are maps
$\ell:A\to\mathrm{Option}(\mathrm{Set}\,B)$ and $\rho:B\to\mathrm{Option}(\mathrm{Set}\,B)$
with $R(i,j)\iff\ell(i)=\rho(j)$ for all $i,j$; (2) for all $i,k\in A$ and $j,l\in B$ with
$R(i,j)$, $R(i,l)$ and $R(k,j)$, there are natural numbers $a,b,c,d$ with $a+b=5$, $c+d=3$,
$a+c=5$, $b+d=3$, such that $R(k,l)$ holds if $d>0$, and at least one of $a,b,c,d$ is at
least $4$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random bits. The
hereditary paired-prefix obstruction is local. Proved here. -/
theorem supportTest {A B : Type*} (R : A → B → Prop) :
    (∃ (left : A → Option (Set B)) (right : B → Option (Set B)),∀ i j,R i j ↔ left i=right j) ↔
    ∀ i k j l,R i j → R i l → R k j → ∃ a b c d : ℕ,
      a+b=5 ∧ c+d=3 ∧ a+c=5 ∧ b+d=3 ∧ (0<d → R k l) ∧ (4≤a ∨ 4≤b ∨ 4≤c ∨ 4≤d) := by
  classical
  constructor
  · rintro ⟨L,V,rule⟩ i k j l u v w
    have h:= (rule k j).mp w; have s:=(rule i j).mp u; have t:=(rule i l).mp v
    exact ⟨4,1,1,2,rfl,rfl,rfl,rfl,fun _ => (rule k l).mpr ((h.trans s.symm).trans t),Or.inl le_rfl⟩
  · intro test
    have rect i k j l (p : R i j) (q : R i l) (r : R k j) : R k l := by
      obtain ⟨a,b,c,d,ab,cd,ac,bd,allow,early⟩:=test i k j l p q r; exact allow (by omega)
    let N:=fun i : A => {j : B | R i j}
    let V:=fun j : B => if h:∃ i,R i j then some (N h.choose) else none
    refine ⟨fun i => some (N i),V,?_⟩; intro i j
    by_cases h:∃ k,R k j
    · have k:=h.choose_spec; simp only [V,dite_eq_left h,Option.some.injEq]; constructor
      · intro hit; ext l; exact ⟨fun v => rect i _ j l hit v k,fun v => rect _ i j l k v hit⟩
      · intro eq; change j∈N i; rw [eq]; exact k
    · simp [V,h,show ¬R i j from fun m => h ⟨i,m⟩]


/-- **Surviving pair labels at an earlier clock cannot exceed either terminal marginal floor.**
In a component with finite row and column alphabets, fix pair counts on integer clocks.
Every resolved pair survives in both children of each prefix. Compare any clock with a
terminal clock a specified number of bits later, whose row and column sums are prescribed.
The total resolved at the earlier clock is at most the smaller sum of the corresponding
marginal counts rounded down after division by the number of bit continuations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies fair binary choices.
The terminal marginal bound is local. Proved here. -/
theorem upper (P : ℕ → I → J → ℕ) (grow : ∀ t i j, 2 * P t i j ≤ P (t + 1) i j)
    (t s : ℕ) (a : I → ℕ) (b : J → ℕ) (left : ∀ i, (∑ j, P (t + s) i j) = a i)
    (right : ∀ j, (∑ i, P (t + s) i j) = b j) :
    (∑ i, ∑ j, P t i j) ≤ min (∑ i, a i / 2^s) (∑ j, b j / 2^s) := by
  have more (d : ℕ) (i : I) (j : J) : 2^d * P t i j ≤ P (t+d) i j := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,mul_comm (2^d),mul_assoc]; exact (Nat.mul_le_mul_left 2 ih).trans (grow ..)
  have pos : 0 < 2^s := by positivity
  apply le_min
  · apply sum_le_sum; intro i _; apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm,mul_sum,←left]; exact sum_le_sum (fun j _ => more s i j)
  · rw [sum_comm]; apply sum_le_sum; intro j _; apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm,mul_sum,←right]; exact sum_le_sum (fun i _ => more s i j)

end PairedPrefixes
