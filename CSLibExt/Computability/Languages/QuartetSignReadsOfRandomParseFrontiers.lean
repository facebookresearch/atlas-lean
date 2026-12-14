/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Which independent fork biases can be seen in four-leaf permutation signs? -/

@[expose] public section
namespace QuartetFrontiers
open Finset
private abbrev Adr := List Bool

/-- **An ordered binary shape fixes each fork and leaf by its address from the root.**
Left and right child positions remain distinct, including when the two child shapes agree.
Leaf names are their positions in the given reference ordering. At runtime independent coins
may reverse the order of the two child frontiers at each fork.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The address convention is local. Defined here. -/
inductive Shape where | leaf | fork (left right : Shape)
open Shape

/-- **The fork directory lists the internal addresses, not the leaf positions.**
A nonterminal supplies the empty address at its own root. A left or right descent prefixes
its direction to a child address. The given hierarchy is fixed across all sampled frontiers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered trees. The directory of reversal sites is local. Defined here. -/
def sites : Shape → List (List Bool)
  | leaf => []
  | fork l r => [] :: ((sites l).map (false::·) ++ (sites r).map (true::·))

private def combine (n m : ℕ) (a b : List Adr) := (if n%2=1 ∧ m%2=1 then [[]] else []) ++
  (a.map (false::·) ++ b.map (true::·))

/-- **A physical marked-leaf panel specifies which reversal signs enter its restricted-order sign.**
Each leaf is either marked once or omitted. The first index counts its marked leaves. The
address list records the forks whose reversing swaps an odd number of marked pairs: both
child marked counts must be odd. Thus under independent reversals the expected sign for a
specified marked set is the product of the centered coin biases at its recorded addresses.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies left and right yields. The marked sign experiment is local. Defined here. -/
inductive Panel : Shape → ℕ → List (List Bool) → Prop
  | skipLeaf : Panel leaf 0 []
  | take : Panel leaf 1 []
  | join {l r n m a b} (x : Panel l n a) (y : Panel r m b) : Panel (fork l r) (n+m)
      ((if n%2=1 ∧ m%2=1 then [[]] else []) ++ (a.map (false::·) ++ b.map (true::·)))

/-- **Neighboring gates are separated by exactly one tree edge.**
Two internal addresses are neighbors when one is the other's left or right child. Addresses
in different branches, or on one branch with an intervening gate, are not neighbors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies child edges. The quartet exclusion relation is local. Defined here. -/
def near (x y : List Bool) := (∃ b, x++[b]=y) ∨ ∃ b, y++[b]=x

private theorem symm {x y} : near x y ↔ near y x := or_comm
private theorem pref (b : Bool) (x y : Adr) : near (b::x) (b::y) ↔ near x y := by simp [near]
private theorem forked (x y : Adr) : ¬near (false::x) (true::y) := by simp [near]
private theorem root (x : Adr) : near [] x ↔ x.length=1 := by
  cases x with | nil => simp [near] | cons b x => cases x <;> simp [near]
private theorem base (T : Shape) : Panel T 0 [] ∧ Panel T 1 [] := by
  induction T with
  | leaf => exact ⟨.skipLeaf,.take⟩
  | fork l r a b => exact ⟨Panel.join a.1 b.1,Panel.join a.2 b.1⟩
private theorem two (T : Shape) (x : Adr) (h : x ∈ sites T) : Panel T 2 [x] := by
  induction T generalizing x with
  | leaf => simp [sites] at h
  | fork l r a b =>
    rcases x with _|⟨bit,x⟩
    · exact Panel.join (base l).2 (base r).2
    · cases bit
      · exact Panel.join (a x (by simpa [sites] using h)) (base r).1
      · exact Panel.join (base l).1 (b x (by simpa [sites] using h))
private theorem three {T : Shape} {x : Adr} (h : x ∈ sites T) (ne : x ≠ []) : Panel T 3 [x] := by
  cases T with
  | leaf => simp [sites] at h
  | fork l r =>
    cases x with
    | nil => contradiction
    | cons bit x => cases bit
                    · exact Panel.join (two l x (by simpa [sites] using h)) (base r).2
                    · exact Panel.join (base l).2 (two r x (by simpa [sites] using h))
private theorem make (T : Shape) (i j : Adr) (a : i ∈ sites T) (b : j ∈ sites T) (ne : i ≠ j)
    (far : ¬near i j) :
    Panel T 4 [i,j] ∨ Panel T 4 [j,i] := by
  induction T generalizing i j with
  | leaf => simp [sites] at a
  | fork l r il ir =>
    have rootPair (u : Adr) (hu : u∈sites (fork l r)) (nz : u≠[]) (f : ¬near [] u) : Panel
        (fork l r) 4 [[],u] := by
      cases u with
      | nil => contradiction
      | cons bit u =>
        have d : u≠[] := by rintro rfl; exact f ((root _).mpr rfl)
        cases bit
        · exact Panel.join (three (T:=l) (by simpa [sites] using hu) d) (base r).2
        · exact Panel.join (base l).2 (three (T:=r) (by simpa [sites] using hu) d)
    rcases i with _|⟨bi,i⟩
    · exact Or.inl (rootPair _ b (Ne.symm ne) far)
    rcases j with _|⟨bj,j⟩
    · exact Or.inr (rootPair _ a ne (fun e => far (symm.mp e)))
    cases bi <;> cases bj
    · rcases il i j (by
        simpa [sites] using a) (by
          simpa [sites] using b) (by grind) (by simpa [pref] using far) with e|e
      · exact Or.inl (Panel.join e (base r).1)
      · exact Or.inr (Panel.join e (base r).1)
    · exact Or.inl (Panel.join (two l i (by
        simpa [sites] using a)) (two r j (by simpa [sites] using b)))
    · exact Or.inr (Panel.join (two l j (by
        simpa [sites] using b)) (two r i (by simpa [sites] using a)))
    · rcases ir i j (by
        simpa [sites] using a) (by
          simpa [sites] using b) (by grind) (by simpa [pref] using far) with e|e
      · exact Or.inl (Panel.join (base l).1 e)
      · exact Or.inr (Panel.join (base l).1 e)

private theorem sound {t k A} (p : Panel t k A) : A.length=k/2 ∧
    ([]∈A → k%2=0) ∧ ∀ x∈A,∀ y∈A,¬near x y := by
  induction p with
  | skipLeaf => simp
  | take => simp
  | @join l r n m a b p q ih jh =>
    obtain ⟨la,even,apart⟩:=ih; obtain ⟨lb,even',apart'⟩:=jh
    have decode z : z∈combine n m a b ↔
        (z=[] ∧ n%2=1 ∧ m%2=1) ∨ (∃ i∈a,z=false::i) ∨ ∃ i∈b,z=true::i := by
      unfold combine; split_ifs <;> simp [eq_comm] <;> grind
    change (combine n m a b).length=_ ∧ _ ∧ _
    refine ⟨by unfold combine; split_ifs <;> simp [la,lb] <;> omega,?_,?_⟩
    · intro hit; rcases (decode []).mp hit with h|⟨_,_,eq⟩|⟨_,_,eq⟩ <;> first | cases eq | omega
    · have lower {P : List Adr} {k : ℕ} {b : Bool} {i : Adr}
          (ev : [] ∈ P → k % 2 = 0) (odd : k % 2 = 1) (hit : i ∈ P) : ¬near [] (b::i) := by
        intro edge; have e := (root _).mp edge; simp only [List.length_cons] at e
        have empty : i = [] := List.length_eq_zero_iff.mp (by omega)
        subst i; have zero := ev hit; omega
      intro x hx y hy
      rcases (decode x).mp hx with ⟨rfl,h⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩ <;>
        rcases (decode y).mp hy with ⟨rfl,g⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · simp [near]
      · exact lower even h.1 hj
      · exact lower even' h.2 hj
      · exact fun e => lower even g.1 hi (symm.mp e)
      · exact fun e => apart i hi j hj ((pref _ _ _).mp e)
      · exact forked i j
      · exact fun e => lower even' g.2 hi (symm.mp e)
      · exact fun e => forked j i (symm.mp e)
      · exact fun e => apart' i hi j hj ((pref _ _ _).mp e)

/-- **A four-leaf panel exposes two distinct nonneighboring forks, and every such pair occurs.**
In a fixed full binary parse choose two different internal sites. Some four marked leaves
have exactly those two sites in their sign response if and only if the sites are not parent
and child. Every four-leaf sign report has two active fork positions; a nearer ancestor
cannot simply substitute for an intervening child. The panel uses four different leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary frontiers. The realizable quartet product menu is local. Proved here. -/
theorem display (t : Shape) (i j : List Bool) (hi : i ∈ sites t) (hj : j ∈ sites t) (diff : i ≠ j) :
    (Panel t 4 [i,j] ∨ Panel t 4 [j,i]) ↔ ¬near i j := by
  constructor
  · rintro (p|p) <;> exact (sound p).2.2 i (by simp) j (by simp)
  · exact make t i j hi hj diff


private def hood (x : Adr) : Finset Adr := {x.dropLast,x++[false],x++[true]}
private theorem contains {x y} (h : near x y) : y∈hood x := by
  rcases h with ⟨b,rfl⟩|⟨b,rfl⟩
  · cases b <;> simp [hood]
  · simp [hood]
private theorem identical {u v : Adr} (h : hood u = hood v) : u = v := by
  have get (b : Bool) : u++[b]∈hood v := by rw [←h]; cases b <;> simp [hood]
  have a:=get false; have b:=get true
  simp only [hood,mem_insert,mem_singleton] at a b
  have parent (x y : Bool) (e : u++[x]=v++[y]) : u=v := by simpa using congrArg List.dropLast e
  have diff : u++[false]≠u++[true] := by simp
  grind
private theorem boundH (x : Adr) : (hood x).card≤3 := by
  have x1:=card_insert_le x.dropLast {x++[false],x++[true]}
  have x2:=card_insert_le (x++[false]) {x++[true]}; simp only [card_singleton] at x2
  dsimp [hood]; omega
private theorem parity {x y} (e : near x y) : x.length%2≠y.length%2 := by
  rcases e with ⟨b,rfl⟩|⟨b,rfl⟩ <;> simp only [List.length_append,List.length_singleton] <;> omega

/-- **Five active gates suffice to recover every centered bias up to one common sign.**
Fix a finite full binary hierarchy. Compare two independent-fork models using the expected
permutation signs of exactly the same four leaves in each experiment. The first model has
at least five gates of nonzero centered bias; no support is supplied for the rival. Equality
of all readings forces equality on every internal site, or simultaneous negation on every
site. In particular all zero locations are identified. The computation applies to rational
centered biases and does not require a lower bound on their nonzero magnitudes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered forks. The four-leaf identification threshold is local. Proved here. -/
theorem recover (t : Shape) (f g : List Bool → ℚ)
    (five : 5 ≤ ((sites t).toFinset.filter (fun x => f x ≠ 0)).card)
    (same : ∀ A, Panel t 4 A → (A.map f).prod = (A.map g).prod) :
    (∀ x∈sites t,g x=f x) ∨ (∀ x∈sites t,g x= -(f x)) := by
  classical
  let S:=(sites t).toFinset.filter (fun x => f x≠0)
  have info {x} (h : x∈S) : x∈sites t ∧ f x≠0 := by simpa [S] using h
  have prod {x y} (hx : x∈sites t) (hy : y∈sites t) (ne : x≠y) (n : ¬near x y) : f x*f y=g x*g y :=
      by
    rcases (display t x y hx hy ne).mpr n with p|p
    · simpa using same _ p
    · simpa [mul_comm] using same _ p
  have big : 5≤S.card := five
  obtain ⟨T,sub,large,one⟩ : ∃ T : Finset Adr,T⊆S ∧ 2<T.card ∧ ∀ x∈T,∀ y∈T,¬near x y := by
    let even:=fun x : Adr => x.length%2=0; have e:=card_filter_add_card_filter_not (s:=S) even
    change (S.filter even).card + (S.filter (fun x => ¬even x)).card=S.card at e
    by_cases choose : 2<(S.filter even).card
    · refine ⟨_,filter_subset ..,choose,?_⟩; intro x hx y hy n
      exact parity n (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
    · refine ⟨S.filter (fun x => ¬even x),filter_subset ..,by omega,?_⟩; intro x hx y hy n
      have a:=(mem_filter.mp hx).2; have b:=(mem_filter.mp hy).2; dsimp only [even] at a b
      exact parity n (by omega)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩:=two_lt_card.mp large
  have A:=info (sub ha); have B:=info (sub hb); have C:=info (sub hc)
  have u:=prod A.1 B.1 ab (one _ ha _ hb); have v:=prod A.1 C.1 ac (one _ ha _ hc)
  have w:=prod B.1 C.1 bc (one _ hb _ hc)
  have anchor : g a=f a ∨ g a= -f a := by
    have e : (g a*g a)*(f b*f c)=(f a*f a)*(f b*f c) := by
      calc
        _=(g a*g b)*(g a*g c) := by rw [w]; ring
        _=_ := by rw [←u,←v]; ring
    exact mul_self_eq_mul_self_iff.mp (mul_right_cancel₀ (mul_ne_zero B.2 C.2) e)
  let K : Finset Adr:={a,b,c}
  have size : K.card=3 := by simp [K,ab,ac,bc]
  have allN {x : Adr} (h : ∀ y∈K,near x y) : hood x=K := by
    symm; apply eq_of_subset_of_card_le (fun y m => contains (h y m)); rw [size]; exact boundH x
  have propagate (r : Adr → ℚ) (atA : r a=f a)
      (pair : ∀ x∈sites t,∀ y∈sites t,x≠y → ¬near x y → f x*f y=r x*r y) : ∀ x∈sites t,r x=f x := by
    have pass {x y} (hx : x∈sites t) (hy : y∈sites t) (ny : f y≠0) (id : r y=f y)
        (n : ¬near x y) : r x=f x := by
      by_cases e:x=y; · simpa [e] using id
      have m:=pair x hx y hy e n; rw [id] at m; exact (mul_right_cancel₀ ny m).symm
    have init {y} (m : y∈K) : y∈sites t ∧ f y≠0 ∧ r y=f y := by
      rcases (show y=a ∨ y=b ∨ y=c by simpa [K] using m) with rfl|rfl|rfl
      · exact ⟨A.1,A.2,atA⟩
      · exact ⟨B.1,B.2,pass B.1 A.1 A.2 atA (one _ hb _ ha)⟩
      · exact ⟨C.1,C.2,pass C.1 A.1 A.2 atA (one _ hc _ ha)⟩
    have close {x} (hx : x∈sites t) (no : hood x≠K) : r x=f x := by
      by_contra neq; apply no; apply allN; intro y mem; by_contra far
      obtain ⟨hy,ny,hit⟩:=init mem; exact neq (pass hx hy ny hit far)
    intro x hx; by_cases e:hood x=K; swap; · exact close hx e
    have n : (insert x K).card<S.card := by have h:=card_insert_le x K; omega
    obtain ⟨y,hy,out⟩:=exists_mem_notMem_of_card_lt_card n
    obtain ⟨h,ny⟩:=info hy; have ne : y≠x := fun q => out (q ▸ mem_insert_self ..)
    have known:=close h (fun t => ne (identical (t.trans e.symm)))
    exact pass hx h ny known (fun edge => out (mem_insert_of_mem ((e ▸ contains edge) : y∈K)))
  rcases anchor with pos|neg
  · left; exact propagate g pos (fun _ x _ y ne n => prod x y ne n)
  · right; have z:=propagate (fun i => -g i) (by simp [neg])
      (fun _ x _ y ne n => by simpa using prod x y ne n)
    intro x h; have e:=z x h; linarith


private def book : Shape → List (ℕ × List Adr)
  | leaf => [(0,[]),(1,[])]
  | fork l r => (book l).flatMap (fun p => (book r).map
      (fun q => (p.1+q.1,combine p.1 q.1 p.2 q.2)))
private theorem recorded {t n A} (p : Panel t n A) : (n,A)∈book t := by
  induction p with
  | skipLeaf => decide
  | take => decide
  | join _ _ il ir => exact List.mem_flatMap.mpr ⟨_,il,List.mem_map.mpr ⟨_,ir,rfl⟩⟩

/-- **Four nonzero biases can vary continuously with every actual quartet reading fixed.**
In a five-leaf ordered comb its four nonterminal sites all have reference centered bias one
half. For any rational parameter strictly between one half and one there are four strictly
interior positive replacement biases, not a common negation or the original assignment.
The root has the prescribed parameter. All four-leaf readings agree with the reference, so
neither fair coins nor undetected zero locations are needed for the failure at four gates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary frontiers. The four-active ambiguity is local. Proved here. -/
theorem fourAmbiguity (v : ℚ) (lo : 1 / 2 < v) (hi : v < 1) :
    let t:=fork leaf (fork leaf (fork leaf (fork leaf leaf)))
    ∃ g : List Bool → ℚ, g []=v ∧ (∀ i∈sites t,0<g i ∧ g i<1) ∧
      ∀ A,Panel t 4 A → (A.map g).prod=(A.map (fun _ => (1/2:ℚ))).prod := by
  intro t; let g:=fun i : Adr => if i.length<2 then v else 1/(4*v)
  have vpos : 0<v := by linarith
  refine ⟨g,by simp [g],?_,?_⟩
  · intro i _; dsimp only [g]; split_ifs
    · exact ⟨vpos,hi⟩
    · exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  · intro A h; have m:=recorded h
    have cases' : ∀ a∈book t, a.1=4 →
        a.2∈[([[],[true,true]] : List Adr),[[],[true,true,true]],[[true],[true,true,true]]] := by
      change ∀ a∈book (fork leaf (fork leaf (fork leaf (fork leaf leaf)))),_; decide +kernel
    have e:=cases' _ m rfl; simp only [List.mem_cons,List.mem_nil_iff,or_false] at e
    rcases e with e|e|e <;> change A=_ at e <;> subst A <;> norm_num [g] <;> field_simp

end QuartetFrontiers
