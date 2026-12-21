/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SplitThirty
open Module
public abbrev V := Fin 6 → ZMod 2
public abbrev B := BitVec 6
private local instance words : Fintype B := Fintype.ofEquiv (Fin 64) ⟨@BitVec.ofFin 6,
    BitVec.toFin,@BitVec.toFin_ofFin 6,@BitVec.ofFin_toFin 6⟩
/-- The split quadratic form over 𝔽₂. -/
public def Q (v : V) := v 0*v 3+v 1*v 4+v 2*v 5
private def vec (b : B) : V := fun i => if b.getLsbD i.val then 1 else 0
private def word (v : V) : B := BitVec.ofNat 6 ((v 0).val + 2*(v 1).val+4*(v 2).val+8*(v
    3).val+16*(v 4).val+32*(v 5).val)
private lemma vw : ∀ x,vec (word x)=x := by decide +kernel
private lemma wv : ∀ x,word (vec x)=x := by decide +kernel
private lemma add (x y : B) : vec (x^^^y)=vec x+vec y := by
  funext i; simp only [Pi.add_apply,vec]; rw [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> decide +kernel
public def points : Finset B := Finset.univ.filter fun v => Q (vec v)=0
private def masks : Array (BitVec 64) := #[
    255, 64424509455, 3342387,
    54887620458578115, 844437815230467, 54043247071199235,
    21845, 181419418583205, 5519032976645,
    175964810137605, 2566914201, 7566047373982433385,
    648518385147052041, 6917529055826804745, 286331153,
    2283947025, 2377936887137501217, 5188291906266857505,
    4702039485951525185, 2918895508489507905, 36452111159918721,
    18616931284156545, 72340172838076673, 4629704832432734465,
    577028104732673025, 2341872925073736705, 2306441152397643777,
    612630321188311041, 4612108241630019585, 90107211415568385]
private def has (i : Fin 30) (b : B) := (masks[i.val]!).getLsbD b.toNat
private def pts (i : Fin 30) : Finset B := Finset.univ.filter fun v => has i v
private lemma members (i : Fin 30) : (pts i).card=8 ∧ (∀ x∈pts i,x∈points) ∧ 0∈pts i ∧
    ∀ x∈pts i,∀ y∈pts i,x^^^y∈pts i := by
  revert i; decide +kernel
/-- The thirty subspaces with their actual vector addition and scalar multiplication. -/
public def space (i : Fin 30) : Submodule (ZMod 2) V where
  carrier := {v | word v∈pts i}
  zero_mem' := (members i).2.2.1
  add_mem' := by
    intro x y hx hy; change word (x+y)∈pts i
    have eq : vec (word x^^^word y)=x+y := by rw [add,vw,vw]
    rw [←eq,wv]; exact (members i).2.2.2 _ hx _ hy
  smul_mem' := by
    intro a x hx; rcases (by decide +kernel : ∀ a : ZMod 2,a=0 ∨ a=1) a with rfl|rfl
    · rw [zero_smul]; exact (members i).2.2.1
    · rwa [one_smul]
private lemma allSing (i : Fin 30) (x : V) (h : x ∈ space i) : Q x = 0 := by
  have e := (Finset.mem_filter.mp ((members i).2.1 _ h)).2; rwa [vw] at e
private def ptsOf (S : Submodule (ZMod 2) V) [DecidablePred (fun b : B => vec b∈S)] :=
    Finset.univ.filter fun b : B => vec b∈S
private lemma cardOf (S : Submodule (ZMod 2) V) [DecidablePred (fun b : B => vec b∈S)] :
    (ptsOf S).card=2^finrank (ZMod 2) S := by
  classical
  let e : (ptsOf S) ≃ S :=
    { toFun := fun v => ⟨vec v,(Finset.mem_filter.mp v.2).2⟩
      invFun := fun v => ⟨word v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [vw]; exact v.2⟩⟩
      left_inv := fun v => Subtype.ext (wv _)
      right_inv := fun v => Subtype.ext (vw _) }
  have h := Nat.card_congr e
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=S),Nat.card_zmod] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h
private def sums (a b c : B) : Finset B := {0,a,b,c,a^^^b,a^^^c,b^^^c,a^^^b^^^c}
private def usable (a b c : B) : Bool := decide (a≠0 ∧ b≠0 ∧ b≠a ∧ c≠0 ∧ c≠a ∧ c≠b ∧
    c≠a^^^b) && decide (a^^^b∈points ∧ a^^^c∈points ∧ b^^^c∈points)
private lemma lookup : ∀ a∈points,∀ b∈points,∀ c∈points,usable a b c=true →
    (sums a b c).card=8 ∧ ∃ i : Fin 30,has i a=true ∧ has i b=true ∧ has i c=true := by
  decide +kernel
private lemma exhaustive (S : Submodule (ZMod 2) V) (hs : finrank (ZMod 2) S = 3)
    (hq : ∀ v ∈ S, Q v = 0) : ∃ i, S = space i := by
  classical
  let W := ptsOf S
  have sz : W.card=8 := by rw [show W=ptsOf S from rfl,cardOf,hs]; decide
  have z0 : vec (0:B)=0 := by decide +kernel
  have z : (0:B)∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,z0.symm ▸ S.zero_mem⟩
  have ad {a b : B} (ha : a∈W) (hb : b∈W) : a^^^b∈W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [add]; exact S.add_mem (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have si {a : B} (ha : a∈W) : a∈points := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq _
    (Finset.mem_filter.mp ha).2⟩
  obtain ⟨a,ha,az⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={0}) (t:=W) (by rw [sz]; simp)
  obtain ⟨b,hb,bz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={0,a}) (t:=W)
    (by rw [sz]; exact (Finset.card_insert_le ..).trans_lt (by simp))
  obtain ⟨c,hc,cz⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={0,a,b,a^^^b}) (t:=W)
    (by rw [sz]; grw [Finset.card_insert_le,Finset.card_insert_le,Finset.card_insert_le]; simp)
  have good : usable a b c=true := by
    simp only [usable,Bool.and_eq_true,decide_eq_true_eq]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at az bz cz
    exact ⟨by tauto,si (ad ha hb),si (ad ha hc),si (ad hb hc)⟩
  obtain ⟨full,i,ia,ib,ic⟩ := lookup a (si ha) b (si hb) c (si hc) good
  have sub (T : Finset B) (zero : 0 ∈ T) (A : a ∈ T) (B : b ∈ T) (C : c ∈ T)
      (plus : ∀ x ∈ T, ∀ y ∈ T, x ^^^ y ∈ T) : sums a b c ⊆ T := by
    simp only [sums,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨zero,A,B,C,plus _ A _ B,plus _ A _ C,plus _ B _ C,plus _ (plus _ A _ B) _ C⟩
  have e : sums a b c=W := Finset.eq_of_subset_of_card_le (sub W z ha hb hc fun _ h _ j => ad
    h j) ((full).symm ▸ sz.le)
  have f : sums a b c=pts i := by
    apply Finset.eq_of_subset_of_card_le (sub _ (members i).2.2.1 (by simpa [pts] using ia)
      (by simpa [pts] using ib) (by simpa [pts] using ic) (members i).2.2.2)
    rw [(members i).1,full]
  refine ⟨i,?_⟩; ext v; change v∈S ↔ word v∈pts i; rw [←f,e]; simp [W,ptsOf,vw]
private lemma setEq (i : Fin 30) : ∀ b : B,vec b∈space i ↔ b∈pts i := by
  intro b; change word (vec b)∈pts i ↔ b∈pts i; rw [wv]
private lemma dims (i : Fin 30) : finrank (ZMod 2) (space i)=3 := by
  classical
  have e : ptsOf (space i)=pts i := by ext b; simp [ptsOf,setEq]
  apply Nat.pow_right_injective (a:=2) (by decide); change 2^finrank (ZMod 2) (space i)=8
  rw [←cardOf,e]; exact (members i).1
private def distances : Array (Array ℕ) := #[
    #[0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
    #[1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2],
    #[1, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2],
    #[1, 2, 2, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    #[2, 1, 1, 1, 0, 2, 3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 3, 1, 3, 1, 3],
    #[2, 1, 1, 1, 2, 0, 3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 3, 1, 3, 1, 3, 1],
    #[1, 2, 2, 2, 3, 3, 0, 2, 1, 1, 2, 2, 3, 3, 1, 1, 3, 3, 1, 1, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2],
    #[1, 2, 2, 2, 3, 3, 2, 0, 1, 1, 2, 2, 3, 3, 3, 3, 1, 1, 3, 3, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    #[2, 1, 3, 3, 2, 2, 1, 1, 0, 2, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3],
    #[2, 1, 3, 3, 2, 2, 1, 1, 2, 0, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 1, 1, 1],
    #[1, 2, 2, 2, 3, 3, 2, 2, 3, 3, 0, 2, 1, 1, 1, 1, 3, 3, 3, 3, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    #[1, 2, 2, 2, 3, 3, 2, 2, 3, 3, 2, 0, 1, 1, 3, 3, 1, 1, 1, 1, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2],
    #[2, 1, 3, 3, 2, 2, 3, 3, 2, 2, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 3, 3, 1, 3, 1],
    #[2, 1, 3, 3, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 3, 1, 1, 3, 1, 3],
    #[2, 3, 1, 3, 2, 2, 1, 3, 2, 2, 1, 3, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 1, 1, 3, 3, 1, 1, 3, 3],
    #[2, 3, 1, 3, 2, 2, 1, 3, 2, 2, 1, 3, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 3, 3, 1, 1],
    #[2, 3, 1, 3, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 1, 3, 3, 1],
    #[2, 3, 1, 3, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 3, 3, 1, 1, 3],
    #[2, 3, 3, 1, 2, 2, 1, 3, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 1, 1],
    #[2, 3, 3, 1, 2, 2, 1, 3, 2, 2, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 3, 3],
    #[2, 3, 3, 1, 2, 2, 3, 1, 2, 2, 1, 3, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 1, 3],
    #[2, 3, 3, 1, 2, 2, 3, 1, 2, 2, 1, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 3, 1, 3, 3, 1],
    #[3, 2, 2, 2, 1, 3, 2, 2, 1, 3, 2, 2, 1, 3, 1, 3, 1, 3, 1, 3, 1, 3, 0, 2, 2, 2, 2, 2, 2, 2],
    #[3, 2, 2, 2, 3, 1, 2, 2, 1, 3, 2, 2, 3, 1, 1, 3, 3, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 2, 2],
    #[3, 2, 2, 2, 1, 3, 2, 2, 1, 3, 2, 2, 1, 3, 3, 1, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 2],
    #[3, 2, 2, 2, 3, 1, 2, 2, 1, 3, 2, 2, 3, 1, 3, 1, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 2],
    #[3, 2, 2, 2, 1, 3, 2, 2, 3, 1, 2, 2, 3, 1, 1, 3, 1, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 2],
    #[3, 2, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 1, 3, 1, 3, 3, 1, 3, 1, 1, 3, 2, 2, 2, 2, 2, 0, 2, 2],
    #[3, 2, 2, 2, 1, 3, 2, 2, 3, 1, 2, 2, 3, 1, 3, 1, 3, 1, 1, 3, 1, 3, 2, 2, 2, 2, 2, 2, 0, 2],
    #[3, 2, 2, 2, 3, 1, 2, 2, 3, 1, 2, 2, 1, 3, 3, 1, 1, 3, 1, 3, 3, 1, 2, 2, 2, 2, 2, 2, 2, 0]]
public def d (i j : Fin 30) := (distances[i.val]!)[j.val]!
private lemma sizes : ∀ i j : Fin 30,(pts i ∩ pts j).card=2^(3-d i j) ∧ d i j≤3 := by decide +kernel
private lemma intersection (i j : Fin 30) : finrank (ZMod 2) (space i ⊓ space j : Submodule
    (ZMod 2) V)+d i j=3 := by
  classical
  have e : ptsOf (space i ⊓ space j)=(pts i ∩ pts j) := by ext b; simp [ptsOf,setEq]
  have h := cardOf (space i ⊓ space j); rw [e,(sizes i j).1] at h
  have h' := Nat.pow_right_injective (a:=2) (by decide) h; have bd := (sizes i j).2; omega
/-- A walk along intersections of dimension two. -/
public inductive Walk (i : Fin 30) : ℕ → Fin 30 → Prop
  | nil : Walk i 0 i
  | step {n j k} : Walk i n j → d j k=1 → Walk i (n+1) k
public def shell (i : Fin 30) (n : ℕ) := Finset.univ.filter fun j => d i j=n
public def tally (i j : Fin 30) (n : ℕ) := ((shell j 1).filter fun k => d i k=n).card
private lemma combin : (∀ i j : Fin 30,(d i j=0 ↔ i=j) ∧ d i j=d j i ∧ d i j≤3) ∧
    (∀ i j k : Fin 30,d j k=1 → d i k≤d i j+1) ∧
    (∀ i j : Fin 30,i≠j → ∃ k : Fin 30,d i k+1=d i j ∧ d k j=1) := by decide +kernel
private lemma path (i j : Fin 30) : Walk i (d i j) j ∧ ∀ n,Walk i n j → d i j≤n := by
  constructor
  · generalize hd : d i j=n; induction n generalizing j with
    | zero => obtain rfl := (combin.1 i j).1.mp hd; exact .nil
    | succ n ih =>
      have ne : i≠j := by intro e; have := (combin.1 i j).1.mpr e; omega
      obtain ⟨k,hk,e⟩ := combin.2.2 i j ne; exact .step (ih _ (by omega)) e
  · intro n h; induction h with
    | nil => exact ((combin.1 ..).1.mpr rfl).le
    | step h e ih => exact (combin.2.1 _ _ _ e).trans (by omega)
public def counts : Fin 4 → ℕ := ![1,7,14,8]
public def table (n : ℕ) : List ℕ := [[0,7,0,0],[1,0,6,0],[0,3,0,4],[0,0,7,0]][n]!
private lemma shells : (∀ i : Fin 30,∀ j : Fin 4,(shell i j.val).card=counts j) ∧
    (∀ i j : Fin 30,(List.range 4).map (tally i j)=(table (d i j))) := by decide +kernel
/-- Unordered edges, with the smaller vertex first. -/
public def edges : Finset (Fin 30×Fin 30) := Finset.univ.filter fun p => p.1<p.2 ∧ d p.1 p.2=1
/-- The vertices at which the intersection dimension has the specified parity. -/
public def parity (i : Fin 30) (r : ℕ) := Finset.univ.filter fun j => (3-d i j)%2=r
private lemma moments : edges.card=105 ∧ ∀ i : Fin 30,∀ r∈Finset.range 2,
    (parity i r).card=15 ∧ (∑ j ∈ parity i r,2^(3-d i j):ℕ)=36 := by decide +kernel
end SplitThirty
open SplitThirty Module

/-- **The intersection graph of the thirty singular three-spaces over 𝔽₂.**
On V=𝔽₂³⊕𝔽₂³ put q(x,y)=x₁y₁+x₂y₂+x₃y₃. There are 35 nonzero singular vectors and 30
three-dimensional subspaces on which q vanishes. Join two of these spaces when their intersection
is a plane. This graph has 105 edges, and the shortest walk from U to W has length
3−dim(U∩W). The numbers of vertices at distances 0,1,2,3 from any one vertex are 1,7,14,8.
For a vertex at distance i, the counts of neighbors one step closer are 0,1,3,7 and the
counts one step farther are 7,6,4,0. No edge stays at the same distance.

The 30 intersections with a fixed space have aggregate size 72 and mean 12/5. Even and odd
intersection dimensions each occur 15 times and contribute 36 each to the aggregate size.
This is a finite quadratic-space model, not a claim about Selmer ranks of elliptic curves.

Source: Barry Mazur, *Elliptic curves, their companions, and their statistics*,
[pp. 17–19](https://bpb-us-e1.wpmucdn.com/sites.harvard.edu/dist/a/189/files/2023/01/Elliptic-curves-their-companions-and-their-statistics.pdf#page=18).
The maximal-isotropic intersection heuristic motivates the finite model computed here. -/
public theorem the_intersection_graph_of_the_thirty_singular_three_spaces_over_two :
    (points.erase 0).card=35 ∧ (∀ S : Submodule (ZMod 2) V,(finrank (ZMod 2) S=3 ∧ ∀ v∈S,
      Q v=0) ↔ ∃ i,S=space i) ∧
    Function.Injective space ∧ (∀ i j : Fin 30,finrank (ZMod 2) (space i ⊓ space j :
      Submodule (ZMod 2) V)+d i j=3) ∧
    (∀ i j : Fin 30,Walk i (d i j) j ∧ ∀ n,Walk i n j → d i j≤n) ∧
    (∀ i : Fin 30,∀ j : Fin 4,(shell i j.val).card=counts j) ∧
    (∀ i j : Fin 30,(List.range 4).map (tally i j)=(table (d i j))) ∧ edges.card=105 ∧
      (∀ i : Fin 30,∀ r∈Finset.range 2,
      (parity i r).card=15 ∧ (∑ j ∈ parity i r,2^(3-d i j):ℕ)=36) := by
  refine ⟨by decide +kernel,?_,?_,intersection,path,shells.1,shells.2,moments⟩
  · intro S; constructor
    · rintro ⟨h,r⟩; exact exhaustive S h r
    · rintro ⟨i,rfl⟩; exact ⟨dims i,allSing i⟩
  · intro i j h; apply (combin.1 i j).1.mp; have e := intersection i j
    rw [h,inf_idem,dims] at e; omega
end MetaMathlibExt
