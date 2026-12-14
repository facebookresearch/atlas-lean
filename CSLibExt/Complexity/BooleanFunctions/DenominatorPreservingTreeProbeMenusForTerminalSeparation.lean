/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact-stock separation of terminal signatures by subtree queries -/

@[expose] public section
namespace ProbeSeparation
open Finset

/-- **A tree vertex records the edge probes on its path from the root.**
For a finite roster of cut probes, specify the upstream vertex of each edge by the queries
answered true there. The root answers false everywhere. An edge can be entered at its
specified upstream vertex only if it was not already on the path. The downstream vertex
adds exactly that query. A terminal may occupy any reachable vertex.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit queries. The
named query tree is local. Defined here. -/
inductive Vertex {E : Type*} [DecidableEq E] (up : E → Finset E) : Finset E → Prop
  | root : Vertex up ∅
  | cross (e : E) (prev : Vertex up (up e)) (fresh : e ∉ up e) : Vertex up (insert e (up e))

/-- **Two terminal readouts disagree exactly on their separating edge cuts.**
For any two finite sets of positive query answers take the probes belonging to exactly one
set. A multiplicity on a separating edge counts that many different answer positions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean responses.
The cut disagreement set is local. Defined here. -/
def gap {E : Type*} [DecidableEq E] (a b : Finset E) := (a \ b) ∪ (b \ a)
private theorem memGap {E : Type*} [DecidableEq E] {u : E} {a b : Finset E} :
    u ∈ gap a b ↔ ¬(u ∈ a ↔ u ∈ b) := by simp only [gap,mem_union,mem_sdiff]; tauto
private theorem anc {E : Type*} [DecidableEq E] {p : E → Finset E} {s : Finset E}
    (road : Vertex p s) {u : E} (h : u ∈ s) : insert u (p u) ⊆ s := by
  induction road with
  | root => simp at h
  | cross e _ _ ih =>
    obtain rfl|old := mem_insert.mp h
    · exact Subset.rfl
    · exact (ih old).trans (subset_insert ..)
private theorem down {E : Type*} [DecidableEq E] {p : E → Finset E} {s t : Finset E}
    (hs : Vertex p s) (ht : Vertex p t) (sub : s ⊆ t) (ne : s ≠ t) :
    ∃ u ∈ t, p u = s ∧ u ∉ s := by
  induction ht with
  | root => exact False.elim (ne (subset_empty.mp sub))
  | cross e _ fresh ih =>
    have no : e ∉ s := fun h => ne (Subset.antisymm sub (anc hs h))
    have old : s ⊆ p e := fun x h => (mem_insert.mp (sub h)).resolve_left (fun eq => no (eq ▸ h))
    by_cases eq : s=p e
    · exact ⟨e,mem_insert_self ..,eq.symm,no⟩
    · obtain ⟨u,hu,pu,abs⟩ := ih old eq; exact ⟨u,mem_insert_of_mem hu,pu,abs⟩
private theorem step {E : Type*} [DecidableEq E] {p : E → Finset E} {s t : Finset E}
    (hs : Vertex p s) (ht : Vertex p t) (ne : s ≠ t) :
    ∃ u ∈ gap s t, ∃ q, Vertex p q ∧ u ∉ p u ∧
      ((s=p u ∧ q=insert u (p u)) ∨ (q=p u ∧ s=insert u (p u))) := by
  by_cases sub : s ⊆ t
  · obtain ⟨u,hu,eq,fresh⟩ := down hs ht sub ne; subst s
    exact ⟨u,memGap.mpr (fun h => fresh (h.mpr hu)),_,.cross u hs fresh,fresh,Or.inl ⟨rfl,rfl⟩⟩
  · cases hs with
    | root => simp at sub
    | cross e prev fresh =>
      have h : e∉t := fun mem => sub (anc ht mem)
      exact ⟨e,memGap.mpr (fun eq => h (eq.mp (mem_insert_self ..))),_,prev,fresh,Or.inr ⟨rfl,rfl⟩⟩
private def near {E : Type*} [DecidableEq E] (p : E → Finset E) (a : Finset E) (u : E) :=
  ((gap a (p u)).erase u).card
private theorem layers {E : Type*} [DecidableEq E] {p : E → Finset E} {a b : Finset E}
    (aa : Vertex p a) (bb : Vertex p b) (k : ℕ) (lt : k < (gap a b).card) :
    ∃ u ∈ gap a b, near p a u = k := by
  classical
  suffices visit : ∀ (s : Finset E), Vertex p s → Disjoint (gap a s) (gap s b) →
      (gap a s).card ≤ k → k < (gap a s).card+(gap s b).card → ∃ u ∈ gap a b, near p a u = k by
    have init : gap a a = ∅ := by simp [gap]
    exact visit a aa (by simp [init]) (by simp [init])
      (by simpa only [init,card_empty,zero_add] using lt)
  intro s ok clean lo hi
  generalize eq : k-(gap a s).card=d
  induction d using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    have ne : s≠b := by rintro rfl; simp [gap] at hi; omega
    obtain ⟨u,cut,q,oq,fresh,mv⟩ := step ok bb ne
    have no : u∉gap a s := fun m => disjoint_left.mp clean m cut
    have flip : ∀ v, (v∈s ↔ v∈q) ↔ v≠u := by
      intro v; rcases mv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases h:v=u <;> simp_all
    have cutAB : u∈gap a b := by simp only [memGap] at no cut ⊢; tauto
    have qc : gap a q = insert u (gap a s) := by
      ext v; simp only [mem_insert,memGap]; have h:=flip v; have y:=memGap.not.mp no
      by_cases v=u <;> grind
    have qb : gap q b = (gap s b).erase u := by
      ext v; simp only [mem_erase,memGap]; have h:=flip v; have h':=memGap.mp cut
      by_cases v=u <;> grind
    have init : near p a u = (gap a s).card := by
      unfold near; congr 1; ext v; simp only [mem_erase,memGap]
      have h:=memGap.not.mp no; rcases mv with ⟨v₁,v₂⟩|⟨v₁,v₂⟩ <;> rw [v₁] at * <;>
        simp_all only [mem_insert] <;> by_cases v=u <;> grind
    by_cases here : (gap a s).card=k
    · exact ⟨u,cutAB,init.trans here⟩
    · have l : (gap a q).card = (gap a s).card+1 := by rw [qc,card_insert_of_notMem no]
      have r : (gap q b).card+1=(gap s b).card := by rw [qb,card_erase_add_one cut]
      refine ih (k-(gap a q).card) (by omega) q oq ?_ (by omega) (by omega) rfl
      rw [qc,qb]; apply disjoint_left.mpr; intro v m w
      rcases mem_insert.mp m with rfl|m
      · exact (mem_erase.mp w).1 rfl
      · exact disjoint_left.mp clean m (mem_erase.mp w).2
private theorem tri {E : Type*} [DecidableEq E] (p : E → Finset E) (a b : Finset E) (u : E) :
    (gap a b).card ≤ near p a u+near p b u+1 := by
  let X := (gap a (p u)).erase u; let Y := (gap b (p u)).erase u
  have sub : gap a b ⊆ insert u (X∪Y) := by
    intro v m; by_cases h:v=u; · exact mem_insert.mpr (Or.inl h)
    simp only [X,Y,mem_insert,mem_union,mem_erase,memGap] at m ⊢; tauto
  have h:=card_le_card sub; have l:=card_insert_le u (X∪Y); have r:=card_union_le X Y
  change _≤X.card+Y.card+1; omega

private theorem paint {E I : Type*} [DecidableEq E] (p : E → Finset E) (v : I → Finset E)
    (h : ∀ i, Vertex p (v i)) (D r : ℕ) (pos : 0 < D)
    (far : ∀ i j, i ≠ j → 2 * (D * r) ≤ (gap (v i) (v j)).card) :
    ∃ c : E → Fin D, ∀ i j, i≠j → ∀ k, 2*r ≤ ((gap (v i) (v j)).filter (fun e => c e=k)).card := by
  classical
  let close := fun e i => near p (v i) e < D*r
  let c := fun e => if y : ∃ i,close e i then (⟨near p (v y.choose) e % D,Nat.mod_lt _ pos⟩ : Fin D)
    else ⟨0,pos⟩
  have only {e i j} (a : close e i) (b : close e j) : i=j := by
    by_contra ne; have z:=far _ _ ne; have t:=tri p (v i) (v j) e; dsimp only [close] at a b; omega
  have tag {e i} (a : close e i) : (c e).val=near p (v i) e%D := by
    have y : ∃ i,close e i := ⟨i,a⟩; simp only [c,dite_eq_left y,only y.choose_spec a]
  refine ⟨c,?_⟩; intro i j ne k; let S := gap (v i) (v j)
  have turn : gap (v j) (v i)=S := by simp [S,gap,union_comm]
  have select (a b : I) (ab : a≠b) (g : gap (v a) (v b)=S) (t : Fin r) :
      ∃ e∈S, near p (v a) e=t.val*D+k.val ∧ c e=k ∧ close e a := by
    have index : t.val*D+k.val < D*r := by
      have u:=Nat.mul_le_mul_right D t.isLt; rw [Nat.succ_mul,mul_comm r D] at u; omega
    obtain ⟨e,mem,val⟩:=layers (h a) (h b) _ (index.trans_le (by have z:=far _ _ ab; omega))
    have lo : close e a := by change near p (v a) e < D*r; rw [val]; exact index
    refine ⟨e,g ▸ mem,val,Fin.ext ?_,lo⟩
    rw [tag lo,val,mul_comm t.val D,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  let l:=select i j ne rfl; let u:=select j i ne.symm turn
  let F:=fun t : Fin r ⊕ Fin r => Sum.elim (fun n => (l n).choose) (fun n => (u n).choose) t
  have same {a : I} (f : Fin r → E) (val : ∀ t,near p (v a) (f t)=t.val*D+k.val) :
      Function.Injective f := by
    intro x y eq; have z:=congrArg (near p (v a)) eq; rw [val,val] at z; apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right pos (by omega)
  have inj : Function.Injective F := by
    intro x y eq; cases x with
    | inl x => cases y with
      | inl y => exact congrArg Sum.inl (same _ (fun t => (l t).choose_spec.2.1) eq)
      | inr y =>
        change (l x).choose = (u y).choose at eq
        exact False.elim (ne (only (eq ▸ (l x).choose_spec.2.2.2) (u y).choose_spec.2.2.2))
    | inr x => cases y with
      | inl y =>
        change (u x).choose = (l y).choose at eq
        exact False.elim (ne (only (l y).choose_spec.2.2.2 (eq ▸ (u x).choose_spec.2.2.2)))
      | inr y => exact congrArg Sum.inr (same _ (fun t => (u t).choose_spec.2.1) eq)
  have fits (x : Fin r ⊕ Fin r) : F x∈S.filter (fun e => c e=k) := by
    cases x with
    | inl x => exact mem_filter.mpr ⟨(l x).choose_spec.1,(l x).choose_spec.2.2.1⟩
    | inr x => exact mem_filter.mpr ⟨(u x).choose_spec.1,(u x).choose_spec.2.2.1⟩
  have b:=Fintype.card_le_of_injective (fun x => (⟨F x,fits x⟩ : ↥(S.filter (fun e => c e=k))))
    (fun _ _ eq => inj (congrArg Subtype.val eq)); simpa only [Fintype.card_sum,Fintype.card_fin,
      Fintype.card_coe,two_mul] using b


private def copies {E : Type*} (x : E → ℕ) (s : Finset E) : Finset (Σ e, Fin (x e)) :=
  s.sigma (fun _ => univ)
private def before {E : Type*} (x : E → ℕ) (e : E) (n : ℕ) :
    Finset (Σ e, Fin (x e)) := ((univ : Finset (Fin (x e))).filter (fun i => i.val<n)).map
      ⟨Sigma.mk e,fun _ _ h => Fin.ext (congrArg (fun v : Σ e,Fin (x e) => v.2.val) h)⟩
private def upstream {E : Type*} [DecidableEq E] (x : E → ℕ) (p : E → Finset E)
    (u : Σ e, Fin (x e)) := copies x (p u.1) ∪ before x u.1 u.2
private theorem grow {E : Type*} [DecidableEq E] (x : E → ℕ) {p : E → Finset E} {s : Finset E}
    (h : Vertex p s) : Vertex (upstream x p) (copies x s) := by
  classical
  induction h with
  | root =>
    have no : copies x ∅ = ∅ := by ext ⟨i,k⟩; simp [copies]
    rw [no]; exact .root
  | cross e prev fresh ih =>
    let B := copies x (p e)
    have build (n : ℕ) (le : n≤x e) : Vertex (upstream x p) (B ∪ before x e n) := by
      induction n with
      | zero => simpa [B,before] using ih
      | succ n iH =>
        let j : Fin (x e) := ⟨n,by omega⟩
        let a : Σ e, Fin (x e) := ⟨e,j⟩
        have next : before x e (n+1)=insert a (before x e n) := by
          unfold before; rw [show univ.filter (fun i : Fin (x e) => i.val<n+1) =
            insert j (univ.filter (fun i => i.val<n)) by
              ext i; simp only [mem_filter,mem_univ,true_and,mem_insert];
              rw [Fin.ext_iff]; dsimp [j]; omega]
          rw [map_insert]; rfl
        have aout : a∉upstream x p a := by
          intro m; rcases mem_union.mp m with l|r
          · exact fresh (mem_sigma.mp l).1
          · obtain ⟨v,hv,eq⟩:=mem_map.mp r
            have t:=(mem_filter.mp hv).2; have u:=congrArg (fun q : Σ i,Fin (x i) => q.2.val) eq
            change v.val=n at u; change v.val<n at t; omega
        rw [next,union_insert]; exact .cross a (iH (by omega)) aout
    have eq : copies x (insert e (p e))=B∪before x e (x e) := by
      ext ⟨v,i⟩; by_cases hv:v=e
      · subst v; constructor
        · intro _; apply mem_union_right
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,i.isLt⟩,rfl⟩
        · intro _; exact mem_sigma.mpr ⟨mem_insert_self ..,mem_univ _⟩
      · have no : (⟨v,i⟩ : Σ a,Fin (x a)) ∉ before x e (x e) := by
          intro m; obtain ⟨t,_,eq⟩ := mem_map.mp m; exact hv (congrArg Sigma.fst eq).symm
        simp [copies,B,hv,no]
    rw [eq]; exact build _ le_rfl
private theorem copyGap {E : Type*} [DecidableEq E] (x : E → ℕ) (s t : Finset E) :
    gap (copies x s) (copies x t)=copies x (gap s t) := by ext ⟨v,i⟩; simp [copies,memGap]

/-- **Every even terminal-separation requirement splits on the original denominator.**
Take finitely many named subtree probes and any roster of terminal vertices in their tree.
A stock specifies the integer number of available copies of each probe, including zero.
If every distinct pair of terminals has aggregate answer distance at least the positive
bank size times an even target, all stocks can be partitioned among that many integer menus.
Every menu separates every distinct pair by at least the target; its distance counts repeated
answers, not just distinct probes. There is no charge or extra probe for a branch point.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies query bits. The
parity-sensitive stock decomposition is local. Proved here. -/
theorem divide {E I : Type*} [DecidableEq E] (p : E → Finset E) (v : I → Finset E)
    (tree : ∀ i, Vertex p (v i)) (x : E → ℕ) (D r : ℕ) (pos : 0 < D)
    (far : ∀ i j, i ≠ j → D * (2 * r) ≤ ∑ e ∈ gap (v i) (v j), x e) :
    ∃ y : Fin D → E → ℕ, (∀ e, (∑ k, y k e) = x e) ∧
      ∀ i j, i ≠ j → ∀ k, 2*r ≤ ∑ e ∈ gap (v i) (v j),y k e := by
  classical
  obtain ⟨c,cover⟩ := paint (upstream x p) (fun i => copies x (v i)) (fun i => grow x (tree i))
    D r pos (fun i j ne => by
      rw [copyGap]; simpa only [copies,card_sigma,card_univ,Fintype.card_fin,mul_left_comm]
        using far i j ne)
  let y := fun (k : Fin D) (e : E) => (univ.filter (fun t : Fin (x e) => c ⟨e,t⟩=k)).card
  refine ⟨y,?_,?_⟩
  · intro e; have h:=sum_fiberwise (s:=univ) (fun t : Fin (x e) => c ⟨e,t⟩) (fun _ => (1:ℕ))
    simpa [y] using h
  · intro i j ne k; have h:=cover i j ne k; rw [copyGap] at h
    let A:=gap (v i) (v j)
    have eq : (copies x A).filter (fun u => c u=k)=A.sigma
        (fun e => univ.filter (fun t : Fin (x e) => c ⟨e,t⟩=k)) := by ext ⟨e,t⟩; simp [copies]
    change 2*r ≤ ((copies x A).filter (fun u => c u=k)).card at h
    rw [eq,card_sigma] at h; exact h

/-- **At any integer probe prices one separated menu costs no more than the bulk average.**
In a finite named query tree fix a finite stock on each cut, a positive denominator and
nonnegative integer prices. Suppose the scaled distances between all distinct terminals
meet that denominator times an even separation. One integer menu costing at most the
fractional price attains the full separation for all terminal pairs at once.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean probes. The
price guarantee is local. Proved here. -/
theorem price {E I : Type*} [Fintype E] [DecidableEq E] (p : E → Finset E) (v : I → Finset E)
    (tree : ∀ i, Vertex p (v i)) (x cost : E → ℕ) (D r : ℕ) (pos : 0 < D)
    (far : ∀ i j, i ≠ j → D * (2 * r) ≤ ∑ e ∈ gap (v i) (v j), x e) :
    ∃ y : E → ℕ, (∀ i j, i ≠ j → 2*r ≤ ∑ e ∈ gap (v i) (v j),y e) ∧
      D*(∑ e, cost e*y e) ≤ ∑ e,cost e*x e := by
  obtain ⟨y,stock,bound⟩:=divide p v tree x D r pos far
  let pay := fun k => ∑ e, cost e*y k e
  have s : (∑ k, pay k)=∑ e,cost e*x e := by
    dsimp only [pay]; rw [sum_comm]; simp_rw [←mul_sum,stock]
  have le : (∑ k, D*pay k) ≤ ∑ _k : Fin D,(∑ e,cost e*x e) := by rw [←mul_sum,s]; simp
  obtain ⟨k,_,ok⟩:=exists_le_of_sum_le (show (univ : Finset (Fin D)).Nonempty from
    ⟨⟨0,pos⟩,mem_univ _⟩) le
  exact ⟨y k,fun i j ne => bound i j ne k,ok⟩

end ProbeSeparation
