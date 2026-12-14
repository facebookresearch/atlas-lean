/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def quiet {A I : Type*} [Fintype A] (mark : A → I → Bool)
    (z : A → ℝ) (S : Finset I) := by
  classical exact ∑ a,if ∀ i∈S,mark a i=false then z a else 0
private noncomputable def posAtoms {A : Type*} [Fintype A] (z : A → ℝ) :=
  Finset.univ.filter (fun a => 0 < z a)
private def part {A I : Type*} (mark : A → I → Bool) (z : A → ℝ) (i : I) (b : Bool) (a : A) :=
  if mark a i=b then z a else 0

private theorem slice_null {A I : Type*} [Fintype A] (M : A → I → Bool) (z : A → ℝ) (d : ℕ)
    (h : ∀ S : Finset I, S.card ≤ d + 1 → quiet M z S = 0) (i : I) (b : Bool) :
    ∀ S : Finset I,S.card≤d → quiet M (part M z i b) S=0 := by
  classical
  intro S sz
  have q : quiet M (part M z i false) S=quiet M z (insert i S) := by
    apply Finset.sum_congr rfl; intro a _; dsimp [part]; simp only [Finset.forall_mem_insert]
    split_ifs <;> simp_all
  have p : quiet M (part M z i false) S=0 :=
    q.trans (h _ ((Finset.card_insert_le ..).trans (by omega)))
  cases b
  · exact p
  · have tot : quiet M (part M z i false) S+quiet M (part M z i true) S=quiet M z S := by
      dsimp [quiet]; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
      dsimp [part]; cases e : M a i <;> simp
    rw [p,zero_add,h S (by omega)] at tot; exact tot

private theorem many_atoms {A I : Type*} [Fintype A] (M : A → I → Bool) (sep : Function.Injective M)
    (d : ℕ) (z : A → ℝ) (nz : ∃ a, z a ≠ 0) (h : ∀ S : Finset I, S.card ≤ d → quiet M z S = 0) :
    2^d≤(posAtoms z).card := by
  classical
  have signsOf (z : A → ℝ) (nz : ∃ a,z a≠0) (total : ∑ a,z a=0) :
      (∃ a,0 < z a) ∧ ∃ b,z b < 0 := by
    obtain ⟨a,ha⟩ := nz
    constructor
    · by_contra! no
      have e := (Finset.sum_eq_zero_iff_of_nonpos
        (fun i (_ : i∈(Finset.univ : Finset A)) => no i)).mp total a (by simp)
      contradiction
    · by_contra! no
      have e := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i∈(Finset.univ : Finset A)) => no i)).mp total a (by simp)
      contradiction
  induction d generalizing z with
  | zero =>
    have signs := signsOf z nz (by simpa [quiet] using h ∅ (by simp))
    obtain ⟨a,ha⟩ := signs.1; rw [pow_zero]
    exact Finset.card_pos.mpr ⟨a,by simpa [posAtoms] using ha⟩
  | succ d ih =>
    have signs := signsOf z nz (by simpa [quiet] using h ∅ (by simp))
    obtain ⟨a,pa⟩ := signs.1; obtain ⟨b,pb⟩ := signs.2
    have ne : M a≠M b := fun e => by have ab := sep e; subst b; linarith
    obtain ⟨i,diff⟩ : ∃ i,M a i≠M b i := by by_contra! all'; exact ne (funext all')
    have live (v : Bool) : ∃ j,part M z i v j≠0 := by
      by_cases h : M a i=v
      · exact ⟨a,by simpa [part,h] using pa.ne'⟩
      · have e : M b i=v := by cases u : M a i <;> cases w : M b i <;> cases v <;> simp_all
        exact ⟨b,by simpa [part,e] using pb.ne⟩
    have lower (v : Bool) := ih (part M z i v) (live v) (slice_null M z d h i v)
    have split : posAtoms z=posAtoms (part M z i false) ∪ posAtoms (part M z i true) := by
      ext j; simp only [posAtoms,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      cases e : M j i <;> simp [part,e]
    have dis : Disjoint (posAtoms (part M z i false)) (posAtoms (part M z i true)) := by
      rw [Finset.disjoint_left]; intro j
      simp only [posAtoms,Finset.mem_filter,Finset.mem_univ,true_and]
      cases e : M j i <;> simp [part,e]
    rw [split,Finset.card_union_of_disjoint dis,pow_succ]
    have lo := lower false; have hi := lower true; omega

private theorem sparse_bound {A I : Type*} [Fintype A]
    (M : A → I → Bool) (sep : Function.Injective M) (p q : A → ℝ) (d : ℕ) :
    let read := fun (w : A → ℝ) (S : Finset I) => ∑ a,if ∀ i∈S,M a i=false then w a else 0
    let agree := fun k => ∀ S : Finset I,S.card≤k → read p S=read q S
    (agree d → p=q ∨ (2^d≤(Finset.univ.filter fun a => q a < p a).card ∧
      2^d≤(Finset.univ.filter fun a => p a < q a).card)) ∧
    (agree (d+1) → ∀ i,(∀ b : Bool,∃ a,M a i=b ∧ p a≠q a) → ∀ b : Bool,
      2^d≤(Finset.univ.filter fun a => M a i=b ∧ q a < p a).card ∧
      2^d≤(Finset.univ.filter fun a => M a i=b ∧ p a < q a).card) := by
  classical
  have run (u v : A → ℝ) (k : ℕ) (eqn : ∀ S : Finset I,S.card≤k → quiet M u S=quiet M v S) :
      ∀ S : Finset I,S.card≤k → quiet M (u-v) S=0 := by
    intro S hs; have h := eqn S hs
    have e : quiet M (u-v) S=quiet M u S-quiet M v S := by
      dsimp [quiet]; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
      split_ifs <;> simp
    rw [e,h,sub_self]
  constructor
  · intro agree; by_cases eq : p=q; · exact Or.inl eq
    have nz : ∃ a,p a≠q a := by by_contra! all'; exact eq (funext all')
    obtain ⟨a,ha⟩ := nz
    have first := many_atoms M sep d (p-q) ⟨a,sub_ne_zero.mpr ha⟩ (run _ _ _ agree)
    have second := many_atoms M sep d (q-p) ⟨a,sub_ne_zero.mpr ha.symm⟩
      (run _ _ _ fun S h => (agree S h).symm)
    exact Or.inr (by simpa [posAtoms,Pi.sub_apply] using And.intro first second)
  · intro agree i live b
    have bound (u v : A → ℝ) (eqn : ∀ S : Finset I,S.card≤d+1 → quiet M u S=quiet M v S)
        (nz : ∃ a,M a i=b ∧ u a≠v a) :
        2^d≤(Finset.univ.filter fun a => M a i=b ∧ v a < u a).card := by
      obtain ⟨a,aa,bb⟩ := nz
      have h := many_atoms M sep d (part M (u-v) i b)
        ⟨a,by simpa [part,aa] using sub_ne_zero.mpr bb⟩ (slice_null M _ d (run _ _ _ eqn) i b)
      convert h using 2; ext j; by_cases e : M j i=b <;> simp [posAtoms,part,e]
    obtain ⟨a,e,ne⟩ := live b
    exact ⟨bound p q agree ⟨a,e,ne⟩,bound q p (fun S h => (agree S h).symm) ⟨a,e,ne.symm⟩⟩

/-- **When shallow first-hit audits tolerate hidden faulty names.**
The latent states form a finite catalogue; the queried sets of names are finite.
A state marks a subset of names.
A good audit reports the probability that none of the queried names is marked. At most $d$
names can be queried at once. One unknown member of a prescribed family of fault sets is bad:
readings involving a bad name may be arbitrary. The set of bad names may differ between two
explanations of the same table. Restrict attention to probability laws supported on at most
$s$ states, with $1\le s < 2^d$. Every common table has at most one such law exactly when, for
every two permitted fault sets and every two different states, some name outside their union
distinguishes the states. The failure witness uses two different point masses and one common
table. There is no independence assumption on the marks and no stochastic model for the errors.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, p. 13, for binary questions about a finite source. Proved here: the catalogue
criterion for shallow audits of sparse laws with hypothesis-dependent faulty names.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sparse_first_hit_audit_depth {A I : Type*} [Fintype A]
    (M : A → I → Bool) (fault : Finset I → Prop) (s d : ℕ) (one : 1 ≤ s) (small : s < 2 ^ d) :
    let read := fun (p : A → ℝ) (S : Finset I) => ∑ a,if ∀ i∈S,M a i=false then p a else 0
    let valid := fun (p : A → ℝ) => (∀ a,0≤p a) ∧ (∑ a,p a)=1 ∧
      (Finset.univ.filter fun a => 0 < p a).card≤s
    let fits := fun p (h : Finset I → ℝ) => ∃ F,fault F ∧ ∀ S : Finset I,S.card≤d →
      Disjoint S F → h S=read p S
    (∀ p q,valid p → valid q → ∀ h,fits p h → fits q h → p=q) ↔
    ∀ F G,fault F → fault G → ∀ a b : A,a≠b → ∃ i,i∉F ∧ i∉G ∧ M a i≠M b i := by
  classical
  have delta (a : A) : (∀ j,0≤(if j=a then (1:ℝ) else 0)) ∧
      (∑ j : A,if j=a then (1:ℝ) else 0)=1 ∧
      (Finset.univ.filter fun j : A => 0 < (if j=a then (1:ℝ) else 0)).card≤s := by
    refine ⟨fun j => by split_ifs <;> norm_num,by simp,?_⟩
    have eq : (Finset.univ.filter fun j : A => 0 < (if j=a then (1:ℝ) else 0))={a} := by
      ext j; by_cases e : j=a <;> simp [e]
    simpa [eq] using one
  have rd (a : A) (S : Finset I) : quiet M (fun j => if j=a then 1 else 0) S=
      if ∀ i∈S,M a i=false then 1 else 0 := by
    classical
    dsimp [quiet]; rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne; simp [ne]
    · simp
  constructor
  · intro rec F G f g a b ne; by_contra! no
    let p := fun j : A => if j=a then (1:ℝ) else 0
    let q := fun j : A => if j=b then (1:ℝ) else 0
    let h := fun S => if Disjoint S F then quiet M p S else quiet M q S
    have hg (S : Finset I) (gg : Disjoint S G) : h S=quiet M q S := by
      dsimp [h]; split_ifs with ff
      · change quiet M (fun j => if j=a then 1 else 0) S=quiet M (fun j => if j=b then 1 else 0) S
        rw [rd,rd]; have iff' : (∀ i∈S,M a i=false) ↔ ∀ i∈S,M b i=false := by
          have eq (i) (hi : i∈S) := no i
            (Finset.disjoint_left.mp ff hi) (Finset.disjoint_left.mp gg hi)
          exact ⟨fun w i hi => (eq i hi).symm.trans (w i hi),fun w i hi => (eq i hi).trans (w i hi)⟩
        simp [iff']
      · rfl
    have e := rec p q (delta a) (delta b) h ⟨F,f,fun S _ ff => by simp [h,ff,quiet]⟩
      ⟨G,g,fun S _ gg => by simpa [quiet] using hg S gg⟩
    have w := congrFun e a; simp [p,q,ne] at w
  · intro menu p q vp vq h hp hq; obtain ⟨F,f,fit⟩ := hp; obtain ⟨G,g,git⟩ := hq
    let L := F∪G; let M' := fun a i => if i∈L then false else M a i
    have inj : Function.Injective M' := by
      intro a b e; by_contra ne; obtain ⟨i,nf,ng,nx⟩ := menu F G f g a b ne
      have v := congrFun e i; exact nx (by simpa [M',L,nf,ng] using v)
    have mask (w : A → ℝ) (S : Finset I) : quiet M' w S=quiet M w (S\L) := by
      apply Finset.sum_congr rfl; intro a _
      have iff' : (∀ i∈S,M' a i=false) ↔ ∀ i∈S\L,M a i=false := by
        refine ⟨fun c i hi => ?_,fun c i hi => ?_⟩
        · obtain ⟨u,v⟩ := Finset.mem_sdiff.mp hi; simpa [M',v] using c i u
        · by_cases e : i∈L; · simp [M',e]
          simpa [M',e] using c i (Finset.mem_sdiff.mpr ⟨hi,e⟩)
      split_ifs <;> tauto
    have eqn (S : Finset I) (size : S.card≤d) : quiet M' p S=quiet M' q S := by
      rw [mask,mask]; let T := S\L
      have st : T.card≤d := le_trans (Finset.card_le_card Finset.sdiff_subset) size
      have a : Disjoint T F := Finset.disjoint_left.mpr fun i hi fi =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left G fi)
      have b : Disjoint T G := Finset.disjoint_left.mpr fun i hi gi =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right F gi)
      exact (fit T st a).symm.trans (git T st b)
    rcases (sparse_bound M' inj p q d).1 eqn with eq|large; · exact eq
    have incl : (Finset.univ.filter fun a => q a < p a)⊆Finset.univ.filter fun a => 0 < p a := by
      intro a ha; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      exact (vq.1 a).trans_lt ha
    exact False.elim (small.not_ge (large.1.trans ((Finset.card_le_card incl).trans vp.2.2)))

end InformationTheory
