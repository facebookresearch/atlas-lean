/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Integer seed banks intertwining a reversible state action -/

@[expose] public section
namespace EquivariantSeeds
open Finset

/-- **A prescribed point image fixes the reversible map on transitive blocks.**
Two nonempty state blocks carry transitive actions of a group. Fix one state in each block.
There is a unique bijection sending the first to the second and commuting with every group
instruction precisely when their point stabilizers coincide as subgroups of the same group.
Having the same number of states or abstractly isomorphic stabilizers does not suffice for
these particular pointed states.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The pointed admissibility test is local. Proved here. -/
theorem pointMap (G A B : Type*) [Group G] [MulAction G A] [MulAction G B] (x : A) (y : B)
    (left : ∀ a, ∃ g : G, g • x = a) (right : ∀ b, ∃ g : G, g • y = b) :
    (∃! e : A ≃ B, e x=y ∧ ∀ g : G,∀ a,e (g • a)=g • e a) ↔
      MulAction.stabilizer G x=MulAction.stabilizer G y := by
  classical
  constructor
  · rintro ⟨e,⟨eq,com⟩,_⟩; ext g; change g • x=x ↔ g • y=y
    rw [←eq,←com,e.injective.eq_iff]
  · intro stab
    have transport {u v : G} : u • x=v • x ↔ u • y=v • y := by
      have l : u • x=v • x ↔ v⁻¹*u∈MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
      have r : u • y=v • y ↔ v⁻¹*u∈MulAction.stabilizer G y := by
        rw [MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
      rw [l,r,stab]
    let f:=fun a => (left a).choose • y
    have rule (g : G) : f (g • x)=g • y := transport.mp (left _).choose_spec
    have inj : Function.Injective f := by
      intro a b eq; obtain ⟨u,rfl⟩:=left a; obtain ⟨v,rfl⟩:=left b
      rw [rule,rule] at eq; exact transport.mpr eq
    have sur : Function.Surjective f := fun b => by obtain ⟨v,rfl⟩:=right b; exact ⟨_,rule v⟩
    let e:=Equiv.ofBijective f ⟨inj,sur⟩
    have root : e x=y := by change f x=y; simpa using rule 1
    refine ⟨e,⟨root,?_⟩,?_⟩
    · intro g a; obtain ⟨u,rfl⟩:=left a; change f (g • u • x)=g • f (u • x)
      rw [←mul_smul,rule,rule,mul_smul]
    · rintro v ⟨atx,com⟩; ext a; obtain ⟨u,rfl⟩:=left a; change v (u • x)=f (u • x)
      rw [com,atx,rule]

variable {I J E : Type*} [Finite I] [Finite J] [Fintype E] [DecidableEq I] [DecidableEq J]
private def stock {T : Type*} [DecidableEq T] (a : E → T) (c : E → ℕ) (v : T) :=
  ∑ e,if a e=v then c e else 0
private theorem cut {T : Type*} [DecidableEq T] (a : E → T) (c : E → ℕ) (S : Finset T) :
    ∑ i∈S,stock a c i=∑ e,if a e∈S then c e else 0 := by
  simp only [stock,sum_comm (s:=S) (t:=univ),sum_ite_eq]
private theorem chooseOne (a : E → I) (b : E → J) (c : E → ℕ) (M : ℕ) (pos : 0 < M)
    (left : ∀ i, stock a c i = M) (right : ∀ j, stock b c j = M) :
    ∃ f : I → E, (∀ i,a (f i)=i ∧ 0<c (f i)) ∧ Function.Bijective (fun i => b (f i)) := by
  classical
  let _:=Fintype.ofFinite I; let _:=Fintype.ofFinite J
  let N:=fun i => univ.filter (fun j => ∃ e,a e=i ∧ b e=j ∧ 0<c e)
  have cond (S : Finset I) : S.card≤(S.biUnion N).card := by
    have u:=cut a c S; have v:=cut b c (S.biUnion N)
    simp only [left,right,sum_const,nsmul_eq_mul] at u v
    have le : (∑ e, if a e∈S then c e else 0)≤∑ e,if b e∈S.biUnion N then c e else 0 := by
      apply sum_le_sum; intro e _
      by_cases hit : a e∈S <;> by_cases inc : b e∈S.biUnion N <;> simp only [hit,inc,↓reduceIte,
          le_refl,Nat.zero_le,Nat.le_zero]
      by_contra positive
      exact inc (mem_biUnion.mpr ⟨_,hit,mem_filter.mpr ⟨mem_univ _,e,rfl,rfl,
          Nat.pos_of_ne_zero positive⟩⟩)
    rw [←u,←v] at le; exact Nat.le_of_mul_le_mul_right le pos
  obtain ⟨g,inj,within⟩:=(all_card_le_biUnion_card_iff_existsInjective' N).mp cond
  have eq : Fintype.card I=Fintype.card J := by
    have v:=cut a c univ; have w:=cut b c univ
    simp only [left,right,sum_const,card_univ,nsmul_eq_mul,mem_univ,ite_true] at v w
    exact Nat.eq_of_mul_eq_mul_right pos (v.trans w.symm)
  have f (i) : ∃ e,a e=i ∧ b e=g i ∧ 0<c e := (mem_filter.mp (within i)).2
  choose e row col cap using f
  exact ⟨e,fun i => ⟨row i,cap i⟩,by
    simpa only [col] using (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,eq⟩⟩

omit [Finite I] [DecidableEq I] in
private theorem chosenStock {T : Type*} [DecidableEq T] (a : E → I) (f : I → E) [DecidableEq E]
    (ok : ∀ i, a (f i) = i) (v : E → T) (i : T) (j : I) (own : v (f j) = i)
    (uniq : ∀ j', v (f j') = i → j' = j) :
    stock v (fun e => if f (a e) = e then 1 else 0) i = 1 := by
  classical
  unfold stock; rw [sum_eq_single (f j)]
  · simp [own,ok]
  · intro e _ ne; by_cases h:v e=i; swap; · simp [h]
    rw [ite_eq_left h]; by_contra! no; by_cases eq:f (a e)=e; swap; · simp [eq] at no
    have u:=uniq (a e) ((congrArg v eq).trans h); exact ne (eq.symm.trans (congrArg f u))
  · simp

private theorem stockAdd {T : Type*} [DecidableEq T] (c take : E → ℕ) (fits : ∀ e, take e ≤ c e)
    (v : E → T) (i : T) : stock v (fun e => c e-take e) i+stock v take i=stock v c i := by
  classical
  unfold stock; rw [←sum_add_distrib]; apply sum_congr rfl; intro e _
  by_cases hit : v e=i <;> simp only [hit,↓reduceIte,add_zero]; exact Nat.sub_add_cancel (fits e)

private theorem layers [DecidableEq E] (a : E → I) (b : E → J) (M : ℕ) (c : E → ℕ)
    (left : ∀ i, stock a c i = M) (right : ∀ j, stock b c j = M) :
    ∃ f : Fin M → I → E, (∀ k i,a (f k i)=i) ∧ (∀ k,Function.Bijective (fun i => b (f k i))) ∧
      ∀ e,(∑ k : Fin M,if f k (a e)=e then 1 else 0)=c e := by
  classical
  induction M generalizing c with
  | zero =>
    refine ⟨Fin.elim0,fun k => k.elim0,fun k => k.elim0,?_⟩; intro e
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    have bound : c e≤stock a c (a e) := by
      unfold stock
      simpa using single_le_sum (s:=univ) (f:=fun z => if a z=a e then c z else 0)
          (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [left] at bound; omega
  | succ M ih =>
    obtain ⟨f,ok,bij⟩:=chooseOne a b c (M+1) (by omega) left right
    let take:=fun e : E => if f (a e)=e then 1 else 0
    let rest:=fun e => c e-take e
    have fits e : take e≤c e := by
      dsimp only [take]; split_ifs with h
      · have t:=(ok (a e)).2; rw [h] at t; omega
      · exact Nat.zero_le _
    have l i : stock a rest i=M := by
      have t:=chosenStock a f (fun i => (ok i).1) a i i (ok i).1 (fun j h => (ok j).1.symm.trans h)
      have u:=stockAdd c take fits a i; change stock a rest i+stock a take i=_ at u
      change stock a take i=1 at t; rw [left,t] at u; omega
    have r j : stock b rest j=M := by
      obtain ⟨i,hi⟩:=bij.surjective j
      have t:=chosenStock a f (fun i => (ok i).1) b j i hi (fun k hk => bij.injective
          (hk.trans hi.symm))
      have u:=stockAdd c take fits b j; change stock b rest j+stock b take j=_ at u
      change stock b take j=1 at t; rw [right,t] at u; omega
    obtain ⟨tail,rt,ct,ht⟩:=ih rest l r
    refine ⟨Fin.cons f tail,?_,?_,?_⟩
    · intro k; exact Fin.cases (fun i => (ok i).1) (fun x => rt x) k
    · exact Fin.cases bij ct
    · intro e; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero,Fin.cons_succ,ht]
      change take e+rest e=c e; dsimp only [rest]; have h:=fits e; omega

/-- **Balanced orbit-map stocks compile into one equivariant bijection per seed.**
Finite source and target block rosters carry state fibers and a finite menu of candidate
transitions between whole fibers. Each candidate is a bijection intertwining the reversible
group instructions. A nonnegative count is prescribed for each candidate; the incident
counts at every source and every destination add to the same finite bank size. One can
select exactly those counts using that many seeds. Each seed visits every block once on
both sides and gives an actual bijection of the disjoint unions commuting with all actions.
Multiple different admissible phase maps between the same blocks may have distinct counts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies reversible instructions. The integral bank compilation is local. Proved here. -/
theorem compile (G : Type*) [Group G] (X : I → Type*) (Y : J → Type*)
    [∀ i, MulAction G (X i)] [∀ j, MulAction G (Y j)] (a : E → I) (b : E → J)
    (rule : (e : E) → X (a e) ≃ Y (b e)) (com : ∀ e (g : G) x, rule e (g • x) = g • rule e x)
    (c : E → ℕ) (M : ℕ) (left : ∀ i, (∑ e, if a e = i then c e else 0) = M)
    (right : ∀ j, (∑ e, if b e = j then c e else 0) = M) [DecidableEq E] :
    ∃ (f : Fin M → I → E) (P : Fin M → (Sigma X ≃ Sigma Y)),
      (∀ k i,a (f k i)=i) ∧ (∀ k,Function.Bijective (fun i => b (f k i))) ∧
      (∀ e,(∑ k : Fin M,if f k (a e)=e then 1 else 0)=c e) ∧
      (∀ k i (x : X i), ∃ h : i = a (f k i),
        P k ⟨i,x⟩ = ⟨b (f k i), rule (f k i) (h ▸ x)⟩) ∧
      ∀ k (g : G) i (x : X i),P k ⟨i,g • x⟩=⟨(P k ⟨i,x⟩).1,g • (P k ⟨i,x⟩).2⟩ := by
  classical
  obtain ⟨f,src,bij,counts⟩:=layers a b M c left right
  let dest:=fun k => Equiv.ofBijective (fun i => b (f k i)) (bij k)
  let cast : ∀ i j : I,i=j → X i ≃ X j := fun _ _ h => h ▸ Equiv.refl _
  let map:=fun k i => (cast i (a (f k i)) (src k i).symm).trans (rule (f k i))
  let P:=fun k => (Equiv.sigmaCongrRight (map k)).trans (Equiv.sigmaCongrLeft (dest k))
  refine ⟨f,P,src,bij,counts,?_,?_⟩
  · intro k i x; refine ⟨(src k i).symm,?_⟩
    have conv {i j : I} (h : i = j) (y : X i) : cast i j h y = h ▸ y := by subst j; rfl
    exact congrArg (Sigma.mk (b (f k i))) (congrArg (rule (f k i)) (conv (src k i).symm x))
  have move {i j : I} (eq : i=j) (g : G) (x : X i) : cast i j eq (g • x)=g • (cast i j eq x) := by
    subst j; rfl
  intro k g i x
  apply congrArg (Sigma.mk (b (f k i)))
  exact (congrArg (rule (f k i)) (move (src k i).symm g x)).trans (com _ _ _)

private theorem slotCount {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℕ) (F : Finset I) :
    (univ.filter (fun p : Σ i,Fin (c i) => p.1 ∈ F)).card = ∑ i ∈ F,c i := by
  classical
  rw [card_filter,Fintype.sum_sigma,←univ_inter F,←sum_ite_mem]
  apply sum_congr rfl; intro i _; by_cases h:i∈F <;> simp [h]

private theorem fiberCap {S I : Type*} [DecidableEq I] (g : S → I) (F A : Finset S)
        (sub : F ⊆ A) (v : I → ℕ) (h : ∀ i, (F.filter (fun s => g s = i)).card ≤ v i) :
        F.card ≤ ∑ i ∈ A.image g,v i := by
      have z := sum_fiberwise_eq_sum_filter F (A.image g) g (fun _ => (1:ℕ))
      have e : F.filter (fun s => g s ∈ A.image g) = F := filter_eq_self.mpr
        (fun s m => mem_image_of_mem _ (sub m))
      rw [e] at z; simp only [sum_const,smul_eq_mul,mul_one] at z
      rw [←z]; exact sum_le_sum (fun i _ => h i)

/-- **Hall cuts on the optional phase slots decide whether incomplete orbit quotas can be filled.**
For finite source and target orbit rosters subtract the mandatory counts of the admissible
orbit maps. Make one optional slot per remaining permitted copy, with its own source and
target. At each source specify the exact number of unused slots; at each target specify the
exact number of accepted slots. Together these totals equal the slot population. A feasible
choice exists exactly when every subfamily of slots fits the discard capacity of its incident
sources plus the acceptance capacity of its incident targets. Distinct parallel phase slots
remain distinct. Adding mandatory copies back gives the stocks for bank compilation whenever
the completed incident totals equal the prescribed number of seeds on both sides.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state tables. The partial orbit-quota completion test is local. Proved here. -/
theorem quotas {S U V : Type*} [Fintype S] [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] (src : S → U) (dst : S → V) (discard : U → ℕ) (accept : V → ℕ)
    (total : (∑ i, discard i) + (∑ j, accept j) = Fintype.card S) :
    (∃ f : S → Bool, (∀ i, (univ.filter (fun s => f s = false ∧ src s = i)).card = discard i) ∧
      ∀ j, (univ.filter (fun s => f s = true ∧ dst s = j)).card = accept j) ↔
      ∀ A : Finset S, A.card ≤ (∑ i ∈ A.image src, discard i) + ∑ j ∈ A.image dst, accept j := by
  classical
  let D := (Σ i, Fin (discard i)) ⊕ (Σ j, Fin (accept j))
  let row : D → Option U := Sum.elim (fun p => some p.1) (fun _ => none)
  let col : D → Option V := Sum.elim (fun _ => none) (fun p => some p.1)
  let N := fun s => univ.filter (fun d : D => row d = some (src s) ∨ col d = some (dst s))
  have count (A : Finset S) : (A.biUnion N).card =
      (∑ i ∈ A.image src, discard i) + ∑ j ∈ A.image dst, accept j := by
    let left := (univ : Finset (Σ i, Fin (discard i))).filter (fun p => p.1 ∈ A.image src)
    let right := (univ : Finset (Σ j, Fin (accept j))).filter (fun p => p.1 ∈ A.image dst)
    have sets : A.biUnion N = left.disjSum right := by
      ext d; cases d with
      | inl p => rw [inl_mem_disjSum]; simp [N,row,col,left,eq_comm]
      | inr p => rw [inr_mem_disjSum]; simp [N,row,col,right,eq_comm]
    rw [sets,card_disjSum]; exact congrArg₂ (·+·) (slotCount discard _) (slotCount accept _)
  constructor
  · rintro ⟨f,r,c⟩ A
    let L := A.filter (fun s => f s = false); let R := A.filter (fun s => f s = true)
    have l := fiberCap src L A (filter_subset ..) discard (fun i => by
      rw [←r i]; apply card_le_card; intro s m; obtain ⟨p,q⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2,q⟩)
    have v := fiberCap dst R A (filter_subset ..) accept (fun i => by
      rw [←c i]; apply card_le_card; intro s m; obtain ⟨p,q⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp p).2,q⟩)
    have e := card_filter_add_card_filter_not (s:=A) (fun s => f s=false)
    have part : L.card + R.card = A.card := by simpa [L,R] using e
    omega
  · intro cut; obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp
      (fun A => by rw [count]; exact cut A)
    have cards : Fintype.card S = Fintype.card D := by simpa [D,Fintype.card_sigma] using total.symm
    let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,cards⟩)
    let f := fun s => (e s).isRight
    have valid s : row (e s) = some (src s) ∨ col (e s) = some (dst s) := (mem_filter.mp (ok s)).2
    have byRow s i : (f s=false ∧ src s=i) ↔ row (e s)=some i := by
      have h := valid s; unfold f; cases v:e s <;> simp [row,col,v] at *; grind
    have byCol s j : (f s=true ∧ dst s=j) ↔ col (e s)=some j := by
      have h := valid s; unfold f; cases v:e s <;> simp [row,col,v] at *; grind
    refine ⟨f,?_,?_⟩
    · intro i; rw [card_filter]; simp_rw [byRow,e.sum_comp (fun d => if row d=some i then 1 else 0)]
      let W := univ.filter (fun p : Σ i, Fin (discard i) => p.1 ∈ ({i} : Finset U))
      have h : (univ.filter (fun d : D => row d = some i)) = W.disjSum ∅ := by
        apply Finset.ext; intro d
        cases d with
        | inl p => rw [inl_mem_disjSum]; simp [W,row]
        | inr p => rw [inr_mem_disjSum]; simp [row]
      rw [sum_boole,h,card_disjSum,card_empty,add_zero,Nat.cast_id]
      simpa only [sum_singleton] using slotCount discard {i}
    · intro j; rw [card_filter]; simp_rw [byCol,e.sum_comp (fun d => if col d=some j then 1 else 0)]
      let W := univ.filter (fun p : Σ j, Fin (accept j) => p.1 ∈ ({j} : Finset V))
      have h : (univ.filter (fun d : D => col d = some j)) = disjSum ∅ W := by
        apply Finset.ext; intro d
        cases d with
        | inl p => rw [inl_mem_disjSum]; simp [col]
        | inr p => rw [inr_mem_disjSum]; simp [W,col]
      rw [sum_boole,h,card_disjSum,card_empty,zero_add,Nat.cast_id]
      simpa only [sum_singleton] using slotCount accept {j}

private theorem reach {G W : Type*} [Group G] [MulAction G W] (r : W)
    (p : ∀ a, ∃ g : G, g • r = a) (u v : W) :
      ∃ g : G, g • u = v := by
  obtain ⟨g,rfl⟩ := p u; obtain ⟨k,rfl⟩ := p v
  exact ⟨k*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩


/-- **Orbit invariance and equal point stabilizers recover the exact phase census.**
On two nonempty finite transitive state blocks for the same group, prescribe a nonnegative
integer count for every ordered pair. Counts are unchanged by simultaneous action, and every
positive entry joins points with equal stabilizers. There is a stock for each intertwining
bijection such that, for every prescribed pair, the sum of stocks of maps sending the first
point to the second is its entry. The total phase stock equals every row sum and every column
sum. Thus pointwise balanced tables on multiple blocks give exactly the balanced orbit stocks
needed for compilation, without an increase in bank size.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic tables. The block census factorization is local. Proved here. -/
theorem blockCensus {G A B : Type*} [Group G] [Fintype A] [Fintype B]
    [DecidableEq B] [MulAction G A] [MulAction G B] (r : A) (s : B)
    (tr : ∀ a, ∃ g : G, g • r = a) (ts : ∀ b, ∃ g : G, g • s = b) (T : A → B → ℕ)
    (invariant : ∀ (g : G) a b, T (g • a) (g • b) = T a b)
    (support : ∀ a b, 0 < T a b → MulAction.stabilizer G a = MulAction.stabilizer G b) :
    let H := {e : A ≃ B // ∀ (g : G) a, e (g • a) = g • e a}
    ∃ (L : Finset H) (c : H → ℕ), (∀ a b, (∑ e ∈ L, if e.val a = b then c e else 0) = T a b) ∧
      (∀ a, (∑ b, T a b) = ∑ e ∈ L, c e) ∧ ∀ b, (∑ a, T a b) = ∑ e ∈ L, c e := by
  classical
  intro H; let _ : Fintype H := Fintype.ofFinite _
  let c := fun e : H => T r (e.val r)
  have val (e : H) (a : A) : c e = T a (e.val a) := by
    obtain ⟨g,rfl⟩ := tr a; rw [e.property,invariant]
  have entry (a : A) (b : B) : (∑ e : H, if e.val a = b then c e else 0) = T a b := by
    by_cases z : T a b = 0
    · rw [z]; apply sum_eq_zero; intro e _; split_ifs with h
      · rw [val e a,h,z]
      · rfl
    · obtain ⟨p,⟨go,com⟩,unique⟩ := (pointMap G A B a b (reach r tr a) (reach s ts b)).mpr
        (support a b (Nat.pos_of_ne_zero z))
      let e : H := ⟨p,com⟩
      rw [sum_eq_single e]
      · change (if p a = b then c e else 0) = _; rw [ite_eq_left go,val e a]
        exact congrArg (T a) go
      · intro q _ ne; by_cases h : q.val a = b
        · exact False.elim (ne (Subtype.ext (unique q.val ⟨h,q.property⟩)))
        · simp [h]
      · simp
  refine ⟨univ,c,entry,?_,?_⟩
  · intro a; simp_rw [←entry]; rw [sum_comm]; simp
  · intro b; simp_rw [←entry]; rw [sum_comm]; apply sum_congr rfl; intro e _
    have eq : ∀ a, e.val a = b ↔ a = e.val.symm b := fun _ => e.val.eq_symm_apply.symm
    simp [eq]


/-- **A bank of intertwining bijections forces all pointwise census restrictions.**
For two finite state alphabets carrying actions of a common group, take a fixed finite bank
of bijections, each commuting with every group instruction. Count how many seeds send each
source to each destination. Every row and column then totals the bank size. Each count is
unchanged when both states are moved by the same instruction, and a positive count is
possible only between states with exactly the same stabilizer in that group.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic state maps. The bank obstruction is local. Proved here. -/
theorem restrictions {G A B K : Type*} [Group G] [Fintype A] [Fintype B] [Fintype K]
    [DecidableEq B] [MulAction G A] [MulAction G B] (P : K → A ≃ B)
    (com : ∀ k (g : G) a, P k (g • a) = g • P k a) :
    let T := fun a b => (univ.filter (fun k => P k a = b)).card
    (∀ a, (∑ b, T a b) = Fintype.card K) ∧ (∀ b, (∑ a, T a b) = Fintype.card K) ∧
      (∀ (g : G) a b, T (g • a) (g • b) = T a b) ∧
      ∀ a b, 0 < T a b → MulAction.stabilizer G a = MulAction.stabilizer G b := by
  classical
  intro T; refine ⟨?_,?_,?_,?_⟩
  · intro a; dsimp only [T]; simp_rw [card_filter]; rw [sum_comm]; simp
  · intro b; dsimp only [T]; simp_rw [card_filter]; rw [sum_comm]
    have val (k : K) : (∑ a, if P k a = b then 1 else 0) = 1 := by
      have eq : ∀ a, P k a = b ↔ a = (P k).symm b := fun _ => (P k).eq_symm_apply.symm
      simp [eq]
    simp [val]
  · intro g a b; dsimp only [T]; congr 1; ext k; simp [com]
  · intro a b n; obtain ⟨k,h⟩ := card_pos.mp n; have eq := (mem_filter.mp h).2
    ext g; change g • a = a ↔ g • b = b
    rw [←eq,←com,(P k).injective.eq_iff]

end EquivariantSeeds
