/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Calibrated probes of nonsymmetric Boolean scores on Hamming layers -/

@[expose] public section
namespace SliceCalibration
open Finset Polynomial
variable {I : Type*}

/-- **A degree cap records a rational multilinear score by its subset terms.**
On a fixed finite roster a Boolean input is its set of marked positions. A term tests that
all members of a specified subset are marked and multiplies by a polynomial in the total
number marked. The subset size plus polynomial degree is strictly below the supplied cap,
except for zero terms. This includes ordinary multilinear monomials as constant multipliers;
the marked count is itself linear in the bits. Cap zero permits only the zero score.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean input
queries. The score certificate is local. Defined here. -/
def score (U : Finset I) (D : ℕ) (f : Finset I → ℚ) :=
  ∃ c : Finset I → ℚ[X], (∀ A ⊆ U, c A=0 ∨ A.card+(c A).natDegree<D) ∧
    ∀ S ⊆ U, f S=∑ A∈S.powerset,(c A).eval (S.card : ℚ)

/-- **Each measured layer has its own unconstrained calibration within a known degree cap.**
Two global scores cannot be distinguished when their difference, on every tested Hamming
weight, coincides with some local score under that layer's strict degree cap. The local
coefficients at different weights are independent. Cap zero means raw observations; a
sufficiently large cap effectively discards the layer. No assumption of permutation symmetry
is made for the global score or for the local errors.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named inputs. The
layer calibration model is local. Defined here. -/
def invisible (U : Finset I) (L : ℕ → ℕ) (f : Finset I → ℚ) := ∀ t, ∃ g, score U (L t) g ∧
  ∀ S⊆U,S.card=t → f S=g S

private def swapRead [DecidableEq I] (i j : I) (f : Finset I → ℚ) (A : Finset I) :=
  f (insert i A)-f (insert j A)
private theorem diff [DecidableEq I] {U : Finset I} {D : ℕ} {f : Finset I → ℚ} (deg : score U D f)
    {i j : I} (iU : i ∈ U) (jU : j ∈ U) :
    score ((U.erase i).erase j) (D-1) (swapRead i j f) := by
  classical
  obtain ⟨c,cap,formula⟩:=deg
  let tr:=fun p : ℚ[X] => p.comp (X+1)
  have nd (p : ℚ[X]) : (tr p).natDegree≤p.natDegree := by
    have h:=natDegree_comp_le (p:=p) (q:=X+C (1:ℚ)); simpa [tr,natDegree_X_add_C] using h
  let b:=fun A => tr (c (insert i A))-tr (c (insert j A))
  refine ⟨b,?_,?_⟩
  · intro A sub; have Ai : i∉A := fun h => notMem_erase i _ (mem_erase.mp (sub h)).2
    have Aj : j∉A := fun h => notMem_erase j _ (sub h)
    have Au : A⊆U := sub.trans ((erase_subset ..).trans (erase_subset ..))
    have l:=cap _ (insert_subset iU Au); have r:=cap _ (insert_subset jU Au)
    rw [card_insert_of_notMem Ai] at l; rw [card_insert_of_notMem Aj] at r
    have le:=natDegree_sub_le (tr (c (insert i A))) (tr (c (insert j A)))
    have x:=nd (c (insert i A)); have y:=nd (c (insert j A)); dsimp only [b]
    rcases l with l|l <;> rcases r with r|r
    · left; simp [tr,l,r]
    · right; rw [l]; simp only [tr,zero_comp,zero_sub,natDegree_neg] at *; omega
    · right; rw [r]; simp only [tr,zero_comp,sub_zero] at *; omega
    · right; omega
  · intro S sub; have Si : i∉S := fun h => notMem_erase i _ (mem_erase.mp (sub h)).2
    have Sj : j∉S := fun h => notMem_erase j _ (sub h)
    have Su : S⊆U := sub.trans ((erase_subset ..).trans (erase_subset ..))
    rw [swapRead,formula _ (insert_subset iU Su),formula _ (insert_subset jU Su),
      card_insert_of_notMem Si,card_insert_of_notMem Sj,
      sum_powerset_insert Si,sum_powerset_insert Sj]
    simp only [b,tr,eval_sub,eval_comp,eval_add,eval_X,eval_one,
      Nat.cast_add,Nat.cast_one,sum_sub_distrib]; ring

private theorem average {U : Finset I} {d : ℕ} {F : Finset I → ℚ} (deg : score U (d + 1) F) :
    ∃ p : ℚ[X], p.natDegree≤d ∧ ∀ t≤U.card,
      ((U.card.choose t : ℚ)*p.eval (t:ℚ)) = ∑ S∈U.powersetCard t,F S := by
  classical
  obtain ⟨c,bound,eq⟩:=deg
  let P:=fun A : Finset I => C ((U.card.descFactorial A.card : ℚ)⁻¹) * descPochhammer ℚ A.card * c A
  refine ⟨∑ A∈U.powerset,P A,natDegree_sum_le_of_forall_le _ _ ?_,?_⟩
  · intro A mem; rcases bound A (mem_powerset.mp mem) with z|z
    · simp [P,z]
    · have a:=natDegree_C_mul_le ((U.card.descFactorial A.card : ℚ)⁻¹) (descPochhammer ℚ A.card)
      have b:=natDegree_mul_le
        (p:=C ((U.card.descFactorial A.card : ℚ)⁻¹)*descPochhammer ℚ A.card) (q:=c A)
      dsimp only [P]; rw [descPochhammer_natDegree] at a; omega
  · intro t tn
    have expand (S : Finset I) (h : S∈U.powersetCard t) : F S=∑ A∈U.powerset,
        if A⊆S then (c A).eval (t : ℚ) else 0 := by
      obtain ⟨su,size⟩:=mem_powersetCard.mp h; rw [eq _ su,size,←sum_filter]; congr 1
      ext A; simp only [mem_filter,mem_powerset]; exact ⟨fun l => ⟨l.trans su,l⟩,And.right⟩
    rw [eval_finsetSum,mul_sum,sum_congr rfl expand,sum_comm]
    apply sum_congr rfl; intro A h; have au:=mem_powerset.mp h; let k:=A.card
    have kn : k≤U.card := card_le_card au
    have nz : (U.card.descFactorial k : ℚ)≠0 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.choose_pos kn).ne'
    simp only [P,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    by_cases kt : k≤t
    · rw [card_filter_powersetCard_subset A U t au kt]; dsimp only [k] at *
      have m:=Nat.choose_mul (n:=U.card) kt
      have q : (U.card.choose t:ℚ)*t.descFactorial A.card =
          ((U.card-A.card).choose (t-A.card):ℚ)*U.card.descFactorial A.card := by
        exact_mod_cast (by
          rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose];
          linear_combination A.card.factorial*m : U.card.choose t*t.descFactorial A.card =
                             (U.card-A.card).choose (t-A.card)*U.card.descFactorial A.card)
      field_simp [nz]; linear_combination (c A).eval (t:ℚ)*q
    · have no : ((U.powersetCard t).filter fun S => A⊆S)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro S hit
        obtain ⟨x,sub⟩:=mem_filter.mp hit; have card:=card_le_card sub
        have e:=(mem_powersetCard.mp x).2; omega
      rw [no,Nat.descFactorial_eq_factorial_mul_choose t A.card,
        Nat.choose_eq_zero_of_lt (show t<A.card from Nat.lt_of_not_ge kt)]; simp

private theorem connected [DecidableEq I] {U : Finset I} {F : Finset I → ℚ}
    (sw : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ S ⊆ (U.erase i).erase j, swapRead i j F S = 0)
    {A B} (a : A ⊆ U) (b : B ⊆ U) (same : A.card = B.card) : F A = F B := by
  classical
  generalize size : (A\B).card=n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases e : A=B; · rw [e]
    have l : ¬A⊆B := fun s => e (eq_of_subset_of_card_le s same.ge)
    have r : ¬B⊆A := fun s => e (eq_of_subset_of_card_le s same.le).symm
    obtain ⟨i,ia,ib⟩:=not_subset.mp l; obtain ⟨j,jb,ja⟩:=not_subset.mp r
    let T:=A.erase i; have ij : i≠j := fun eq => ja (eq ▸ ia)
    have sub : T⊆(U.erase i).erase j := by
      intro x hx; have h:=mem_erase.mp hx
      simp [h.1,a h.2,show x≠j from fun E => ja (E ▸ h.2)]
    have eq:=sub_eq_zero.mp (sw i (a ia) j (b jb) ij T sub)
    have sameF : F A=F (insert j T) := by simpa [swapRead,T,ia] using eq
    apply sameF.trans; apply ih (m:=((insert j T)\B).card)
    · have cut : (insert j T)\B=(A\B).erase i := by ext x; simp [T]; grind
      rw [cut,card_erase_of_mem (mem_sdiff.mpr ⟨ia,ib⟩),size]
      have nz:=card_pos.mpr ⟨i,mem_sdiff.mpr ⟨ia,ib⟩⟩; omega
    · exact insert_subset (b jb) (fun x hx => a (mem_erase.mp hx).2)
    · have fresh : j∉T := fun h => ja (mem_erase.mp h).2
      rw [card_insert_of_notMem fresh]; dsimp only [T]; rw [card_erase_of_mem ia]
      have nz := card_pos.mpr ⟨i,ia⟩; omega
    · rfl

/-- **Each interaction order has its own sufficient number of useful Hamming levels.**
Fix a finite Boolean roster, a global degree at most $d$ not exceeding half the roster size,
and independent layer-dependent strict degree caps for nuisance scores. For every order $j$
from zero through $d$, suppose at least $d-j+1$ different levels between $j$ and $n-j$ have
nuisance cap at most $j$. Then no nonzero global score can be hidden on every layer. Raw
levels alone contribute at order zero; a constant layer drift cannot hide a higher contrast.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean input
queries. The order-specific audit criterion is local. Proved here. -/
theorem identify (U : Finset I) (d : ℕ) (half : 2 * d ≤ U.card) (L : ℕ → ℕ)
    (enough : ∀ j ≤ d, d - j + 1 ≤
      ((range (U.card + 1)).filter fun t => j ≤ t ∧ t + j ≤ U.card ∧ L t ≤ j).card)
    (f : Finset I → ℚ) (deg : score U (d + 1) f) (hidden : invisible U L f) : ∀ S ⊆ U, f S = 0 := by
  classical
  induction d generalizing U L f with
  | zero =>
    obtain ⟨c,b,form⟩:=deg
    have flat (A) (s : A⊆U) : f A=(c ∅).eval 0 := by
      have pc:=b ∅ (empty_subset _)
      have cf : (c ∅).natDegree=0 := by rcases pc with e|e <;> simp_all
      have cst:=Polynomial.eq_C_of_natDegree_eq_zero cf
      rw [form _ s,sum_eq_single ∅]
      · rw [cst,eval_C,eval_C]
      · intro i h ne; rcases b i ((mem_powerset.mp h).trans s) with z|z; · simp [z]
        have p:=card_pos.mpr (nonempty_iff_ne_empty.mpr ne); omega
      · simp
    have n:=enough 0 le_rfl; obtain ⟨t,good⟩:=card_pos.mp n
    obtain ⟨g,⟨p,z,eq⟩,h⟩:=hidden t; have a:=(mem_filter.mp good).2
    obtain ⟨A,sub,size⟩:=exists_subset_card_eq (s:=U) (n:=t) (by omega)
    have vanish : g A=0 := by
      rw [eq _ sub]; apply sum_eq_zero; intro s hs
      rcases z s ((mem_powerset.mp hs).trans sub) with e|e <;> first | simp [e] | omega
    intro S tS; rw [flat _ tS,←flat _ sub,h _ sub size,vanish]
  | succ d ih =>
    have swaps i (iU : i∈U) j (jU : j∈U) (ij : i≠j) :
        ∀ S⊆(U.erase i).erase j,swapRead i j f S=0 := by
      let V:=(U.erase i).erase j; let L':=fun t => L (t+1)-1
      have ji : j∈U.erase i := mem_erase.mpr ⟨Ne.symm ij,jU⟩
      have size : V.card+2=U.card := by
        dsimp [V]; rw [card_erase_of_mem ji,card_erase_of_mem iU]; omega
      refine ih V (by omega) L' ?_ _ (by simpa using diff deg iU jU) ?_
      · intro s sd; have count:=enough (s+1) (by omega)
        let K:=((range (U.card+1)).filter fun t => s+1≤t ∧ t+(s+1)≤U.card ∧ L t≤s+1)
        have incl : K.image (fun t => t-1) ⊆
            (range (V.card+1)).filter (fun t => s≤t ∧ t+s≤V.card ∧ L' t≤s) := by
          intro k h; obtain ⟨t,mem,rfl⟩:=mem_image.mp h; have a:=(mem_filter.mp mem).2
          simp only [mem_filter,mem_range,L']; have restore : t-1+1=t := by omega
          rw [restore]; omega
        have inj : Set.InjOn (fun t => t-1) ↑K := by
          intro a ha b hb eq; have x:=(mem_filter.mp ha).2; have y:=(mem_filter.mp hb).2
          change a-1=b-1 at eq; omega
        have le:=card_le_card incl; rw [card_image_of_injOn inj] at le
        change _≤K.card at count; omega
      · intro t; obtain ⟨g,cert,h⟩:=hidden (t+1); refine ⟨swapRead i j g,diff cert iU jU,?_⟩
        intro S sub c; have si : i∉S := fun m => notMem_erase i _ (mem_erase.mp (sub m)).2
        have sj : j∉S := fun m => notMem_erase j _ (sub m)
        have su : S⊆U := sub.trans ((erase_subset ..).trans (erase_subset ..))
        unfold swapRead; rw [h _ (insert_subset iU su) (by simp [si,c]),
          h _ (insert_subset jU su) (by simp [sj,c])]
    obtain ⟨p,pd,avg⟩:=average deg
    let K:=(range (U.card+1)).filter fun t => 0≤t ∧ t+0≤U.card ∧ L t≤0
    have count:=enough 0 (by omega); change _≤K.card at count
    have zero (t : K) : p.eval (t.val : ℚ)=0 := by
      have c:=(mem_filter.mp t.property).2; have test:=avg _ (by omega : t.val≤U.card)
      obtain ⟨g,⟨q,cap,form⟩,h⟩:=hidden t.val
      have all S (mem : S∈U.powersetCard t.val) : f S=0 := by
        obtain ⟨sub,size⟩:=mem_powersetCard.mp mem; rw [h S sub size,form _ sub]
        apply sum_eq_zero; intro s hs; rcases cap s ((mem_powerset.mp hs).trans sub) with e|e
        · simp [e]
        · omega
      simp only [sum_eq_zero all] at test
      exact (mul_eq_zero.mp test).resolve_left (by
        exact_mod_cast (Nat.choose_pos (by omega : t.val≤U.card)).ne')
    have empty:=p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun t : K => (t.val:ℚ))
      (fun a b eq => Subtype.ext (Nat.cast_injective (R:=ℚ) eq)) zero
        (by rw [Fintype.card_coe]; omega)
    intro S sub; have t:=avg S.card (card_le_card sub); rw [empty] at t
    have same T (mem : T∈U.powersetCard S.card) : f T=f S :=
      connected swaps (mem_powersetCard.mp mem).1 sub (mem_powersetCard.mp mem).2
    simp only [eval_zero,mul_zero,sum_congr rfl same,sum_const,card_powersetCard,nsmul_eq_mul] at t
    exact (mul_eq_zero.mp t.symm).resolve_left (by
      exact_mod_cast (Nat.choose_pos (card_le_card sub)).ne')


private def value (c : Finset I → ℚ) (S : Finset I) := ∑ A ∈ S.powerset,c A
private theorem contrast (U : Finset I) (j : ℕ) (space : 2 * j ≤ U.card) :
    ∃ c : Finset I → ℚ, (∀ A,c A≠0 → A⊆U ∧ A.card=j) ∧
      (∀ S⊆U,value c S≠0 → j≤S.card ∧ S.card+j≤U.card) ∧
      ∀ t,j≤t → t+j≤U.card → ∃ S⊆U,S.card=t ∧ value c S≠0 := by
  classical
  induction j generalizing U with
  | zero =>
    let c:=fun A : Finset I => if A=∅ then (1:ℚ) else 0
    have one (S : Finset I) : value c S=1 := by simp [value,c]
    refine ⟨c,?_,?_,?_⟩
    · intro A h; by_cases e:A=∅ <;> simp_all [c]
    · intro S sub _; simpa using card_le_card sub
    · intro t _ lt; obtain ⟨S,sub,h⟩:=exists_subset_card_eq (s:=U) (by omega : t≤U.card)
      exact ⟨S,sub,h,by rw [one]; decide⟩
  | succ j ih =>
    obtain ⟨i,iu⟩:=card_pos.mp (show 0<U.card by omega)
    obtain ⟨k,ku,ki⟩:=exists_mem_ne (show 1<U.card by omega) i
    let V:=(U.erase i).erase k; have mem:=mem_erase.mpr ⟨ki,ku⟩
    have sz : V.card+2=U.card := by
      dsimp [V]; rw [card_erase_of_mem mem,card_erase_of_mem iu]; omega
    obtain ⟨c,support,span,hits⟩:=ih V (by omega)
    let b:=fun A : Finset I => if i∈A then (if k∈A then 0 else c (A.erase i))
      else (if k∈A then -c (A.erase k) else 0)
    have tab (T : Finset I) (u : i∉T) (v : k∉T) : value b T=0 ∧
        value b (insert i T)=value c T ∧ value b (insert k T)= -value c T ∧
        value b (insert i (insert k T))=0 := by
      have ii A (h : A∈T.powerset) : i∉A := fun m => u (mem_powerset.mp h m)
      have kk A (h : A∈T.powerset) : k∉A := fun m => v (mem_powerset.mp h m)
      have base : ∑ A∈T.powerset,b A=0 := sum_eq_zero (fun A h => by simp [b,ii A h,kk A h])
      have pos : ∑ A∈T.powerset,b (insert i A)=value c T := sum_congr rfl (fun A h => by
        simp [b,ki,kk A h,ii A h])
      have neg : (∑ A∈T.powerset,b (insert k A))= -value c T := by
        unfold value; rw [←sum_neg_distrib]; apply sum_congr rfl
        intro A h; simp [b,ki.symm,ii A h,kk A h]
      have two : (∑ A∈T.powerset,b (insert i (insert k A)))=0 := sum_eq_zero
        (fun A _ => by simp [b])
      dsimp only [value]; simp only [sum_powerset_insert u,sum_powerset_insert v,
        sum_powerset_insert (show i∉insert k T by simp [ki.symm,u]),base,pos,neg,two]; simp [value]
    have exc (T : Finset I) (h : T⊆V) : i∉T ∧ k∉T :=
      ⟨fun m => notMem_erase i _ (mem_erase.mp (h m)).2,fun m => notMem_erase k _ (h m)⟩
    refine ⟨b,?_,?_,?_⟩
    · intro A ne; dsimp only [b] at ne
      have vu : V⊆U := (erase_subset ..).trans (erase_subset ..)
      by_cases x : i∈A
      · by_cases y : k∈A; · simp [x,y] at ne
        have e:=support (A.erase i) (by simpa [x,y] using ne)
        exact ⟨fun z m => by rcases eq_or_ne z i with rfl|h
                             · exact iu
                             · exact vu (e.1 (mem_erase.mpr ⟨h,m⟩)),by
          rw [card_erase_of_mem x] at e; have p:=card_pos.mpr ⟨i,x⟩; omega⟩
      · by_cases y : k∈A
        · have e:=support (A.erase k) (by simpa [x,y] using ne)
          exact ⟨fun z m => by rcases eq_or_ne z k with rfl|h
                               · exact ku
                               · exact vu (e.1 (mem_erase.mpr ⟨h,m⟩)),by
            rw [card_erase_of_mem y] at e; have p:=card_pos.mpr ⟨k,y⟩; omega⟩
        · simp [x,y] at ne
    · intro S sub nz; let T:=(S.erase i).erase k
      have su : T⊆V := erase_subset_erase _ (erase_subset_erase _ sub)
      obtain ⟨ni,nk⟩:=exc T su; obtain ⟨a,p,m,both⟩:=tab T ni nk
      have glue (S' : Finset I) (e : ∀ x,x∈S' ↔ x∈S) : S'=S := Finset.ext e
      have rest (v : value c T≠0) (size : S.card=T.card+1) : j+1≤S.card ∧ S.card+(j+1)≤U.card := by
        have h:=span T su v; omega
      by_cases x:i∈S <;> by_cases y:k∈S
      · have g : insert i (insert k T)=S := glue _ (by intro t; simp [T]; grind)
        exact (nz (g ▸ both)).elim
      · have g : insert i T=S := glue _ (by intro t; simp [T]; grind)
        exact rest (fun z => nz (g ▸ p.trans z)) (by rw [←g,card_insert_of_notMem ni])
      · have g : insert k T=S := glue _ (by intro t; simp [T]; grind)
        exact rest (fun z => nz (g ▸ (by simpa [z] using m))) (by rw [←g,card_insert_of_notMem nk])
      · have g : T=S := glue _ (by intro t; simp [T]; grind); exact (nz (g ▸ a)).elim
    · intro t lo hi; obtain ⟨T,sub,size,nz⟩:=hits (t-1) (by omega) (by omega)
      obtain ⟨ni,nk⟩:=exc T sub; have p:=(tab T ni nk).2.1
      exact ⟨insert i T,insert_subset iu (sub.trans ((erase_subset ..).trans (erase_subset ..))),by
        rw [card_insert_of_notMem ni]; omega,fun e => nz (p.symm.trans e)⟩

private theorem scale {U : Finset I} {j D : ℕ} (c : Finset I → ℚ) (p : ℚ[X])
    (support : ∀ A, c A ≠ 0 → A.card = j) (cap : j + p.natDegree < D) :
    score U D (fun S => value c S*p.eval (S.card:ℚ)) := by
  refine ⟨fun A => C (c A)*p,?_,?_⟩
  · intro A _; by_cases z:c A=0
    · left; simp [z]
    · right; change A.card+(C (c A)*p).natDegree<D
      exact (Nat.add_le_add_left (natDegree_C_mul_le _ _) A.card).trans_lt (support A z ▸ cap)
  · intro S _; simp [value,sum_mul]

/-- **Too few informative levels at any order leave a realizable nonzero global ambiguity.**
On a finite Boolean roster take a degree budget $d$ with at least $2d$ variables. Fix an order
$j$ up to $d$. If at most $d-j$ levels between $j$ and $n-j$ have local strict cap at most
$j$, some actual degree-at-most-$d$ score is nonzero on a roster input and can nevertheless
be matched on every level by its own permitted nuisance score. No distribution on scores or
restriction to symmetric polynomials is imposed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean inputs. The
calibrated indistinguishability witness is local. Proved here. -/
theorem ambiguity (U : Finset I) (d : ℕ) (half : 2 * d ≤ U.card) (L : ℕ → ℕ) (j : ℕ) (jd : j ≤ d)
    (few : ((range (U.card + 1)).filter fun t => j ≤ t ∧ t + j ≤ U.card ∧ L t ≤ j).card ≤ d - j) :
    ∃ f, score U (d+1) f ∧ invisible U L f ∧ ∃ S⊆U,f S≠0 := by
  classical
  let K:=(range (U.card+1)).filter fun t => j≤t ∧ t+j≤U.card ∧ L t≤j
  let p : ℚ[X]:=∏ t∈K,(X-C (t:ℚ))
  obtain ⟨c,support,span,hits⟩:=contrast U j (by omega)
  have degree : p.natDegree≤K.card := by
    apply (natDegree_prod_le K (fun t => X-C (t:ℚ))).trans
    simp_rw [natDegree_X_sub_C]; simp
  have cap : K.card≤d-j := few
  refine ⟨_,scale c p (fun A z => (support A z).2) (by omega),?_,?_⟩
  · intro t; by_cases bound : j<L t
    · refine ⟨_,scale c (C (p.eval (t:ℚ))) (fun A z => (support A z).2) (by simp; omega),?_⟩
      intro S _ h; simp [h]
    · refine ⟨fun _ => 0,⟨fun _ => 0,by simp,by simp⟩,?_⟩
      intro S sub size; by_cases z:value c S=0; · simp [z]
      obtain ⟨lo,hi⟩:=span S sub z; have mem : t∈K := by simp [K]; omega
      have vanish : p.eval (t:ℚ)=0 := by
        dsimp only [p]; rw [eval_prod]; apply prod_eq_zero mem; simp
      simp [size,vanish]
  · have len : K.card<(Icc j (U.card-j)).card := by rw [Nat.card_Icc]; omega
    obtain ⟨t,bounds,miss⟩:=exists_mem_notMem_of_card_lt_card len; obtain ⟨lo,hi⟩:=mem_Icc.mp bounds
    obtain ⟨S,sub,size,hit⟩:=hits t lo (by omega)
    refine ⟨S,sub,mul_ne_zero hit ?_⟩; rw [size]; dsimp only [p]; rw [eval_prod,prod_ne_zero_iff]
    intro k mem; simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
    exact fun e => miss ((Nat.cast_injective (R:=ℚ) e) ▸ mem)

end SliceCalibration
