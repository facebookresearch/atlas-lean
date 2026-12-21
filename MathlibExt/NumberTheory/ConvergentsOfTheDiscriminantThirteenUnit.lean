/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinThirteen
/-- The number $\alpha=(1+\sqrt{13})/2$. -/
public noncomputable def alpha : ℝ := (1+Real.sqrt 13)/2
/-- The number $\alpha+1$. -/
public noncomputable def tail : ℝ := alpha+1
/-- The map $(p,q)\mapsto(2p+3q,p+q)$ on pairs in a commutative ring. -/
public def step {A : Type*} [CommRing A] (v : A × A) : A×A := (2 * v.1 + 3 * v.2, v.1 + v.2)
/-- The quadratic form $p^2-pq-3q^2$ on pairs in a commutative ring. -/
public def qnorm {A : Type*} [CommRing A] (v : A × A) := v.1 ^ 2 - v.1 * v.2 - 3 * v.2 ^ 2
/-- `powers j` is the $j$-th iterate of `step` at $(1,0)$ over the integers. -/
public def powers (j : ℕ) : ℤ×ℤ := step^[j] (1,0)
/-- The recurrence $x_0=(1,0)$, $x_1=(2,1)$, $x_{j+2}=3x_{j+1}+x_j$, taken coordinatewise. -/
public def dataQ : ℕ → ℤ×ℤ
  | 0 => (1,0)
  | 1 => (2,1)
  | j+2 => (3*(dataQ (j+1)).1+(dataQ j).1,3*(dataQ (j+1)).2+(dataQ j).2)
private lemma rec (j : ℕ) : powers (j+1)=step (powers j) := Function.iterate_succ_apply' ..
private lemma converg (j : ℕ) : powers j=dataQ j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more j h g => rw [dataQ,←h,←g,rec (j+1),rec j]; unfold step; ext <;> dsimp <;> ring
private lemma pos (j : ℕ) : 0<(powers j).1 ∧ 0≤(powers j).2 := by
  induction j with
  | zero => decide
  | succ j h => rw [rec]; dsimp [step]; omega
private lemma negNorm {A : Type*} [CommRing A] (v : A × A) : qnorm (step v) = -qnorm v := by
  simp [step,qnorm]; ring
private lemma normPow (j : ℕ) : qnorm (powers j)=(-1:ℤ)^j := by
  induction j with
  | zero => rfl
  | succ j h => rw [rec,negNorm,h,pow_succ]; ring
private lemma strictly : StrictMono (fun j => (powers j).1) := by
  apply strictMono_nat_of_lt_succ; intro n; rw [rec]; dsimp [step]; have := pos n; omega
private lemma surj (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b)
    (hn : qnorm (a, b) = 1 ∨ qnorm (a, b) = -1) : ∃ j,
    powers j=(a,b) := by
  by_cases e:b=0
  · subst b
    change a^2-a*0-3*0^2=1 ∨ a^2-a*0-3*0^2= -1 at hn
    have e : a=1 := by rcases hn with h|h <;> nlinarith [sq_nonneg (a-1)]
    exact ⟨0,by rw [e]; rfl⟩
  have hpos:0<b := by omega
  have h1:2*b≤a := by
    by_contra! h; have h':a≤2*b-1 := by omega
    have w:0≤(2*b-1-a)*(a+b) := mul_nonneg (by omega) (by omega)
    rcases hn with z|z <;> dsimp [qnorm] at z <;> nlinarith [sq_nonneg b]
  have h2:a<3*b := by
    by_contra! h; have w:=mul_nonneg (show 0≤a-3*b by omega) (show 0≤a+2*b by omega)
    rcases hn with z|z <;> dsimp [qnorm] at z <;> nlinarith [show 1≤b*b by nlinarith]
  have old:qnorm (3*b-a,a-2*b)= -qnorm (a,b) := by unfold qnorm; dsimp; ring
  have ok:qnorm (3*b-a,a-2*b)=1 ∨ qnorm (3*b-a,a-2*b)= -1 := by
    rw [old]; rcases hn with z|z <;> simp [z]
  obtain ⟨j,hj⟩:=surj (3*b-a) (a-2*b) (by omega) (by omega) ok
  refine ⟨j+1,?_⟩; rw [rec,hj]; ext <;> dsimp [step] <;> ring
termination_by a.toNat
decreasing_by omega
/-- The modulus $2^{k+1}$ for `k : Fin 7`, that is, $2,4,\ldots,128$. -/
@[expose] public def level (k : Fin 7) := 2^(k.val+1)
/-- The period $3\cdot2^k$ for `k : Fin 7`. -/
public def per (k : Fin 7) := 3*2^k.val
private instance nonzero (k : Fin 7) : NeZero (level k) := ⟨by unfold level; positivity⟩
/-- The ring `ZMod (level k)` of integers modulo $2^{k+1}$. -/
public abbrev RingK (k : Fin 7) := ZMod (level k)
/-- Reduction of an integer pair modulo `level k`. -/
public def reduce (k : Fin 7) (v : ℤ × ℤ) : RingK k×RingK k := (v.1, v.2)
private def powR (k : Fin 7) : ℕ → RingK k×RingK k
  | 0 => (1,0)
  | j+1 => step (powR k j)
private lemma reduceEq (k : Fin 7) (j : ℕ) : reduce k (powers j)=powR k j := by
  induction j with
  | zero => simp [reduce,powers,powR]
  | succ j h => rw [rec,powR,←h]; ext <;> simp [reduce,step]
private lemma cycle (k : Fin 7) (j : ℕ) : powR k j=powR k (j%per k) := by
  have ret:=(by decide +kernel : ∀ k:Fin 7,powR k (per k)=(1,0)) k
  have hp:0<per k := by unfold per; positivity
  by_cases low:j<per k
  · rw [Nat.mod_eq_of_lt low]
  · have h (t:ℕ) : powR k (per k+t)=powR k t := by induction t with
                                                        | zero => simpa [powR] using ret
                                                        | succ t ih => rw [Nat.add_succ,powR,
                                                          powR,ih]
    have e:j=per k+(j-per k) := by omega
    calc powR k j=powR k (j-per k) := by conv_lhs => rw [e,h]
         _ = powR k ((j-per k)%per k) := cycle k _
         _ = powR k (j%per k) := by conv_rhs => rw [e,Nat.add_mod_left]
termination_by j
decreasing_by omega
/-- `at128 false j` is the $j$-th iterate of `step` at $(1,0)$ computed in `ZMod 128`, and
`at128 true j` is its negative. -/
public def at128 (neg : Bool) (j : Fin 192) : ZMod 128 × ZMod 128 := let v:=powR 6 j.val
  if neg then (-v.1,-v.2) else v
private def row0 : List (ℕ×ℕ) := []
private def row1 : List (ℕ×ℕ) := [(0,0),(85,374),(86,375),(127,383)]
private def row2 : List (ℕ×ℕ) := [(1,1),(25,13),(113,25),(9,37),(97,49),(121,61),(81,73),(105,
    85),(65,97),(89,109),(49,121),(73,133),(33,145),(57,157),(17,169),(41,181)]
private def row3 : List (ℕ×ℕ) := [(74,69),(103,80),(53,113),(24,294)]
private def row4 : List (ℕ×ℕ) := [(61,94),(125,190),(23,280),(87,376)]
private def row5 : List (ℕ×ℕ) := [(120,66),(19,197),(49,308),(22,369)]
private def row6 : List (ℕ×ℕ) := []
private def row7 : List (ℕ×ℕ) := [(3,2),(74,27),(9,155),(80,372)]
private def row8 : List (ℕ×ℕ) := []
private def row9 : List (ℕ×ℕ) := [(80,108),(118,243),(45,266),(7,323)]
private def row10 : List (ℕ×ℕ) := []
private def row11 : List (ℕ×ℕ) := [(42,57),(125,125),(127,140),(40,234)]
private def row12 : List (ℕ×ℕ) := [(1,52),(65,148),(59,226),(123,322)]
private def row13 : List (ℕ×ℕ) := [(8,126),(73,248),(91,377),(118,381)]
private def row14 : List (ℕ×ℕ) := [(99,211),(51,235),(3,259),(83,283),(35,307),(115,331),(67,
    355),(19,379)]
private def row15 : List (ℕ×ℕ) := [(17,23),(91,110),(106,159),(32,264)]
private def row16 : List (ℕ×ℕ) := []
private def row17 : List (ℕ×ℕ) := [(32,120),(22,207),(5,254),(15,359)]
private def row18 : List (ℕ×ℕ) := []
private def row19 : List (ℕ×ℕ) := [(69,41),(23,104),(10,141),(56,270)]
private def row20 : List (ℕ×ℕ) := [(53,58),(117,154),(47,220),(111,316)]
private def row21 : List (ℕ×ℕ) := [(24,90),(35,269),(97,284),(86,297)]
private def row22 : List (ℕ×ℕ) := []
private def row23 : List (ℕ×ℕ) := [(10,3),(51,122),(25,179),(112,252)]
private def row24 : List (ℕ×ℕ) := []
private def row25 : List (ℕ×ℕ) := [(112,36),(54,267),(23,299),(93,338)]
private def row26 : List (ℕ×ℕ) := []
private def row27 : List (ℕ×ℕ) := [(13,53),(106,129),(47,164),(72,210)]
private def row28 : List (ℕ×ℕ) := [(89,16),(25,112),(51,262),(115,358)]
private def row29 : List (ℕ×ℕ) := [(40,150),(121,224),(107,257),(54,309)]
private def row30 : List (ℕ×ℕ) := []
private def row31 : List (ℕ×ℕ) := [(11,38),(33,47),(42,135),(64,336)]
private def row32 : List (ℕ×ℕ) := []
private def row33 : List (ℕ×ℕ) := [(64,48),(86,231),(53,326),(31,335)]
private def row34 : List (ℕ×ℕ) := []
private def row35 : List (ℕ×ℕ) := [(74,21),(71,128),(85,161),(88,246)]
private def row36 : List (ℕ×ℕ) := [(109,22),(45,118),(71,256),(7,352)]
private def row37 : List (ℕ×ℕ) := [(56,114),(22,225),(17,260),(51,341)]
private def row38 : List (ℕ×ℕ) := []
private def row39 : List (ℕ×ℕ) := [(41,11),(99,50),(74,171),(16,324)]
private def row40 : List (ℕ×ℕ) := []
private def row41 : List (ℕ×ℕ) := [(16,156),(13,218),(39,275),(118,291)]
private def row42 : List (ℕ×ℕ) := []
private def row43 : List (ℕ×ℕ) := [(42,9),(29,173),(95,188),(104,378)]
private def row44 : List (ℕ×ℕ) := [(49,76),(113,172),(43,202),(107,298)]
private def row45 : List (ℕ×ℕ) := [(72,174),(41,200),(118,237),(123,329)]
private def row46 : List (ℕ×ℕ) := []
private def row47 : List (ℕ×ℕ) := [(49,71),(106,111),(59,158),(96,216)]
private def row48 : List (ℕ×ℕ) := []
private def row49 : List (ℕ×ℕ) := [(96,168),(101,206),(22,255),(47,311)]
private def row50 : List (ℕ×ℕ) := [(37,7),(85,31),(5,55),(53,79),(101,103),(21,127),(69,151),
    (117,175)]
private def row51 : List (ℕ×ℕ) := [(101,89),(10,93),(119,152),(120,222)]
private def row52 : List (ℕ×ℕ) := [(37,82),(101,178),(95,196),(31,292)]
private def row53 : List (ℕ×ℕ) := [(88,138),(67,221),(65,236),(86,345)]
private def row54 : List (ℕ×ℕ) := []
private def row55 : List (ℕ×ℕ) := [(57,35),(10,147),(19,170),(48,204)]
private def row56 : List (ℕ×ℕ) := []
private def row57 : List (ℕ×ℕ) := [(48,84),(55,251),(61,290),(54,315)]
private def row58 : List (ℕ×ℕ) := []
private def row59 : List (ℕ×ℕ) := [(15,20),(106,81),(45,101),(8,354)]
private def row60 : List (ℕ×ℕ) := [(9,40),(73,136),(35,238),(99,334)]
private def row61 : List (ℕ×ℕ) := [(104,6),(11,209),(54,357),(89,368)]
private def row62 : List (ℕ×ℕ) := []
private def row63 : List (ℕ×ℕ) := [(107,86),(42,87),(65,95),(0,288)]
private def row64 : List (ℕ×ℕ) := []
private def row65 : List (ℕ×ℕ) := [(0,96),(21,278),(86,279),(63,287)]
private def row66 : List (ℕ×ℕ) := []
private def row67 : List (ℕ×ℕ) := [(117,17),(74,165),(39,176),(24,198)]
private def row68 : List (ℕ×ℕ) := [(93,46),(29,142),(119,232),(55,328)]
private def row69 : List (ℕ×ℕ) := [(120,162),(113,212),(22,273),(83,293)]
private def row70 : List (ℕ×ℕ) := []
private def row71 : List (ℕ×ℕ) := [(73,59),(67,98),(74,123),(80,276)]
private def row72 : List (ℕ×ℕ) := []
private def row73 : List (ℕ×ℕ) := [(80,12),(71,227),(118,339),(109,362)]
private def row74 : List (ℕ×ℕ) := []
private def row75 : List (ℕ×ℕ) := [(61,29),(63,44),(42,153),(40,330)]
private def row76 : List (ℕ×ℕ) := [(33,4),(97,100),(91,274),(27,370)]
private def row77 : List (ℕ×ℕ) := [(8,30),(27,281),(118,285),(9,344)]
private def row78 : List (ℕ×ℕ) := [(91,199),(43,223),(123,247),(75,271),(27,295),(107,319),
    (59,343),(11,367)]
private def row79 : List (ℕ×ℕ) := [(27,14),(106,63),(81,119),(32,360)]
private def row80 : List (ℕ×ℕ) := []
private def row81 : List (ℕ×ℕ) := [(32,24),(79,263),(22,303),(69,350)]
private def row82 : List (ℕ×ℕ) := []
private def row83 : List (ℕ×ℕ) := [(87,8),(10,45),(5,137),(56,366)]
private def row84 : List (ℕ×ℕ) := [(85,10),(21,106),(79,268),(15,364)]
private def row85 : List (ℕ×ℕ) := [(24,186),(86,201),(99,365),(33,380)]
private def row86 : List (ℕ×ℕ) := []
private def row87 : List (ℕ×ℕ) := [(115,26),(89,83),(10,99),(112,348)]
private def row88 : List (ℕ×ℕ) := []
private def row89 : List (ℕ×ℕ) := [(112,132),(87,203),(29,242),(54,363)]
private def row90 : List (ℕ×ℕ) := []
private def row91 : List (ℕ×ℕ) := [(106,33),(111,68),(77,149),(72,306)]
private def row92 : List (ℕ×ℕ) := [(57,64),(121,160),(19,214),(83,310)]
private def row93 : List (ℕ×ℕ) := [(40,54),(54,213),(57,320),(43,353)]
private def row94 : List (ℕ×ℕ) := []
private def row95 : List (ℕ×ℕ) := [(42,39),(75,134),(97,143),(64,240)]
private def row96 : List (ℕ×ℕ) := []
private def row97 : List (ℕ×ℕ) := [(64,144),(117,230),(95,239),(86,327)]
private def row98 : List (ℕ×ℕ) := []
private def row99 : List (ℕ×ℕ) := [(7,32),(21,65),(74,117),(88,342)]
private def row100 : List (ℕ×ℕ) := [(77,70),(13,166),(39,208),(103,304)]
private def row101 : List (ℕ×ℕ) := [(56,18),(115,245),(22,321),(81,356)]
private def row102 : List (ℕ×ℕ) := []
private def row103 : List (ℕ×ℕ) := [(74,75),(105,107),(35,146),(16,228)]
private def row104 : List (ℕ×ℕ) := []
private def row105 : List (ℕ×ℕ) := [(16,60),(118,195),(77,314),(103,371)]
private def row106 : List (ℕ×ℕ) := []
private def row107 : List (ℕ×ℕ) := [(93,77),(31,92),(42,105),(104,282)]
private def row108 : List (ℕ×ℕ) := [(81,28),(17,124),(75,250),(11,346)]
private def row109 : List (ℕ×ℕ) := [(72,78),(59,233),(105,296),(118,333)]
private def row110 : List (ℕ×ℕ) := []
private def row111 : List (ℕ×ℕ) := [(106,15),(123,62),(113,167),(96,312)]
private def row112 : List (ℕ×ℕ) := []
private def row113 : List (ℕ×ℕ) := [(96,72),(111,215),(37,302),(22,351)]
private def row114 : List (ℕ×ℕ) := [(29,19),(77,43),(125,67),(45,91),(93,115),(13,139),(61,
    163),(109,187)]
private def row115 : List (ℕ×ℕ) := [(55,56),(37,185),(10,189),(120,318)]
private def row116 : List (ℕ×ℕ) := [(69,34),(5,130),(127,244),(63,340)]
private def row117 : List (ℕ×ℕ) := [(88,42),(86,249),(3,317),(1,332)]
private def row118 : List (ℕ×ℕ) := []
private def row119 : List (ℕ×ℕ) := [(10,51),(83,74),(121,131),(48,300)]
private def row120 : List (ℕ×ℕ) := []
private def row121 : List (ℕ×ℕ) := [(48,180),(125,194),(54,219),(119,347)]
private def row122 : List (ℕ×ℕ) := []
private def row123 : List (ℕ×ℕ) := [(109,5),(79,116),(106,177),(8,258)]
private def row124 : List (ℕ×ℕ) := [(105,88),(41,184),(67,286),(3,382)]
private def row125 : List (ℕ×ℕ) := [(104,102),(54,261),(25,272),(75,305)]
private def row126 : List (ℕ×ℕ) := [(127,193),(103,205),(15,217),(119,229),(31,241),(7,253),
    (47,265),(23,277),(63,289),(39,301),(79,313),(55,325),(95,337),(71,349),(111,361),(87,373)]
private def row127 : List (ℕ×ℕ) := [(43,182),(42,183),(1,191),(0,192)]
private def lookup (v : ZMod 128 × ZMod 128) :=
    let l:=(#[row0, row1, row2, row3, row4, row5, row6, row7,
    row8,row9,row10,row11,row12,row13,row14,row15,
    row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,
    row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,
    row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,
    row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,
    row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,
    row86,row87,row88,row89,row90,row91,row92,row93,row94,row95,row96,row97,row98,row99,
    row100,row101,row102,row103,row104,row105,row106,row107,row108,row109,row110,row111,
    row112,row113,row114,row115,row116,row117,row118,row119,row120,row121,row122,row123,
    row124,row125,row126,row127]:Array (List (ℕ×ℕ)))[v.1.val]!
  (l.lookup v.2.val).getD 0
private lemma period128 (v : ZMod 128 × ZMod 128) :
    (qnorm v = 1 ∨ qnorm v = -1) ↔ ∃! w:Bool×Fin 192,
    at128 w.1 w.2=v := by
  constructor
  · intro h; let z:=lookup v; let w:Bool×Fin 192:=(decide (192≤z),Fin.ofNat 192 z)
    have eq : at128 w.1 w.2=v := (by decide +kernel : ∀ (a b:ZMod 128),let v:=(a,b);let z:=lookup v
      (qnorm v=1 ∨ qnorm v= -1) → at128 (decide (192≤z)) (Fin.ofNat 192 z)=v) v.1 v.2 h
    refine ⟨w,eq,?_⟩; rintro ⟨ng,j⟩ rfl
    have en:= (by decide +kernel : ∀ (ng:Bool) (j:Fin 192),lookup (at128 ng j)=(if ng then
      192 else 0)+j.val) ng j
    change (ng,j)=(decide (192≤lookup (at128 ng j)),Fin.ofNat 192 (lookup (at128 ng j)))
    rw [en]; exact (by decide +kernel : ∀ (ng:Bool) (j:Fin 192),let n:=(if ng then 192 else 0)+j.val
      (ng,j)=(decide (192≤n),Fin.ofNat 192 n)) ng j
  · rintro ⟨⟨ng,j⟩,rfl,_⟩
    exact (by decide +kernel : ∀ (ng:Bool) (j:Fin 192),qnorm (at128 ng j)=1 ∨ qnorm
      (at128 ng j)= -1) ng j
private lemma digits : ⌊alpha⌋=2 ∧ ⌊tail⌋=3 ∧ (alpha-2)⁻¹=tail ∧ (tail-3)⁻¹=tail := by
  have sq:=Real.sq_sqrt (by norm_num : (0:ℝ)≤13); have pos:=Real.sqrt_nonneg (13:ℝ)
  have lo : 3<Real.sqrt 13 := by nlinarith
  have hi : Real.sqrt 13<4 := by nlinarith
  have h0 : alpha-2≠0 := by unfold alpha; linarith
  have e : (alpha-2)*tail=1 := by unfold tail alpha; nlinarith
  have he : (alpha-2)⁻¹=tail := by field_simp [h0]; linarith [mul_comm tail (alpha-2)]
  refine ⟨Int.floor_eq_iff.mpr ⟨?_,?_⟩,Int.floor_eq_iff.mpr ⟨?_,?_⟩,he,?_⟩
  · dsimp [alpha]; push_cast; linarith
  · dsimp [alpha]; push_cast; linarith
  · dsimp [tail,alpha]; push_cast; linarith
  · dsimp [tail,alpha]; push_cast; linarith
  · rw [show tail-3=alpha-2 by unfold tail; ring]; exact he
end SteinThirteen
open SteinThirteen

/-- **Convergents at discriminant thirteen and two dyadic norm cycles.**
The continued fraction of $\alpha=(1+\sqrt{13})/2$ is $[2;\overline{3}]$. From
$(p_0,q_0)=(1,0)$ set $(p_{j+1},q_{j+1})=(2p_j+3q_j,p_j+q_j)$. For $j\ge1$ these
are the convergent coordinates. The pairs $p>0$, $q\ge0$ with $p^2-pq-3q^2=\pm1$
are precisely $(p_j,q_j)$ without repetition, of norm $(-1)^j$. Modulo $2^k$ for
$1\le k\le7$, the joint period is exactly $3\cdot2^{k-1}$. At modulus 128, the 384
solutions of the two norm congruences are two disjoint opposite cycles of length 192.
The norm classifications refine the continued-fraction evaluation.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*, version of January 23, 2017,
[Exercise 5.4, p. 121](https://wstein.org/ent/ent.pdf#page=128). -/
public theorem convergents_at_discriminant_thirteen_and_two_dyadic_norm_cycles :
    (⌊alpha⌋=2 ∧ ⌊tail⌋=3 ∧ (alpha-2)⁻¹=tail ∧ (tail-3)⁻¹=tail) ∧
    (∀ j:ℕ,powers j=dataQ j ∧ qnorm (powers j)=(-1:ℤ)^j) ∧
    (∀ a b:ℤ,0<a → 0≤b → ((qnorm (a,b)=1 ∨ qnorm (a,b)= -1) ↔ ∃! j,powers j=(a,b))) ∧
    (∀ (k:Fin 7) (j:ℕ),reduce k (powers j)=(1,0) ↔ per k∣j) ∧
    (∀ v:ZMod 128×ZMod 128,(qnorm v=1 ∨ qnorm v= -1) ↔ ∃! w:Bool×Fin 192,at128 w.1 w.2=v) := by
  refine ⟨digits,fun j => ⟨converg j,normPow j⟩,?_,?_,period128⟩
  · intro a b ha hb; constructor
    · intro h; obtain ⟨j,hj⟩:=surj a b ha hb h
      exact ⟨j,hj,fun i e => strictly.injective (congrArg Prod.fst (e.trans hj.symm))⟩
    · rintro ⟨j,hj,_⟩; rw [←hj,normPow]; exact neg_one_pow_eq_or ..
  · intro k j; rw [reduceEq,cycle,Nat.dvd_iff_mod_eq_zero]; have hp:0<per k := by
      unfold per; positivity
    exact (by decide +kernel : ∀ (k:Fin 7) (j:Fin (per k)),powR k j.val=(1,0) ↔ j.val=0) k
      ⟨j%per k,Nat.mod_lt _ hp⟩
end MetaMathlibExt
