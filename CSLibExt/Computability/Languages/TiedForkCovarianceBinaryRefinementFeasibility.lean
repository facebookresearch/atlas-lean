/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Which refinements of a tied rank-covariance region support real fork coins? -/

@[expose] public section
namespace TiedForks
variable {I : Type*}

/-- **A refinement joins named lower blocks two at a time.**
Leaves stand for fixed lower parse blocks, not necessarily individual terminals. Each fork
has two children. The order of presentation can vary; block identities and their leaf masses
are supplied separately from the bracketing.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary syntax. The refinement syntax is local. Defined here. -/
inductive Tree (I : Type*) | tip (i : I) | fork (a b : Tree I)
open TiedForks.Tree

/-- **The fringe records the lower blocks surviving the refinement.**
A leaf contributes its name; the left list precedes the right list at a fork. Comparing
permutations of these lists fixes the underlying blocks and allows a different binary topology.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered leaf yields. The block inventory is local. Defined here. -/
def fringe : Tree I → List I | tip i => [i] | fork a b => fringe a ++ fringe b

private def mass (w : I → ℕ) (t : Tree I) := ((fringe t).map w).sum
private def limit (x y : ℕ) : ℝ := (x : ℝ) * y * (x + y)
private def safe (w : I → ℕ) (z : ℝ) : Tree I → Prop
  | tip _ => True
  | fork a b => safe w z a ∧ safe w z b ∧ z ≤ limit (mass w a) (mass w b)

/-- **The new forks in a refinement are read before their two child subtrees.**
Each node, including each named lower block, is listed. A constraint on internal forks alone
therefore applies precisely at nodes that have two children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary subtrees. The node inventory is local. Defined here. -/
def nodes : Tree I → List (Tree I)
  | tip i => [tip i]
  | fork a b => fork a b :: (nodes a ++ nodes b)

/-- **A physical tied fork has one common covariance eigenvalue and a genuine coin bias.**
Each lower block $i$ carries a natural-number mass $w_i$ (its number of leaves). One function
$p$ must give every new binary fork a real bias between zero and one with
$p(1-p)\,A\,B\,(A+B)$ equal to the supplied eigenvalue $v$, where $A$ and $B$ are the sums
of $w$ over the two children's fringes. The lower blocks themselves are not retested.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The local tied-block coin constraint is local. Defined here. -/
def physical (w : I → ℕ) (v : ℝ) (t : Tree I) : Prop :=
  let weight:=fun u : Tree I => ((fringe u).map w).sum
  ∃ p : Tree I → ℝ, ∀ a b, (fork a b) ∈ nodes t → 0 ≤ p (fork a b) ∧ p (fork a b) ≤ 1 ∧
      p (fork a b) * (1 - p (fork a b)) * (weight a) * (weight b) * (weight a + weight b : ℕ) = v

private theorem factor {w : I → ℕ} (pos : ∀ i, 0 < w i) (t : Tree I) : 0 < mass w t := by
  induction t with
  | tip i => simpa [mass,fringe] using pos i
  | fork a b ih jh =>
    dsimp only [mass,fringe] at *; simp only [List.map_append,List.sum_append]; omega

private theorem bounds (w : I → ℕ) (z : ℝ) (t : Tree I) : safe w z t ↔
    ∀ a b, fork a b ∈ nodes t → z ≤ limit (mass w a) (mass w b) := by
  induction t with
  | tip i => simp [safe,nodes]
  | fork a b ia ib => simp only [safe,nodes,List.mem_cons,List.mem_append,ia,ib]; grind

private theorem coins (w : I → ℕ) (pos : ∀ i, 0 < w i) (v : ℝ) (non : 0 ≤ v) (t : Tree I) :
    physical w v t ↔ safe w (4 * v) t := by
  rw [bounds]; change (∃ p : Tree I → ℝ, ∀ a b, fork a b ∈ nodes t → _) ↔ _
  constructor
  · rintro ⟨p,ok⟩ a b mem; obtain ⟨_,_,eq⟩:=ok a b mem
    let q:=p (fork a b); let M:=limit (mass w a) (mass w b)
    have positive : 0 < M := by
      dsimp [M,limit]; have x:=factor pos a; have y:=factor pos b; positivity
    have bill : q * (1 - q) * M = v := by dsimp [q,M,limit,mass]; push_cast at *; linarith only [eq]
    nlinarith only [mul_nonneg (sq_nonneg (2 * q - 1)) positive.le,bill]
  · intro cap; let make:=fun a b => (1 - Real.sqrt (1 - 4 * v / limit (mass w a) (mass w b))) / 2
    let p : Tree I → ℝ | tip _ => 0 | fork a b => make a b
    refine ⟨p,?_⟩; intro a b mem; have hi:=cap a b mem
    let M:=limit (mass w a) (mass w b)
    have positive : 0 < M := by
      dsimp [M,limit]; have x:=factor pos a; have y:=factor pos b; positivity
    have le : 4 * v / M ≤ 1 := (div_le_one positive).mpr hi
    have ge : 0 ≤ 4 * v / M := div_nonneg (by positivity) positive.le
    have sq:=Real.sq_sqrt (show 0 ≤ 1 - 4 * v / M by linarith)
    have nz:=Real.sqrt_nonneg (1 - 4 * v / M)
    have capS : Real.sqrt (1 - 4 * v / M) ≤ 1 := by nlinarith
    change 0 ≤ (1 - Real.sqrt (1 - 4 * v / M)) / 2 ∧ (1 - Real.sqrt (1 - 4 * v / M)) / 2 ≤ 1 ∧ _
    refine ⟨by linarith,by linarith,?_⟩
    have eq : make a b * (1 - make a b) * M = v := by
      change (1 - Real.sqrt (1 - 4 * v / M)) / 2 * (1 - (1 - Real.sqrt (1 - 4 * v / M)) / 2) * M = v
      have cancel:=div_mul_cancel₀ (4 * v) positive.ne'; nlinarith only [congrArg (· * M) sq,cancel]
    change make a b * (1 - make a b) * (mass w a) * (mass w b) * (mass w a + mass w b : ℕ) = v
    rw [Nat.cast_add]; dsimp only [M,limit] at eq; linarith only [eq]

/-- **Fork capacities test whether a proposed tied refinement can actually be oriented.**
Give each lower block a positive integer mass and prescribe one nonnegative tied eigenvalue.
On a fixed binary refinement, real coin biases exist for all its forks if and only if four
times the eigenvalue never exceeds the two child masses multiplied by their sum. The lower
blocks have no new orientation to fit.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary trees. The physical tied-fork test is local. Proved here. -/
theorem forkCaps (w : I → ℕ) (pos : ∀ i, 0 < w i) (v : ℝ) (non : 0 ≤ v) (t : Tree I) :
    physical w v t ↔ ∀ a b, fork a b ∈ nodes t →
      let A := ((fringe a).map w).sum; let B := ((fringe b).map w).sum
      4 * v ≤ (A : ℝ) * B * (A + B) := (coins w pos v non t).trans (bounds ..)

/-- **Descending comb merges give a single candidate topology at every tied level.**
Starting with a fixed tree, append the listed blocks one at a time as right children of a
new root. When started at a largest block and supplied the remainder in descending mass
order this is the canonical candidate. Equal masses may be placed in either order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies successive forks. The candidate refinement is local. Defined here. -/
def comb (t : Tree I) : List I → Tree I | [] => t | i::s => comb (fork t (tip i)) s

private def heavy (w : I → ℕ) (c : ℕ) (l : List I) :=
  (l.map (fun i => if c < w i then w i else 0)).sum
private theorem upper (w : I → ℕ) (z : ℝ) (c : ℕ) (t : Tree I) (ok : safe w z t)
    (has : ∃ i ∈ fringe t, w i ≤ c) :
    (∃ i, t = tip i ∧ w i ≤ c) ∨ z ≤ limit c (max c (heavy w c (fringe t))) := by
  have grow {a b x y : ℕ} (u : a ≤ x) (v : b ≤ y) : limit a b ≤ limit x y := by
    dsimp [limit]; gcongr
  induction t with
  | tip i => left; simpa [fringe] using has
  | fork a b ia ib =>
    right; obtain ⟨oa,ob,cost⟩:=ok
    let x:=heavy w c (fringe a); let y:=heavy w c (fringe b)
    have h : heavy w c (fringe (fork a b)) = x + y := by simp [fringe,heavy,x,y]
    rw [h]; let M:=max c (x + y)
    have absent {s : Tree I} (no : ¬∃ i ∈ fringe s, w i ≤ c) : mass w s = heavy w c (fringe s) := by
      dsimp only [mass,heavy]; congr 1; apply List.map_congr_left; intro i hi
      have lt : c < w i := by by_contra! ne; exact no ⟨i,hi,ne⟩
      simp [lt]
    by_cases sa : ∃ i ∈ fringe a, w i ≤ c
    · rcases ia oa sa with ⟨i,rfl,ic⟩|yes
      · have sm : mass w (tip i) ≤ c := by simpa [mass,fringe] using ic
        by_cases sb : ∃ j ∈ fringe b, w j ≤ c
        · rcases ib ob sb with ⟨j,rfl,jc⟩|yes
          · have le:=jc.trans (le_max_left c (x+y))
            exact cost.trans (grow sm (by simpa [mass,fringe] using le))
          · exact yes.trans (grow le_rfl (by omega))
        · exact cost.trans (grow sm (by have eq:=absent sb; change mass w b ≤ max c (x + y); omega))
      · exact yes.trans (grow le_rfl (by omega))
    · have sb : ∃ i ∈ fringe b, w i ≤ c := by grind [fringe]
      rcases ib ob sb with ⟨j,rfl,jc⟩|yes
      · have sm : mass w (tip j) ≤ c := by simpa [mass,fringe] using jc
        have u : mass w a ≤ max c (x + y) := by have eq:=absent sa; omega
        have flip : limit (mass w a) (mass w (tip j)) = limit (mass w (tip j)) (mass w a) := by
          simp [limit]; ring
        exact (flip ▸ cost).trans (grow sm u)
      · exact yes.trans (grow le_rfl (by omega))

private theorem build (w : I → ℕ) (z : ℝ) (t : Tree I) (l : List I) (ok : safe w z t)
    (dom : ∀ i ∈ l, w i ≤ mass w t) (sort : l.Pairwise (fun i j => w j ≤ w i))
    (caps : ∀ i ∈ l, z ≤ limit (w i) (max (w i) (mass w t + heavy w (w i) l))) :
    safe w z (comb t l) := by
  induction l generalizing t with
  | nil => exact ok
  | cons i l ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp sort
    have eq : heavy w (w i) (i::l) = 0 := by
      unfold heavy; apply List.sum_eq_zero; intro v hv; obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      have le : w j ≤ w i := by
        rcases List.mem_cons.mp hj with rfl|h <;> first | rfl | exact head _ h
      simp [le.not_gt]
    have mass' : mass w (fork t (tip i)) = mass w t + w i := by simp [mass,fringe]
    have ci:=caps i (by simp); rw [eq,Nat.add_zero,max_eq_right (dom i (by simp))] at ci
    change safe w z (comb (fork t (tip i)) l)
    refine ih (fork t (tip i)) ⟨ok,trivial,by
      simpa [mass,fringe,limit,mul_comm,add_comm,mul_left_comm] using ci⟩ ?_ tail ?_
    · intro j h; rw [mass']; exact (dom j (by simp [h])).trans (by omega)
    · intro j h; have old:=caps j (by simp [h]); apply old.trans
      have delta : mass w t + heavy w (w j) (i::l) ≤ mass w (fork t (tip i)) + heavy w (w j) l := by
        rw [mass']; simp only [heavy,List.map_cons,List.sum_cons]; split_ifs <;> omega
      have high:=max_le_max_left (w j) delta
      dsimp only [limit]; gcongr

/-- **A tied covariance block admits real fork coins exactly when its descending comb does.**
The named lower blocks have positive integer leaf masses. Fix a nonnegative repeated eigenvalue
and a nonempty list of blocks in nonincreasing mass order. Some binary refinement with the
same block inventory, in any order, has biases in the unit interval giving this eigenvalue at
every new fork if and only if the descending comb has such biases. No bound from an untested
topology is needed. This criterion concerns unresolved refinements, not reconstruction from a simple
spectral direction or recovery of unique left and right children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse syntax. The extremal comb criterion is local. Proved here. -/
theorem combTest (w : I → ℕ) (pos : ∀ i, 0 < w i) (v : ℝ) (non : 0 ≤ v) (i : I) (l : List I)
    (sort : (i::l).Pairwise (fun a b => w b ≤ w a)) :
    (∃ t : Tree I, (fringe t).Perm (i::l) ∧ physical w v t) ↔ physical w v (comb (tip i) l) := by
  have inventory (t : Tree I) (s : List I) : fringe (comb t s) = fringe t++s := by
    induction s generalizing t with
    | nil => simp [comb]
    | cons j s ih => simp [comb,ih,fringe,List.append_assoc]
  constructor
  · rintro ⟨t,p,fit⟩; obtain ⟨head,tail⟩:=List.pairwise_cons.mp sort
    apply (coins w pos v non _).mpr
    apply build w (4 * v) (tip i) l trivial (by simpa [mass,fringe] using head) tail
    intro j hj; have h:=(upper w _ (w j) t
      ((coins w pos v non t).mp fit) ⟨j,p.mem_iff.mpr (by simp [hj]),le_rfl⟩)
    rcases h with ⟨a,rfl,_⟩|bound
    · have length:=p.length_eq; simp [fringe] at length; grind
    · have e : heavy w (w j) (fringe t) = heavy w (w j) (i::l) := (p.map _).sum_eq
      rw [e] at bound; apply bound.trans
      have delta : heavy w (w j) (i::l) ≤ mass w (tip i) + heavy w (w j) l := by
        simp only [mass,fringe,heavy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        split_ifs <;> omega
      have high:=max_le_max_left (w j) delta; dsimp only [limit]; gcongr
  · intro f; exact ⟨_,by rw [inventory]; rfl,f⟩


private def raw (w : I → ℕ) (f : I → ℝ) (l : List I) := (l.map (fun i => (w i : ℝ) * f i)).sum
private noncomputable def spread (w : I → ℕ) (f : I → ℝ) (t : Tree I) :=
  raw w (fun i => (f i) ^ 2) (fringe t) - (raw w f (fringe t)) ^ 2 / mass w t

/-- **The block covariance reading adds the independent fork contributions on one leaf score.**
Give every lower block $i$ a natural-number leaf mass $w_i$ and a real score $f_i$, and take
any real-valued function $p$ on trees. A lower block reads $0$. A fork with children $a$ and
$b$ reads the sum of the readings of $a$ and $b$ plus $p(c)\,(1-p(c))\,(Bx-Ay)^2$, where $c$
is the fork itself, $A$ and $B$ are the sums of $w$ over the fringes of $a$ and $b$, and $x$
and $y$ are the sums of $w_i f_i$ over those fringes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The blockwise quadratic reading is local. Defined here. -/
def reading (w : I → ℕ) (f : I → ℝ) (p : Tree I → ℝ) : Tree I → ℝ
  | tip _ => 0
  | fork a b =>
    let A:=((fringe a).map w).sum; let B:=((fringe b).map w).sum
    let x:=((fringe a).map (fun i => (w i : ℝ) * f i)).sum
    let y:=((fringe b).map (fun i => (w i : ℝ) * f i)).sum
    reading w f p a + reading w f p b + p (fork a b) * (1 - p (fork a b)) * (B * x - A * y) ^ 2

private theorem telescope (w : I → ℕ) (pos : ∀ i, 0 < w i) (f : I → ℝ) (v : ℝ) (p : Tree I → ℝ)
    (t : Tree I) (ok : ∀ a b, fork a b ∈ nodes t →
      p (fork a b) * (1 - p (fork a b)) * mass w a * mass w b * (mass w a + mass w b : ℕ) = v) :
    reading w f p t = v * spread w f t := by
  induction t with
  | tip i =>
    have ne : (w i : ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
    simp [reading,spread,raw,fringe,mass]; field_simp; ring_nf; tauto
  | fork a b ia ib =>
    let A:ℝ:=mass w a; let B:ℝ:=mass w b; let X:=raw w f (fringe a); let Y:=raw w f (fringe b)
    have an : 0 < A := by dsimp only [A]; exact_mod_cast factor pos a
    have bn : 0 < B := by dsimp only [B]; exact_mod_cast factor pos b
    have use:=ok a b (by simp [nodes]); rw [Nat.cast_add] at use
    change p (fork a b) * (1 - p (fork a b)) * A * B * (A + B) = v at use
    have left:=ia (fun x y h => ok _ _ (by simp [nodes,h]))
    have right:=ib (fun x y h => ok _ _ (by simp [nodes,h]))
    change reading w f p a + reading w f p b +
      p (fork a b) * (1 - p (fork a b)) * (B * X - A * Y) ^ 2 = _
    rw [left,right]; simp only [spread,raw,fringe,List.map_append,List.sum_append,mass,Nat.cast_add]
    change v * (_ - X ^ 2 / A) + v * (_ - Y ^ 2 / B) +
      p (fork a b) * (1 - p (fork a b)) * (B * X - A * Y) ^ 2=
      v * ((_ + _) - (X + Y) ^ 2 / (A + B))
    rw [←use]; field_simp [an.ne',bn.ne',(add_pos an bn).ne']; ring

/-- **All physically feasible tied refinements give exactly the same entire quadratic reading.**
Fix positive leaf masses $w$, one common tied eigenvalue $v$, and two binary refinements
$t$ and $u$ whose fringes are permutations of each other, both physical for $w$ and $v$.
Then there are bias assignments $p$ and $q$, in the unit interval at every fork of $t$ and of
$u$ respectively, such that for every blockwise real score $f$ the readings of $t$ under $p$
and of $u$ under $q$ agree and equal $v\,(\sum_i w_i f_i^2-(\sum_i w_i f_i)^2/\sum_i w_i)$,
with sums over the entries of the fringe of $t$. The choices are fixed before the score is
supplied.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary branching. The tied-block covariance equivalence is local. Proved here. -/
theorem indistinguishable (w : I → ℕ) (pos : ∀ i, 0 < w i) (v : ℝ) (t u : Tree I)
    (perm : (fringe t).Perm (fringe u)) (fit : physical w v t) (fit' : physical w v u) :
    ∃ p q : Tree I → ℝ,
      (∀ a b, fork a b ∈ nodes t → 0 ≤ p (fork a b) ∧ p (fork a b) ≤ 1) ∧
      (∀ a b, fork a b ∈ nodes u → 0 ≤ q (fork a b) ∧ q (fork a b) ≤ 1) ∧
      ∀ f, reading w f p t = reading w f q u ∧ reading w f p t = v*
        (((fringe t).map (fun i => (w i : ℝ) * (f i) ^ 2)).sum -
          (((fringe t).map (fun i => (w i : ℝ) * f i)).sum) ^ 2 /
            (((fringe t).map w).sum : ℕ)) := by
  obtain ⟨p,h⟩:=fit; obtain ⟨q,k⟩:=fit'
  refine ⟨p,q,fun a b m => ⟨(h a b m).1,(h a b m).2.1⟩,fun a b m => ⟨(k a b m).1,(k a b m).2.1⟩,?_⟩
  intro f; have a:=telescope w pos f v p t (fun a b m => (h a b m).2.2)
  have b:=telescope w pos f v q u (fun a b m => (k a b m).2.2)
  have eq : spread w f t = spread w f u := by
    unfold spread raw mass; rw [(perm.map _).sum_eq,(perm.map _).sum_eq,(perm.map _).sum_eq]
  exact ⟨a.trans ((congrArg (v*·) eq).trans b.symm),a⟩

end TiedForks
