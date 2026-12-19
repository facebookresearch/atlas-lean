/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Read-once gate responses with private input gains

In the intended reading, a `Circuit` is an alternating read-once AND/OR circuit whose leaves
have private signed input gains, and `data g` records the normalized first and four-corner
mixed intervention readings at the root, with output gain $g$. In `fourRead`, $a,b$ and $c,d$
play the forced responses of selected leaves in two separate children of a fork, $x,y$ their
mixing coordinates, $m,n$ their gains, and $l$ the sibling levels of the fork's ancestors.
The link between `data` and readings of a circuit with forced leaves is not formalized in this
module: the theorems below are about the tree `data g t` as defined.
-/

@[expose] public section
namespace GateReadouts

/-- **A binary tree with two rational parameters at each leaf.**
A circuit is either a leaf `tip p m`, holding two arbitrary rationals $p$ and $m$, or a gate
with a left and a right subcircuit. The probability reading applies under `live` ($0<p<1$
and $m\ne0$): the root is an AND gate, gate types alternate with depth, $p$ is the leaf's
favorable probability (success for AND, failure for OR, with a leaf's convention fixed by its
depth), $m$ is its signed meter gain, children are disjoint independent inputs, and leaves
are distinguished by position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The favorable probability convention is
local. Defined here. -/
inductive Circuit where | tip (prob meter : ℚ) | gate (left right : Circuit)
open Circuit

/-- **The favorable level of a circuit.**
For any rational parameters, the level of a leaf `tip p m` is $p$, and the level of a gate
with children $l,r$ is $(1-\mathrm{level}\,l)(1-\mathrm{level}\,r)$. Under `live` it is the
favorable probability of the node: the favorable event of a gate requires both independent
children to be unfavorable in their own opposite convention.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The operating probability is local.
Defined here. -/
def level : Circuit → ℚ | tip b _ => b | gate l r => (1-level l)*(1-level r)

/-- **An interior instrument has strictly interior probabilities and nonvanishing input scales.**
A leaf `tip p m` is live when $0<p<1$ and $m\ne0$, and a gate is live when both of its
children are. No sign condition or equality between the different leaf gains is imposed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The instrument conditions are local.
Defined here. -/
def live : Circuit → Prop | tip p m => 0<p ∧ p<1 ∧ m≠0 | gate l r => live l ∧ live r

private theorem inside {t : Circuit} (h : live t) : 0<level t ∧ level t<1 := by
  induction t with
  | tip p m => exact ⟨h.1,h.2.1⟩
  | gate l r il ir =>
    obtain ⟨a,b⟩:=il h.1; obtain ⟨c,d⟩:=ir h.2
    change 0<(1-level l)*(1-level r) ∧ (1-level l)*(1-level r)<1
    exact ⟨mul_pos (by
      linarith) (by linarith),by nlinarith [mul_pos a (show 0<1-level r by linarith)]⟩

/-- **A readout tree of rational entries.**
A readout tree is either a leaf entry `single first`, one rational, or a fork
`branch ratio left right`, one rational with a left and a right subtree. In the intended
reading (not formalized here), a leaf entry is the metered first response of a leaf and a fork
entry is the product of the first responses on two opposite children divided by their mixed
response. The left and right labels follow the known circuit topology.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The observation format is local. Defined
here. -/
inductive Data where | single (first : ℚ) | branch (ratio : ℚ) (left right : Data)

/-- **The response tree of a circuit with root gain $g$.**
For any rational $g$, `data g` sends a leaf `tip p m` to the leaf entry $gm$ (the leaf's $p$
is not used). It sends a gate with children $l,r$ to the fork with entry
$g\cdot\mathrm{level}(\mathrm{gate}\ l\ r)$, left subtree `data (-g*(1-level r)) l` and
right subtree `data (-g*(1-level l)) r`: each child's gain is $-g$ times the complementary
level of its sibling.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The metered response tree is local.
Defined here. -/
def data (g : ℚ) : Circuit → Data
  | tip _ m => .single (g*m)
  | gate l r => .branch (g*level (gate l r)) (data (-g*(1-level r)) l) (data (-g*(1-level l)) r)

/-- **Ancestor sibling probabilities carry a local gate value to the root.**
The list starts at the local gate's parent and records the favorable mass of each sibling
in turn. At each alternating binary ancestor the two complementary child masses multiply.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The path transfer is local. Defined here. -/
def out : List ℚ → ℚ → ℚ | [],x => x | s::l,x => out l ((1-s)*(1-x))
/-- **A root transfer has one signed gain for the entire local gate response.**
For the recorded sibling probabilities, multiply their negative complementary masses along
the path: `slope [] = 1` and `slope (s :: l) = -(1-s) * slope l`.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The signed transfer gain is local.
Defined here. -/
def slope : List ℚ → ℚ | [] => 1 | s::l => -(1-s)*slope l
private theorem affine (l : List ℚ) (x : ℚ) : out l x=out l 0+slope l*x := by
  induction l generalizing x with
  | nil => simp [out,slope]
  | cons s l ih => rw [out,out,ih ((1-s)*(1-x)),ih ((1-s)*(1-0))]; dsimp [slope]; ring

/-- **Four forced readings determine the fork entry.**
Let $l$ be a list of rationals each strictly between $0$ and $1$, let $a\ne b$ and $c\ne d$,
let $m,n,g$ be nonzero, and let $x,y$ be any rationals. Put $L=(1-x)a+xb$, $R=(1-y)c+yd$,
$z(u,v)=g\cdot\mathrm{out}\,l\,((1-u)(1-v))$, $f=m(z(b,R)-z(a,R))$, $h=n(z(L,d)-z(L,c))$ and
$\mathrm{cross}=mn(z(b,d)-z(a,d)-z(b,c)+z(a,c))$. Then $\mathrm{cross}\ne0$ and
$fh/\mathrm{cross}=g\cdot\mathrm{slope}\,l\cdot(1-L)(1-R)$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The four-reading circuit identity is
local. Proved here. -/
theorem fourRead (l : List ℚ) (sib : ∀ s ∈ l, 0 < s ∧ s < 1) (a b c d x y m n g : ℚ)
    (ac : a ≠ b) (bd : c ≠ d) (im : m ≠ 0) (jn : n ≠ 0) (gain : g ≠ 0) :
    let L:=(1-x)*a+x*b; let R:=(1-y)*c+y*d
    let z:=fun u v => g*out l ((1-u)*(1-v))
    let f:=m*(z b R-z a R); let h:=n*(z L d-z L c)
    let cross:=m*n*(z b d-z a d-z b c+z a c)
    cross≠0 ∧ f*h/cross=g*slope l*((1-L)*(1-R)) := by
  intro L R z f h cross
  have nz : slope l≠0 := by
    induction l with
    | nil => decide
    | cons s l ih => dsimp [slope]; exact mul_ne_zero (neg_ne_zero.mpr (by
      have a:=sib s (by simp); linarith))
                           (ih (fun s m => sib s (by simp [m])))
  have e u v : z u v=g*(out l 0+slope l*((1-u)*(1-v))) := congrArg (g*·) (affine l _)
  have ce : cross=m*n*g*slope l*(a-b)*(c-d) := by dsimp only [cross]; simp only [e]; ring
  have pos:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero im jn) gain) nz)
      (sub_ne_zero.mpr ac)) (sub_ne_zero.mpr bd)
  have ne:=ce.trans_ne pos; refine ⟨ne,?_⟩; apply (div_eq_iff ne).mpr
  dsimp only [f,h]; rw [ce]; simp only [e]; ring

/-- **The child invariant: equivalence of two circuits.**
For any two circuits: leaves `tip p m` and `tip q n` are equivalent when
$m/(1-p)=n/(1-q)$, with the convention $x/0=0$ (so a side with probability $1$ counts as $0$);
two gates are equivalent when their levels are equal, their left children are equivalent and
their right children are equivalent; a leaf and a gate are never equivalent.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The physical child equivalence is local.
Defined here. -/
def equivalent : Circuit → Circuit → Prop
  | tip p m,tip q n => m/(1-p)=n/(1-q)
  | gate a b,gate c d => level (gate a b)=level (gate c d) ∧ equivalent a c ∧ equivalent b d
  | _,_ => False

private theorem branchFiber (t u : Circuit) (a : live t) (b : live u) (z : ℚ) (nz : z ≠ 0) :
    data (-z/(1-level t)) t=data (-z/(1-level u)) u ↔ equivalent t u := by
  induction t generalizing u z with
  | tip p m =>
    cases u with
    | tip q n =>
      have lp:=inside a; have lq:=inside b; change 0<p ∧ p<1 at lp; change 0<q ∧ q<1 at lq
      simp only [data,Data.single.injEq,equivalent,level]
      constructor <;> intro h <;> field_simp at * <;> nlinarith [nz]
    | gate c d => simp [data,equivalent]
  | gate l r il ir =>
    cases u with
    | tip q n => simp [data,equivalent]
    | gate v w =>
      let P:=level (gate l r); let Q:=level (gate v w); have p:=inside a; have q:=inside b
      change 0<P ∧ P<1 at p; change 0<Q ∧ Q<1 at q
      let k := -z/(1-P)*P; let k' := -z/(1-Q)*Q
      have kn : k≠0 := mul_ne_zero (div_ne_zero (neg_ne_zero.mpr nz) (by linarith)) p.1.ne'
      have x:=inside a.1; have y:=inside a.2; have x':=inside b.1; have y':=inside b.2
      have formulas (g) (l r : Circuit) (h : live (gate l r)) : data g (gate l r)=
          .branch (g*level (gate l r)) (data (-(g*level (gate l r))/(1-level l)) l)
            (data (-(g*level (gate l r))/(1-level r)) r) := by
        have hl:=inside h.1; have hr:=inside h.2; simp only [data,level]
        congr 2 <;> field_simp [sub_ne_zero.mpr (ne_of_gt hl.2),sub_ne_zero.mpr (ne_of_gt hr.2)]
      have inject : k=k' ↔ P=Q := by
        dsimp only [k,k']; constructor
        · intro h
          field_simp [sub_ne_zero.mpr (ne_of_gt p.2),sub_ne_zero.mpr (ne_of_gt q.2),nz] at h
          linarith
        · rintro e; rw [e]
      rw [formulas _ l r a,formulas _ v w b,Data.branch.injEq]
      change (k=k' ∧ data (-k/(1-level l)) l=data (-k'/(1-level v)) v ∧
        data (-k/(1-level r)) r=data (-k'/(1-level w)) w) ↔ P=Q ∧ equivalent l v ∧ equivalent r w
      constructor
      · rintro ⟨e,m,n⟩; rw [←e] at m n
        exact ⟨inject.mp e,(il v a.1 b.1 k kn).mp m,(ir w a.2 b.2 k kn).mp n⟩
      · rintro ⟨e,m,n⟩; have same:=inject.mpr e; rw [←same]
        exact ⟨rfl,(il v a.1 b.1 k kn).mpr m,(ir w a.2 b.2 k kn).mpr n⟩

/-- **The response tree determines the root value and the child invariants.**
Let `gate l r` and `gate v w` be live circuits, let $g>0$, and let $h$ be any rational. Then
`data g (gate l r) = data h (gate v w)` exactly when
$g\cdot\mathrm{level}(\mathrm{gate}\ l\ r)=h\cdot\mathrm{level}(\mathrm{gate}\ v\ w)$,
$l$ is equivalent to $v$, and $r$ is equivalent to $w$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The full gain-ambiguous response fiber is
local. Proved here. -/
theorem fiber (l r v w : Circuit) (a : live (gate l r)) (b : live (gate v w)) (g h : ℚ)
    (hg : 0 < g) : data g (gate l r) = data h (gate v w) ↔
      g*level (gate l r)=h*level (gate v w) ∧ equivalent l v ∧ equivalent r w := by
  let A:=g*level (gate l r); let B:=h*level (gate v w)
  have nz : A≠0 := mul_ne_zero hg.ne' (inside a).1.ne'
  have form (g) (l r : Circuit) (a : live (gate l r)) : data g (gate l r)=
      .branch (g*level (gate l r)) (data (-(g*level (gate l r))/(1-level l)) l)
        (data (-(g*level (gate l r))/(1-level r)) r) := by
    have x:=inside a.1; have y:=inside a.2; simp only [data,level]
    congr 2 <;> field_simp [sub_ne_zero.mpr (ne_of_gt x.2),sub_ne_zero.mpr (ne_of_gt y.2)]
  rw [form _ l r a,form _ v w b,Data.branch.injEq]
  change (A=B ∧ data (-A/(1-level l)) l=data (-B/(1-level v)) v ∧
    data (-A/(1-level r)) r=data (-B/(1-level w)) w) ↔ A=B ∧ equivalent l v ∧ equivalent r w
  constructor
  · rintro ⟨e,m,n⟩; rw [←e] at m n
    exact ⟨e,(branchFiber l v a.1 b.1 A nz).mp m,(branchFiber r w a.2 b.2 A nz).mp n⟩
  · rintro ⟨e,m,n⟩; rw [←e]
    exact ⟨rfl,(branchFiber l v a.1 b.1 A nz).mpr m,(branchFiber r w a.2 b.2 A nz).mpr n⟩


private theorem reflex (t : Circuit) : equivalent t t := by
  induction t with
  | tip p m => rfl
  | gate l r il ir => exact ⟨rfl,il,ir⟩

/-- **Two internal children identify the common output gain without calibrating a single leaf.**
Suppose both children of the root are gates. Compare two interior circuit settings with the
same response data and a positive reference output gain. The root's favorable probability
and its output gain then agree between the settings. Private nonzero input gains may have
either sign and may differ across the two settings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The root-gain identification test is
local. Proved here. -/
theorem pinnedGain (a b c d u v x y : Circuit) (g h : ℚ) (pos : 0 < g)
    (old : live (gate (gate a b) (gate c d))) (new : live (gate (gate u v) (gate x y)))
    (obs : data g (gate (gate a b) (gate c d)) = data h (gate (gate u v) (gate x y))) :
    level (gate (gate a b) (gate c d)) = level (gate (gate u v) (gate x y)) ∧ g = h := by
  obtain ⟨rate,left,right⟩ := (fiber _ _ _ _ old new g h pos).mp obs
  have eq : level (gate (gate a b) (gate c d)) = level (gate (gate u v) (gate x y)) :=
    congrArg₂ (fun p q : ℚ => (1-p)*(1-q)) left.1 right.1
  rw [←eq] at rate; exact ⟨eq,mul_right_cancel₀ (inside old).1.ne' rate⟩

/-- **A direct root leaf can be retuned to any interior probability without changing the data.**
Let `gate (tip p m) t` be live and $g>0$. For every rational $q$ with $0<q<1$ there are a
nonzero rational $n$ and a positive rational $h$ such that `gate (tip q n) t` is live and
`data g (gate (tip p m) t) = data h (gate (tip q n) t)`. The right subcircuit $t$ is unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11 (Decision Trees), Example 11.6, p. 212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Its AND-OR function is an alternating
read-once AND/OR tree, which this module generalizes. The root-leaf retuning family is local.
Proved here. -/
theorem retune (p m g q : ℚ) (t : Circuit) (old : live (gate (tip p m) t)) (pos : 0 < g)
    (low : 0 < q) (high : q < 1) : ∃ n h : ℚ, n ≠ 0 ∧ 0 < h ∧
      live (gate (tip q n) t) ∧ data g (gate (tip p m) t) = data h (gate (tip q n) t) := by
  obtain ⟨_,hp,hm⟩ := old.1; have a : 0 < 1-p := by linarith
  have b : 0 < 1-q := by linarith
  let n := m*(1-q)/(1-p); let h := g*(1-p)/(1-q)
  have bn : n ≠ 0 := div_ne_zero (mul_ne_zero hm b.ne') a.ne'
  have gh : 0 < h := div_pos (mul_pos pos a) b
  have new : live (gate (tip q n) t) := ⟨⟨low,high,bn⟩,old.2⟩
  refine ⟨n,h,bn,gh,new,(fiber _ _ _ _ old new g h pos).mpr ⟨?_,?_,reflex t⟩⟩
  · dsimp only [h,level]; field_simp [b.ne']
  · dsimp only [equivalent,n]; field_simp [a.ne',b.ne']

end GateReadouts
