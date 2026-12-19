/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Read-once gate responses with private input gains -/

@[expose] public section
namespace GateReadouts

/-- **A circuit gives each named-by-position leaf a probability and a private input scale.**
The root is an AND gate and internal gate types alternate with depth. Use the favorable
probability at each node: success for AND, failure for OR, with a terminal's convention fixed
by its depth. Children represent disjoint independent inputs. A terminal also carries its
nonzero signed meter gain for comparing its two forced settings. Leaf positions are distinct
even if numerical parameters agree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean circuits.
The favorable probability convention is local. Defined here. -/
inductive Circuit where | tip (prob meter : ℚ) | gate (left right : Circuit)
open Circuit

/-- **The favorable gate probability uses the two children's independent complementary events.**
At a binary gate, the favorable event requires both children to be unfavorable in their own
opposite convention. Thus its probability is the product of those two complementary masses.
A leaf contributes the favorable mass supplied for its position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean gates. The
operating probability is local. Defined here. -/
def level : Circuit → ℚ | tip b _ => b | gate l r => (1-level l)*(1-level r)

/-- **An interior instrument has strictly interior probabilities and nonvanishing input scales.**
Every leaf has favorable probability strictly between zero and one and a nonzero rational
input meter gain. No sign convention or equality between the different input gains is needed.
All internal gate probabilities are then strictly interior as well.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input coordinates.
The instrument conditions are local. Defined here. -/
def live : Circuit → Prop | tip p m => 0<p ∧ p<1 ∧ m≠0 | gate l r => live l ∧ live r

private theorem inside {t : Circuit} (h : live t) : 0<level t ∧ level t<1 := by
  induction t with
  | tip p m => exact ⟨h.1,h.2.1⟩
  | gate l r il ir =>
    obtain ⟨a,b⟩:=il h.1; obtain ⟨c,d⟩:=ir h.2
    change 0<(1-level l)*(1-level r) ∧ (1-level l)*(1-level r)<1
    exact ⟨mul_pos (by
      linarith) (by linarith),by nlinarith [mul_pos a (show 0<1-level r by linarith)]⟩

/-- **A readout tree stores first responses at leaves and reciprocal interactions at forks.**
Its terminal entry is the metered change under forcing the leaf to its two settings. At an
internal node retain the product of the first responses on two opposite children divided by
their mixed response. The same numerical entry applies to every pair separated at that node.
The left and right labels indicate the known circuit topology, not the relative sizes of the
measured curvatures.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gate structure. The
observation format is local. Defined here. -/
inductive Data where | single (first : ℚ) | branch (ratio : ℚ) (left right : Data)

/-- **The effective output gain transmits both single and mixed interventions through a circuit.**
The measurement at the root has one common nonzero gain. At each child its effective scale
includes the complementary favorable mass of its sibling and the change of convention. Input
gains may differ in magnitude and sign. Only first responses and normalized cross-child
responses are retained; an overall response intercept is not measured.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean circuits.
The metered response tree is local. Defined here. -/
def data (g : ℚ) : Circuit → Data
  | tip _ m => .single (g*m)
  | gate l r => .branch (g*level (gate l r)) (data (-g*(1-level r)) l) (data (-g*(1-level l)) r)

/-- **Ancestor sibling probabilities carry a local gate value to the root.**
The list starts at the local gate's parent and records the favorable mass of each sibling
in turn. At each alternating binary ancestor the two complementary child masses multiply.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gates. The path
transfer is local. Defined here. -/
def out : List ℚ → ℚ → ℚ | [],x => x | s::l,x => out l ((1-s)*(1-x))
/-- **A root transfer has one signed gain for the entire local gate response.**
For the recorded sibling probabilities, multiply their negative complementary masses along
the path. This is one for a gate at the root and is nonzero for strictly interior siblings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gates. The signed
transfer gain is local. Defined here. -/
def slope : List ℚ → ℚ | [] => 1 | s::l => -(1-s)*slope l
private theorem affine (l : List ℚ) (x : ℚ) : out l x=out l 0+slope l*x := by
  induction l generalizing x with
  | nil => simp [out,slope]
  | cons s l ih => rw [out,out,ih ((1-s)*(1-x)),ih ((1-s)*(1-0))]; dsimp [slope]; ring

/-- **Four forced readings give the same reciprocal interaction across the two children.**
A selected leaf in each of two separate children has two distinct favorable child responses
under its forced settings; its unforced input mixes those responses at the given
mixing coordinate (the identity also holds outside the unit interval). The ancestors above the
fork have interior sibling probabilities.
With arbitrary nonzero signed input scales and a nonzero common output gain, first contrasts
at the unforced sibling and the four-corner mixed contrast determine the fork entry. The
mixed contrast is nonzero. Neither the selected leaves' gains nor their separate forced
response differences have to be known to normalize it.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies individual Boolean
inputs. The four-reading circuit identity is local. Proved here. -/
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

/-- **The invariant of a child distinguishes a leaf gain ratio from an internal operating mass.**
For an interior calibrated subtree a leaf keeps its meter gain divided by its complementary
probability. Two internal children keep equal favorable gate probabilities and must satisfy
the same tests recursively at their corresponding children. The two subcircuits being
compared must have the same topology; their leaf probabilities need not be equal.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies read-once gates. The
physical child equivalence is local. Defined here. -/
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

/-- **First and mixed response data classify the physical circuits despite hidden input gains.**
Compare two interior alternating read-once circuits rooted at binary gates with a positive
reference output gain and any rival gain. Their entire response trees agree exactly when their root
gain times root favorable probability agrees, and each corresponding child has the same
child invariant. In particular every nonroot internal gate has an identifiable favorable
probability. A leaf retains a gain ratio, not necessarily an identifiable probability.
Conversely any two rational input assignments and instrument settings satisfying these tests
produce identical readings; there are no separate untested pair constraints.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies the gate model. The
full gain-ambiguous response fiber is local. Proved here. -/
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
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gates. The root-gain
identification test is local. Proved here. -/
theorem pinnedGain (a b c d u v x y : Circuit) (g h : ℚ) (pos : 0 < g)
    (old : live (gate (gate a b) (gate c d))) (new : live (gate (gate u v) (gate x y)))
    (obs : data g (gate (gate a b) (gate c d)) = data h (gate (gate u v) (gate x y))) :
    level (gate (gate a b) (gate c d)) = level (gate (gate u v) (gate x y)) ∧ g = h := by
  obtain ⟨rate,left,right⟩ := (fiber _ _ _ _ old new g h pos).mp obs
  have eq : level (gate (gate a b) (gate c d)) = level (gate (gate u v) (gate x y)) :=
    congrArg₂ (fun p q : ℚ => (1-p)*(1-q)) left.1 right.1
  rw [←eq] at rate; exact ⟨eq,mul_right_cancel₀ (inside old).1.ne' rate⟩

/-- **A direct root leaf can be retuned to any interior probability without changing the data.**
Consider an interior circuit with a terminal as the root's left child and any fixed right
subcircuit. For a positive reference output gain and any rational terminal probability
strictly between zero and one there are a nonzero replacement leaf scale and a positive
replacement output gain that preserve all first and mixed readouts. No parameter inside
the other child is changed. Thus a direct leaf creates a physical ambiguity, rather than
merely an undetermined symbol in the normalized equations.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, Boolean circuits and functions, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gates. The root-leaf
retuning family is local. Proved here. -/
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
